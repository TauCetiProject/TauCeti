/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Spatial.Infill.Lattice
import TauCeti.Analysis.InnerProductSpace.WeightedMean
import TauCeti.Analysis.Normed.Group.InfiniteSum
import TauCeti.MeasureTheory.Integral.Bochner.Comparison
import TauCeti.MeasureTheory.Integral.Lattice.Folding

/-!
# Lattice prediction with a misspecified spectral density

A stationary random field on `ℝ^d` is observed on the lattice `δℤ^d`, and the best linear predictor
is formed with a spectral density `f₁` in place of the true density `f₀`. The error of the predictor
formed with `f` has the transfer function `latticeError f δ H`, and its mean square under `f₀` is
`∫ ‖latticeError f δ H‖² f₀`. Stein's theorem says that if `f₁/f₀ → c` at infinity, then, as
`δ ↓ 0` and uniformly over the predictands `H`, the predictor formed with `f₁` is asymptotically as
good as the best one, and the mean squared error computed with `f₁` is right up to the factor `c`:
only the high frequencies matter.

The reason is that a bounded set of frequencies carries a vanishing share of the prediction error
(`TauCeti.eventually_setIntegral_norm_latticeError_sq_mul_le`). The predictor at a frequency `ω` is
the weighted mean of `H` over the aliases `ω + 2πj/δ`, so the error at `ω` is small if `ω` carries
almost all of the weight `∑ⱼ f(ω + 2πj/δ)`, and this holds for small `δ` if `f` is bounded away
from `0` near `ω` and the alias sum `∑_{j ≠ 0} f(ω + 2πj/δ)` tends to `0`. That the alias sums tend
to `0` uniformly on bounded sets is a hypothesis: it does not follow from `f → 0` at infinity.
The predictors formed with `f₀` and `f₁` are weighted means of the same values, and their difference
is controlled by the errors for `f₀` at the frequencies where `f₁ - c f₀` is not small compared with
`f₀` (`TauCeti.tsum_mul_norm_mean_sub_mean_sq_le`), hence at low ones.

## Main results

* `TauCeti.mul_setIntegral_norm_latticeError_sq_mul_le`: if `f ≥ a` on the ball `‖ω‖ ≤ R` and the
  alias sums of `f` are at most `s` there, then the error `e` of the predictor formed with `f`
  satisfies `a ∫_{‖ω‖ ≤ R} ‖e‖² f ≤ s ∫ ‖e‖² f`.
* `TauCeti.eventually_setIntegral_norm_latticeError_sq_mul_le`: the share of a ball in `∫ ‖e‖² f`
  tends to `0` as `δ ↓ 0`, uniformly in `H`, if `f` is bounded away from `0` on the ball and its
  alias sums tend to `0` uniformly there.
* `TauCeti.eventually_abs_integral_norm_latticeError_sq_mul_sub_le`: if `f₁/f₀ → c` at infinity,
  then `∫ ‖e‖² f₁` is close to `c ∫ ‖e‖² f₀`, relative to `∫ ‖e‖² f₀`, for the predictor formed
  with any density `f` comparable to `f₀` that satisfies these conditions on every ball.
* `TauCeti.lattice_misspecified_asymptotics`: Stein's lattice theorem.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer, 1999, §3.8,
  Theorem 9, (49), p. 99, and Theorem 10, (54)–(56), pp. 102–103. Stein assumes `f₁ → 0` at infinity
  in place of the condition on the alias sums.
-/

public section

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {d : ℕ} {f f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
  {H : EuclideanSpace ℝ (Fin d) → ℂ}

/-! ## The share of the low frequencies in the prediction error -/

/-- The prediction error at the aliases of `ω`, with the weighted mean over them written out. -/
private theorem latticeError_add_smul_latticePoint (f : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℂ) (ω : EuclideanSpace ℝ (Fin d)) (j : Fin d → ℤ) :
    latticeError f δ H (ω + (2 * Real.pi / δ) • latticePoint j) =
      H (ω + (2 * Real.pi / δ) • latticePoint j) -
        (∑' k, f (ω + (2 * Real.pi / δ) • latticePoint k))⁻¹ •
          ∑' k, f (ω + (2 * Real.pi / δ) • latticePoint k) •
            H (ω + (2 * Real.pi / δ) • latticePoint k) := by
  have h := sub_latticeError_add_smul_latticePoint f δ H ω j
  simp only [Pi.sub_apply] at h
  rw [← sub_sub_cancel (H (ω + (2 * Real.pi / δ) • latticePoint j)) (latticeError f δ H _), h,
    sub_latticeError_apply]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_tsum, div_eq_inv_mul]

/-- If the alias sum of `f` at `ω` converges, square summability of the errors at the aliases gives
that of the predictand. -/
private theorem summable_norm_sq_mul_of_latticeError {ω : EuclideanSpace ℝ (Fin d)}
    (hf : Summable fun j ↦ f (ω + (2 * Real.pi / δ) • latticePoint j))
    (he : Summable fun j ↦ ‖latticeError f δ H (ω + (2 * Real.pi / δ) • latticePoint j)‖ ^ 2 *
      f (ω + (2 * Real.pi / δ) • latticePoint j)) :
    Summable fun j ↦ ‖H (ω + (2 * Real.pi / δ) • latticePoint j)‖ ^ 2 *
      f (ω + (2 * Real.pi / δ) • latticePoint j) := by
  simp only [latticeError_add_smul_latticePoint] at he
  generalize (∑' k, f (ω + (2 * Real.pi / δ) • latticePoint k))⁻¹ •
    ∑' k, f (ω + (2 * Real.pi / δ) • latticePoint k) •
      H (ω + (2 * Real.pi / δ) • latticePoint k) = m at he
  refine (he.norm_sub_sq_mul (b := fun _ ↦ -m) (hf.mul_left (‖-m‖ ^ 2))).congr fun j ↦ ?_
  rw [sub_neg_eq_add, sub_add_cancel]

/-- The prediction error at a frequency `ω` is controlled by the errors at the aliases of `ω`. -/
private theorem ofReal_mul_norm_latticeError_sq_mul_le (hf : ∀ ω, 0 ≤ f ω) {a : ℝ} {s : ℝ≥0}
    {ω : EuclideanSpace ℝ (Fin d)} (ha : a ≤ f ω)
    (hs : ∑' j : {j : Fin d → ℤ // j ≠ 0},
      ENNReal.ofReal (f (ω + (2 * Real.pi / δ) • latticePoint (j : Fin d → ℤ))) ≤ s) :
    ENNReal.ofReal (a * (‖latticeError f δ H ω‖ ^ 2 * f ω)) ≤
      s * ∑' j, ENNReal.ofReal
        (‖latticeError f δ H (ω + (2 * Real.pi / δ) • latticePoint j)‖ ^ 2 *
          f (ω + (2 * Real.pi / δ) • latticePoint j)) := by
  have hmean := latticeError_add_smul_latticePoint f δ H ω
  have hsH := summable_norm_sq_mul_of_latticeError (f := f) (δ := δ) (H := H) (ω := ω)
  set c := 2 * Real.pi / δ
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun ω ↦ ‖latticeError f δ H ω‖ ^ 2 * f ω
  have hg (ω : EuclideanSpace ℝ (Fin d)) : 0 ≤ g ω := mul_nonneg (sq_nonneg _) (hf ω)
  have hrest : Summable fun j : {j : Fin d → ℤ // j ≠ 0} ↦ f (ω + c • latticePoint j) := by
    simpa only [ENNReal.toReal_ofReal (hf _)] using
      ENNReal.summable_toReal (hs.trans_lt ENNReal.coe_lt_top).ne
  have hsf : Summable fun j ↦ f (ω + c • latticePoint j) :=
    summable_subtype_and_compl.1 ⟨Summable.of_finite (β := ({0} : Set (Fin d → ℤ))), hrest⟩
  have hsum : ∑' j : {j : Fin d → ℤ // j ≠ 0}, f (ω + c • latticePoint j) ≤ s := by
    rw [← ENNReal.ofReal_le_ofReal_iff s.coe_nonneg, ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ hf _) hrest, ENNReal.ofReal_coe_nnreal]
    exact hs
  -- If the errors at the aliases are not square summable, then the right-hand side is infinite, or
  -- `s = 0` and `f` vanishes at all other aliases.
  by_cases hsg : Summable fun j ↦ g (ω + c • latticePoint j)
  swap
  · rcases eq_or_ne s 0 with rfl | hs0
    · refine absurd (summable_of_ne_finset_zero (s := {0}) fun j hj ↦ ?_) hsg
      have h := tsum_eq_zero_iff.1 (le_antisymm hs zero_le) ⟨j, by simpa using hj⟩
      simp only [g, le_antisymm (ENNReal.ofReal_eq_zero.1 h) (hf _), mul_zero]
    · have htop : ∑' j, ENNReal.ofReal (g (ω + c • latticePoint j)) = ∞ := by
        by_contra h
        exact hsg (by simpa only [ENNReal.toReal_ofReal (hg _)] using ENNReal.summable_toReal h)
      rw [htop, ENNReal.mul_top (by exact_mod_cast hs0)]
      exact le_top
  have h := mul_norm_sub_mean_sq_mul_le (fun j ↦ hf (ω + c • latticePoint j)) hsf (hsH hsf hsg) 0
  simp only [← hmean] at h
  simp only [latticePoint_zero, smul_zero, add_zero] at h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ hg _) hsg, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul s.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  calc a * g ω ≤ f ω * g ω := mul_le_mul_of_nonneg_right ha (hg ω)
    _ ≤ (∑' j : {j : Fin d → ℤ // j ≠ 0}, f (ω + c • latticePoint j)) *
        ∑' j : {j : Fin d → ℤ // j ≠ 0}, g (ω + c • latticePoint j) := h
    _ ≤ s * ∑' j, g (ω + c • latticePoint j) :=
        mul_le_mul hsum (hsg.tsum_subtype_le _ {j | j ≠ 0} fun _ ↦ hg _)
          (tsum_nonneg fun _ ↦ hg _) s.coe_nonneg

/-- **The share of a ball of frequencies in the error of the lattice predictor.** Let `f ≥ 0` and
let the error `e = latticeError f δ H` have `∫ ‖e‖² f < ∞`; by `TauCeti.latticeError_isMinimal` this
holds for measurable `f` and `H` with `∫ ‖H‖² f < ∞` if `δ ≠ 0`. If on the ball `‖ω‖ ≤ R` the
density satisfies `f ≥ a` and its alias sums `∑_{j ≠ 0} f(ω + 2πj/δ)` are at most `s`, then
`a ∫_{‖ω‖ ≤ R} ‖e‖² f ≤ s ∫ ‖e‖² f`. -/
theorem mul_setIntegral_norm_latticeError_sq_mul_le (hf : ∀ ω, 0 ≤ f ω)
    (he : Integrable fun ω ↦ ‖latticeError f δ H ω‖ ^ 2 * f ω) {R a : ℝ} {s : ℝ≥0}
    (ha : ∀ ω, ‖ω‖ ≤ R → a ≤ f ω)
    (hs : ∀ ω, ‖ω‖ ≤ R → ∑' j : {j : Fin d → ℤ // j ≠ 0},
      ENNReal.ofReal (f (ω + (2 * Real.pi / δ) • latticePoint (j : Fin d → ℤ))) ≤ s) :
    a * ∫ ω in closedBall 0 R, ‖latticeError f δ H ω‖ ^ 2 * f ω ≤
      s * ∫ ω, ‖latticeError f δ H ω‖ ^ 2 * f ω := by
  have hpt (ω : EuclideanSpace ℝ (Fin d)) (hω : ω ∈ closedBall 0 R) :=
    ofReal_mul_norm_latticeError_sq_mul_le (H := H) hf (ha ω (mem_closedBall_zero_iff.1 hω))
      (hs ω (mem_closedBall_zero_iff.1 hω))
  set c := 2 * Real.pi / δ
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun ω ↦ ‖latticeError f δ H ω‖ ^ 2 * f ω
  have hg (ω : EuclideanSpace ℝ (Fin d)) : 0 ≤ g ω := mul_nonneg (sq_nonneg _) (hf ω)
  have hgi : Integrable g := he
  rcases le_or_gt a s with has | has
  · exact mul_le_mul has (setIntegral_le_integral hgi (.of_forall hg)) (integral_nonneg hg)
      s.coe_nonneg
  have ha0 : 0 < a := s.coe_nonneg.trans_lt has
  -- The translates of the ball are disjoint: an alias in the ball of a point of the ball would
  -- contribute at least `a > s` to its alias sum.
  have hd : Pairwise fun j k : Fin d → ℤ ↦
      Disjoint ((· + c • latticePoint j) '' closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
        ((· + c • latticePoint k) '' closedBall 0 R) := fun j k hjk ↦ by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have h : x + c • latticePoint (j - k) = y := by
      rw [latticePoint_sub, smul_sub, ← add_sub_assoc, sub_eq_iff_eq_add]
      exact hxy.symm
    have h1 := (le_tsum _ (⟨j - k, sub_ne_zero.2 hjk⟩ : {j : Fin d → ℤ // j ≠ 0})).trans
      (hs x (mem_closedBall_zero_iff.1 hx))
    rw [h, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff s.coe_nonneg] at h1
    exact ((ha y (mem_closedBall_zero_iff.1 hy)).trans h1).not_gt has
  -- Integrate over the ball.
  suffices h : ENNReal.ofReal (∫ ω in closedBall 0 R, a * g ω) ≤ ENNReal.ofReal (s * ∫ ω, g ω) by
    rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg s.coe_nonneg (integral_nonneg hg)),
      integral_const_mul] at h
    exact h
  rw [ofReal_integral_eq_lintegral_ofReal (hgi.integrableOn.const_mul a)
      (.of_forall fun ω ↦ mul_nonneg ha0.le (hg ω)), ENNReal.ofReal_mul s.coe_nonneg,
    ofReal_integral_eq_lintegral_ofReal hgi (.of_forall hg), ENNReal.ofReal_coe_nnreal]
  calc ∫⁻ ω in closedBall 0 R, ENNReal.ofReal (a * g ω)
      ≤ ∫⁻ ω in closedBall 0 R, s * ∑' j, ENNReal.ofReal (g (ω + c • latticePoint j)) :=
        setLIntegral_mono' measurableSet_closedBall hpt
    _ = s * ∫⁻ ω in closedBall 0 R, ∑' j, ENNReal.ofReal (g (ω + c • latticePoint j)) :=
        lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ ≤ s * ∫⁻ ω, ENNReal.ofReal (g ω) := by
        exact mul_le_mul_right (setLIntegral_tsum_add_le_lintegral measurableSet_closedBall hd
          hgi.aemeasurable.ennreal_ofReal) _

/-! ## The alias sums -/

/-- If the alias sums `∑_{j ≠ 0} f(ω + 2πj/δ)` of `f` tend to `0` as `δ ↓ 0`, uniformly for
`‖ω‖ ≤ R`, then so do those of every `g ≤ C f`. -/
private theorem tendsto_iSup_alias_of_le {g : EuclideanSpace ℝ (Fin d) → ℝ} {R C : ℝ}
    (hC : 0 ≤ C) (hgf : ∀ ω, g ω ≤ C * f ω)
    (h : Tendsto (fun δ : ℝ ↦ ⨆ (ω : EuclideanSpace ℝ (Fin d)) (_ : ‖ω‖ ≤ R),
      ∑' j : {j : Fin d → ℤ // j ≠ 0},
        ENNReal.ofReal (f (ω + (2 * Real.pi / δ) • latticePoint (j : Fin d → ℤ))))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun δ : ℝ ↦ ⨆ (ω : EuclideanSpace ℝ (Fin d)) (_ : ‖ω‖ ≤ R),
      ∑' j : {j : Fin d → ℤ // j ≠ 0},
        ENNReal.ofReal (g (ω + (2 * Real.pi / δ) • latticePoint (j : Fin d → ℤ))))
      (𝓝[>] 0) (𝓝 0) := by
  have h' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) h (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ ↦ zero_le)
    fun δ ↦ iSup₂_le fun ω hω ↦ ?_
  calc ∑' j : {j : Fin d → ℤ // j ≠ 0},
        ENNReal.ofReal (g (ω + (2 * Real.pi / δ) • latticePoint (j : Fin d → ℤ)))
      ≤ ∑' j : {j : Fin d → ℤ // j ≠ 0}, ENNReal.ofReal C *
          ENNReal.ofReal (f (ω + (2 * Real.pi / δ) • latticePoint (j : Fin d → ℤ))) := by
        gcongr with j
        rw [← ENNReal.ofReal_mul hC]
        exact ENNReal.ofReal_le_ofReal (hgf _)
    _ = ENNReal.ofReal C * ∑' j : {j : Fin d → ℤ // j ≠ 0},
          ENNReal.ofReal (f (ω + (2 * Real.pi / δ) • latticePoint (j : Fin d → ℤ))) :=
        ENNReal.tsum_mul_left
    _ ≤ _ := by
        gcongr
        exact le_iSup₂_of_le ω hω le_rfl

/-- **Low frequencies carry a vanishing share of the lattice prediction error.** Let `f ≥ 0` be
bounded away from `0` on the ball `‖ω‖ ≤ R`, with alias sums `∑_{j ≠ 0} f(ω + 2πj/δ)` that tend to
`0` as `δ ↓ 0`, uniformly on this ball. Then for every `η > 0` and all small `δ > 0` the ball
carries at most the share `η` of `∫ ‖latticeError f δ H‖² f`, for every `H` for which this integral
converges, and so for every `H` with `∫ ‖H‖² f < ∞` if `f` and `H` are measurable. -/
theorem eventually_setIntegral_norm_latticeError_sq_mul_le (hf : ∀ ω, 0 ≤ f ω)
    {R : ℝ} (hbdd : ∃ a > 0, ∀ ω, ‖ω‖ ≤ R → a ≤ f ω)
    (halias : Tendsto (fun δ : ℝ ↦ ⨆ (ω : EuclideanSpace ℝ (Fin d)) (_ : ‖ω‖ ≤ R),
      ∑' j : {j : Fin d → ℤ // j ≠ 0},
        ENNReal.ofReal (f (ω + (2 * Real.pi / δ) • latticePoint (j : Fin d → ℤ))))
      (𝓝[>] 0) (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ H : EuclideanSpace ℝ (Fin d) → ℂ,
      Integrable (fun ω ↦ ‖latticeError f δ H ω‖ ^ 2 * f ω) →
      ∫ ω in closedBall 0 R, ‖latticeError f δ H ω‖ ^ 2 * f ω ≤
        η * ∫ ω, ‖latticeError f δ H ω‖ ^ 2 * f ω := by
  obtain ⟨a, ha, hfa⟩ := hbdd
  have hs : (0 : ℝ≥0∞) < ENNReal.ofReal (η * a) := ENNReal.ofReal_pos.2 (mul_pos hη ha)
  filter_upwards [halias.eventually_le_const hs] with δ hδs H he
  have h := mul_setIntegral_norm_latticeError_sq_mul_le (s := (η * a).toNNReal) hf he hfa
    fun ω hω ↦ (le_iSup₂_of_le ω hω le_rfl).trans hδs
  rw [Real.coe_toNNReal _ (mul_pos hη ha).le, mul_comm η a, mul_assoc] at h
  exact le_of_mul_le_mul_left h ha

/-- If `g ≤ B f` is bounded away from `0` on a ball, then so is `f ≥ 0`. -/
private theorem exists_pos_forall_le_of_le_mul {g : EuclideanSpace ℝ (Fin d) → ℝ} {B R : ℝ}
    (hf : ∀ ω, 0 ≤ f ω) (hgf : ∀ ω, g ω ≤ B * f ω) (h : ∃ a > 0, ∀ ω, ‖ω‖ ≤ R → a ≤ g ω) :
    ∃ a > 0, ∀ ω, ‖ω‖ ≤ R → a ≤ f ω := by
  obtain ⟨a, ha, h⟩ := h
  refine ⟨a / (|B| + 1), by positivity, fun ω hω ↦ (div_le_iff₀ (by positivity)).2 ?_⟩
  nlinarith [h ω hω, hgf ω, mul_le_mul_of_nonneg_right (le_abs_self B) (hf ω), hf ω]

/-! ## Two spectral densities with the same behaviour at high frequencies -/

/-- If `f₁/f₀ → c` at infinity and `0 ≤ f₁ ≤ B f₀`, then `f₁` differs from `c f₀` by at most a
multiple of `f₀`, and by at most `κ f₀` outside a ball. -/
private theorem exists_abs_sub_const_mul_le (hf₀ : ∀ ω, 0 ≤ f₀ ω) {c κ : ℝ}
    (hlim : Tendsto (fun ω ↦ f₁ ω / f₀ ω) (cocompact _) (𝓝 c))
    (hcomp₁ : ∃ B : ℝ, ∀ ω, 0 ≤ f₁ ω ∧ f₁ ω ≤ B * f₀ ω) (hκ : 0 < κ) :
    ∃ K R : ℝ, 0 ≤ K ∧ (∀ ω, |f₁ ω - c * f₀ ω| ≤ K * f₀ ω) ∧
      ∀ ω ∉ closedBall 0 R, |f₁ ω - c * f₀ ω| ≤ κ * f₀ ω := by
  obtain ⟨B, hB⟩ := hcomp₁
  obtain ⟨R, hR⟩ := closedBall_compl_subset_of_mem_cocompact
    (hlim.eventually (closedBall_mem_nhds c hκ)) 0
  refine ⟨|B| + |c|, R, by positivity, fun ω ↦ ?_, fun ω hω ↦ ?_⟩
  · refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (hB ω).1, abs_mul, abs_of_nonneg (hf₀ ω), add_mul]
    exact add_le_add_left ((hB ω).2.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (hf₀ ω))) _
  · rcases (hf₀ ω).eq_or_lt with h0 | h0
    · have h₁ : f₁ ω = 0 := le_antisymm (by simpa [← h0] using (hB ω).2) (hB ω).1
      simp [h₁, ← h0]
    have h : |f₁ ω / f₀ ω - c| ≤ κ := by
      simpa [Real.dist_eq] using hR hω
    calc |f₁ ω - c * f₀ ω| = |f₁ ω / f₀ ω - c| * f₀ ω := by
          rw [← abs_of_pos h0, ← abs_mul, abs_of_pos h0, sub_mul, div_mul_cancel₀ _ h0.ne']
      _ ≤ κ * f₀ ω := mul_le_mul_of_nonneg_right h h0.le

/-- **Mean squared errors under two spectral densities.** Let `f₁/f₀ → c` at infinity with
`0 ≤ f₁ ≤ B f₀`, and let the predictor be formed with a third density `f`, comparable to `f₀`,
bounded away from `0` on bounded sets, and with alias sums that tend to `0` as `δ ↓ 0`, uniformly on
bounded sets. Then for every `ε > 0` and all small `δ > 0` the error `e = latticeError f δ H`
satisfies `|∫ ‖e‖² f₁ - c ∫ ‖e‖² f₀| ≤ ε ∫ ‖e‖² f₀`, for every `H` with `∫ ‖e‖² f < ∞`, and so for
every measurable `H` with `∫ ‖H‖² f < ∞`. -/
theorem eventually_abs_integral_norm_latticeError_sq_mul_sub_le
    (hfm : AEStronglyMeasurable f) (hfm₀ : AEStronglyMeasurable f₀)
    (hfm₁ : AEStronglyMeasurable f₁) (hf₀ : ∀ ω, 0 ≤ f₀ ω) {c : ℝ}
    (hlim : Tendsto (fun ω ↦ f₁ ω / f₀ ω) (cocompact _) (𝓝 c))
    (hcomp₁ : ∃ B : ℝ, ∀ ω, 0 ≤ f₁ ω ∧ f₁ ω ≤ B * f₀ ω)
    (hcomp : ∃ A B : ℝ, 0 < A ∧ ∀ ω, A * f₀ ω ≤ f ω ∧ f ω ≤ B * f₀ ω)
    (hbdd : ∀ R : ℝ, ∃ a > 0, ∀ ω, ‖ω‖ ≤ R → a ≤ f ω)
    (halias : ∀ R : ℝ, Tendsto (fun δ : ℝ ↦ ⨆ (ω : EuclideanSpace ℝ (Fin d)) (_ : ‖ω‖ ≤ R),
      ∑' j : {j : Fin d → ℤ // j ≠ 0},
        ENNReal.ofReal (f (ω + (2 * Real.pi / δ) • latticePoint (j : Fin d → ℤ))))
      (𝓝[>] 0) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ H : EuclideanSpace ℝ (Fin d) → ℂ,
      Integrable (fun ω ↦ ‖latticeError f δ H ω‖ ^ 2 * f ω) →
      |(∫ ω, ‖latticeError f δ H ω‖ ^ 2 * f₁ ω) - c * ∫ ω, ‖latticeError f δ H ω‖ ^ 2 * f₀ ω| ≤
        ε * ∫ ω, ‖latticeError f δ H ω‖ ^ 2 * f₀ ω := by
  obtain ⟨A, B, hA, hAB⟩ := hcomp
  have hf (ω : EuclideanSpace ℝ (Fin d)) : 0 ≤ f ω :=
    (mul_nonneg hA.le (hf₀ ω)).trans (hAB ω).1
  have hpos (ω : EuclideanSpace ℝ (Fin d)) : 0 < f₀ ω := by
    obtain ⟨a, ha, h⟩ := exists_pos_forall_le_of_le_mul hf₀ (fun ω ↦ (hAB ω).2) (hbdd ‖ω‖)
    exact ha.trans_le (h ω le_rfl)
  have hB : 0 < B := pos_of_mul_pos_left
    ((mul_pos hA (hpos 0)).trans_le ((hAB 0).1.trans (hAB 0).2)) (hf₀ 0)
  -- Outside a ball `f₁` is within `(ε / 2) f₀` of `c f₀`; inside it is within `K f₀`.
  obtain ⟨K, R, hK, hin, hout⟩ := exists_abs_sub_const_mul_le hf₀ hlim hcomp₁ (half_pos hε)
  have hη : 0 < ε / 2 * A / ((K + 1) * B) := by positivity
  filter_upwards [eventually_setIntegral_norm_latticeError_sq_mul_le hf (hbdd R) (halias R) hη]
    with δ hball H hei
  specialize hball H hei
  set e := latticeError f δ H
  have hem : AEStronglyMeasurable fun ω ↦ ‖e ω‖ ^ 2 :=
    (hei.aestronglyMeasurable.div₀ hfm).congr (.of_forall fun ω ↦
      mul_div_cancel_right₀ _ ((mul_pos hA (hpos ω)).trans_le (hAB ω).1).ne')
  have hf₀f (ω : EuclideanSpace ℝ (Fin d)) : f₀ ω ≤ A⁻¹ * f ω :=
    (le_inv_mul_iff₀ hA).2 (hAB ω).1
  have he₀ := hei.mul_of_le_const_mul hem hfm₀
    (.of_forall hf₀) (.of_forall hf₀f)
  have hscale (ω : EuclideanSpace ℝ (Fin d)) : |‖e ω‖ ^ 2 * f₁ ω - c * (‖e ω‖ ^ 2 * f₀ ω)| =
      ‖e ω‖ ^ 2 * |f₁ ω - c * f₀ ω| := by
    rw [mul_left_comm c, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ‖e ω‖)]
  have hle {ω : EuclideanSpace ℝ (Fin d)} {x y C : ℝ} (h : x ≤ C * y) :
      ‖e ω‖ ^ 2 * x ≤ C * (‖e ω‖ ^ 2 * y) :=
    (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (mul_left_comm _ _ _)
  have hmain := abs_integral_sub_const_mul_integral_le measurableSet_closedBall he₀
    (hem.mul hfm₁)
    (.of_forall fun ω ↦ (hscale ω).trans_le (hle (hin ω)))
    (ae_restrict_of_forall_mem measurableSet_closedBall.compl fun ω hω ↦
      (hscale ω).trans_le (hle (hout ω hω)))
  have hnn : 0 ≤ᵐ[volume] fun ω ↦ ‖e ω‖ ^ 2 * f₀ ω :=
    .of_forall fun ω ↦ mul_nonneg (sq_nonneg _) (hf₀ ω)
  -- The share of the ball for the density `f₀`.
  have hshare := setIntegral_le_mul_integral_of_le_const_mul he₀ hei (inv_nonneg.2 hA.le) hη.le
    (.of_forall fun ω ↦ hle (hf₀f ω)) (.of_forall fun ω ↦ hle (hAB ω).2) hball
  refine hmain.trans ((add_le_add (mul_le_mul_of_nonneg_left hshare hK) (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral he₀ hnn) (half_pos hε).le)).trans ?_)
  have hK1 : K * (A⁻¹ * (ε / 2 * A / ((K + 1) * B)) * B) ≤ ε / 2 := by
    field_simp
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hK1 (integral_nonneg_of_ae hnn)]

/-- At the aliases of a frequency `ω`, the difference of the predictors formed with comparable
densities `f₀` and `f₁` is controlled by the error for `f₀`, weighted by the square of a bound `r`
for `|f₁ - c f₀| / f₀`. -/
private theorem tsum_ofReal_norm_latticeError_sub_sq_mul_le (hf₀ : ∀ ω, 0 ≤ f₀ ω) {A B c : ℝ}
    (hA : 0 < A) (hAB : ∀ ω, A * f₀ ω ≤ f₁ ω ∧ f₁ ω ≤ B * f₀ ω)
    {r : EuclideanSpace ℝ (Fin d) → ℝ} (hr : ∀ ω, |f₁ ω - c * f₀ ω| ≤ r ω * f₀ ω)
    {ω : EuclideanSpace ℝ (Fin d)}
    (hre : Summable fun j ↦ r (ω + (2 * Real.pi / δ) • latticePoint j) ^ 2 *
      (‖latticeError f₀ δ H (ω + (2 * Real.pi / δ) • latticePoint j)‖ ^ 2 *
        f₀ (ω + (2 * Real.pi / δ) • latticePoint j))) :
    ∑' j, ENNReal.ofReal (‖latticeError f₀ δ H (ω + (2 * Real.pi / δ) • latticePoint j) -
        latticeError f₁ δ H (ω + (2 * Real.pi / δ) • latticePoint j)‖ ^ 2 *
          f₀ (ω + (2 * Real.pi / δ) • latticePoint j)) ≤
      ENNReal.ofReal (A⁻¹ ^ 2) * ∑' j, ENNReal.ofReal
        (r (ω + (2 * Real.pi / δ) • latticePoint j) ^ 2 *
          (‖latticeError f₀ δ H (ω + (2 * Real.pi / δ) • latticePoint j)‖ ^ 2 *
            f₀ (ω + (2 * Real.pi / δ) • latticePoint j))) := by
  by_cases hs : Summable fun j ↦ f₀ (ω + (2 * Real.pi / δ) • latticePoint j)
  swap
  · -- Neither alias sum converges, and both predictors are `0`.
    have hs₁ : ¬Summable fun j ↦ f₁ (ω + (2 * Real.pi / δ) • latticePoint j) := fun h ↦
      hs ((h.mul_left A⁻¹).of_nonneg_of_le (fun _ ↦ hf₀ _) fun _ ↦
        (le_inv_mul_iff₀ hA).2 (hAB _).1)
    simp [latticeError_add_smul_latticePoint, tsum_eq_zero_of_not_summable hs,
      tsum_eq_zero_of_not_summable hs₁]
  have hs₁ : Summable fun j ↦ f₁ (ω + (2 * Real.pi / δ) • latticePoint j) :=
    (hs.mul_left B).of_nonneg_of_le (fun _ ↦ (mul_nonneg hA.le (hf₀ _)).trans (hAB _).1)
      fun _ ↦ (hAB _).2
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun _ ↦ mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hf₀ _))) hre,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  simp only [latticeError_add_smul_latticePoint, sub_sub_sub_cancel_left] at hre ⊢
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (sq_nonneg _) (hf₀ _))
    (hs.mul_left _), tsum_mul_left, mul_comm]
  exact ENNReal.ofReal_le_ofReal (tsum_mul_norm_mean_sub_mean_sq_le (fun _ ↦ hf₀ _) hA
    (fun _ ↦ (hAB _).1) (fun _ ↦ hr _) hs₁ hre)

/-- For `δ = 0` all aliases of `ω` are `ω` itself, and the error at `ω` is the same for all
densities that do not vanish there. -/
private theorem latticeError_zero_apply {ω : EuclideanSpace ℝ (Fin d)} (hf : f ω ≠ 0) :
    latticeError f 0 H ω =
      H ω - (Nat.card (Fin d → ℤ) : ℂ) * H ω / (Nat.card (Fin d → ℤ) : ℂ) := by
  rw [latticeError_def]
  simp only [div_zero, zero_smul, add_zero, tsum_const, nsmul_eq_mul]
  rw [mul_left_comm, mul_comm _ (f ω : ℂ), mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hf)]

/-- The mean square of the difference of the predictors formed with comparable densities `f₀` and
`f₁` is controlled by that of the error for `f₀`, weighted by the square of a bound `r` for
`|f₁ - c f₀| / f₀`. -/
private theorem integral_norm_latticeError_sub_sq_mul_le (hf₀ : ∀ ω, 0 ≤ f₀ ω) {A B c : ℝ}
    (hA : 0 < A) (hAB : ∀ ω, A * f₀ ω ≤ f₁ ω ∧ f₁ ω ≤ B * f₀ ω)
    {r : EuclideanSpace ℝ (Fin d) → ℝ} (hr : ∀ ω, |f₁ ω - c * f₀ ω| ≤ r ω * f₀ ω)
    (hre : Integrable fun ω ↦ r ω ^ 2 * (‖latticeError f₀ δ H ω‖ ^ 2 * f₀ ω)) :
    ∫ ω, ‖latticeError f₀ δ H ω - latticeError f₁ δ H ω‖ ^ 2 * f₀ ω ≤
      A⁻¹ ^ 2 * ∫ ω, r ω ^ 2 * (‖latticeError f₀ δ H ω‖ ^ 2 * f₀ ω) := by
  have hnn (ω : EuclideanSpace ℝ (Fin d)) :
      0 ≤ r ω ^ 2 * (‖latticeError f₀ δ H ω‖ ^ 2 * f₀ ω) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hf₀ ω))
  rcases eq_or_ne δ 0 with rfl | hδ
  · refine (integral_eq_zero_of_ae (.of_forall fun ω ↦ ?_)).trans_le
      (mul_nonneg (sq_nonneg _) (integral_nonneg hnn))
    rcases (hf₀ ω).eq_or_lt with h0 | h0
    · simp [← h0]
    · simp [latticeError_zero_apply h0.ne',
        latticeError_zero_apply ((mul_pos hA h0).trans_le (hAB ω).1).ne']
  by_cases hm : AEStronglyMeasurable
      fun ω ↦ ‖latticeError f₀ δ H ω - latticeError f₁ δ H ω‖ ^ 2 * f₀ ω
  swap
  · rw [integral_undef fun h ↦ hm h.aestronglyMeasurable]
    exact mul_nonneg (sq_nonneg _) (integral_nonneg hnn)
  have hc : 2 * Real.pi / δ ≠ 0 := div_ne_zero (by positivity) hδ
  obtain ⟨s, -, hfold⟩ :=
    exists_lintegral_eq_setLIntegral_tsum_add_smul_latticePoint (ι := Fin d) hc
  rw [integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun ω ↦ mul_nonneg (sq_nonneg _) (hf₀ ω)) hm]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (sq_nonneg _) (integral_nonneg hnn)) ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hre (.of_forall hnn),
    hfold _ hm.aemeasurable.ennreal_ofReal, hfold _ hre.aemeasurable.ennreal_ofReal,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_summable_comp_add_smul_latticePoint hc hre] with ω hω
  exact tsum_ofReal_norm_latticeError_sub_sq_mul_le hf₀ hA hAB hr hω

/-- If `f₁/f₀ → c` at infinity, the predictors formed with the comparable densities `f₀` and
`f₁` are close, relative to the error for `f₀`. -/
private theorem eventually_integral_norm_latticeError_sub_sq_mul_le {A B c : ℝ} (hA : 0 < A)
    (hAB : ∀ ω, A * f₀ ω ≤ f₁ ω ∧ f₁ ω ≤ B * f₀ ω)
    (hlim : Tendsto (fun ω ↦ f₁ ω / f₀ ω) (cocompact _) (𝓝 c))
    (hbdd : ∀ R : ℝ, ∃ a > 0, ∀ ω, ‖ω‖ ≤ R → a ≤ f₀ ω)
    (halias : ∀ R : ℝ, Tendsto (fun δ : ℝ ↦ ⨆ (ω : EuclideanSpace ℝ (Fin d)) (_ : ‖ω‖ ≤ R),
      ∑' j : {j : Fin d → ℤ // j ≠ 0},
        ENNReal.ofReal (f₀ (ω + (2 * Real.pi / δ) • latticePoint (j : Fin d → ℤ))))
      (𝓝[>] 0) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ H : EuclideanSpace ℝ (Fin d) → ℂ,
      Integrable (fun ω ↦ ‖latticeError f₀ δ H ω‖ ^ 2 * f₀ ω) →
      ∫ ω, ‖latticeError f₀ δ H ω - latticeError f₁ δ H ω‖ ^ 2 * f₀ ω ≤
        ε * ∫ ω, ‖latticeError f₀ δ H ω‖ ^ 2 * f₀ ω := by
  classical
  have hf₀ (ω : EuclideanSpace ℝ (Fin d)) : 0 ≤ f₀ ω := by
    obtain ⟨a, ha, h⟩ := hbdd ‖ω‖
    exact ha.le.trans (h ω le_rfl)
  obtain ⟨K, R, -, hin, hout⟩ := exists_abs_sub_const_mul_le hf₀ hlim
    ⟨B, fun ω ↦ ⟨(mul_nonneg hA.le (hf₀ ω)).trans (hAB ω).1, (hAB ω).2⟩⟩
    (κ := A * √(ε / 2)) (by positivity)
  have hη : 0 < A ^ 2 * ε / (2 * (K ^ 2 + 1)) := by positivity
  filter_upwards [eventually_setIntegral_norm_latticeError_sq_mul_le hf₀ (hbdd R) (halias R) hη]
    with δ hball H he
  specialize hball H he
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun ω ↦ ‖latticeError f₀ δ H ω‖ ^ 2 * f₀ ω
  have hg (ω : EuclideanSpace ℝ (Fin d)) : 0 ≤ g ω := mul_nonneg (sq_nonneg _) (hf₀ ω)
  -- The bound for `|f₁ - c f₀| / f₀` is `K` on a ball and small off it.
  set r : EuclideanSpace ℝ (Fin d) → ℝ :=
    (closedBall 0 R).piecewise (fun _ ↦ K) fun _ ↦ A * √(ε / 2)
  have hr (ω : EuclideanSpace ℝ (Fin d)) : |f₁ ω - c * f₀ ω| ≤ r ω * f₀ ω := by
    by_cases hω : ω ∈ closedBall 0 R
    · simpa only [r, piecewise_eq_of_mem _ _ _ hω] using hin ω
    · simpa only [r, piecewise_eq_of_notMem _ _ _ hω] using hout ω hω
  have hrg : (fun ω ↦ r ω ^ 2 * g ω) = (closedBall 0 R).piecewise (fun ω ↦ K ^ 2 * g ω)
      fun ω ↦ (A * √(ε / 2)) ^ 2 * g ω := by
    ext ω
    by_cases hω : ω ∈ closedBall 0 R <;> simp [r, hω]
  have hK := (he.const_mul (K ^ 2)).integrableOn (s := closedBall 0 R)
  have hκ := (he.const_mul ((A * √(ε / 2)) ^ 2)).integrableOn (s := (closedBall 0 R)ᶜ)
  have h := integral_norm_latticeError_sub_sq_mul_le (δ := δ) hf₀ hA hAB hr
    (hrg ▸ Integrable.piecewise measurableSet_closedBall.nullMeasurableSet hK hκ)
  refine h.trans ?_
  rw [hrg, integral_piecewise measurableSet_closedBall hK hκ, integral_const_mul,
    integral_const_mul, mul_pow, Real.sq_sqrt (half_pos hε).le]
  have hcompl : ∫ ω in (closedBall 0 R)ᶜ, g ω ≤ ∫ ω, g ω :=
    setIntegral_le_integral he (.of_forall hg)
  calc A⁻¹ ^ 2 * (K ^ 2 * (∫ ω in closedBall 0 R, g ω) +
        A ^ 2 * (ε / 2) * ∫ ω in (closedBall 0 R)ᶜ, g ω)
      ≤ A⁻¹ ^ 2 * ((K ^ 2 + 1) * (A ^ 2 * ε / (2 * (K ^ 2 + 1)) * ∫ ω, g ω) +
        A ^ 2 * (ε / 2) * ∫ ω, g ω) := by
        gcongr
        · exact integral_nonneg hg
        · linarith
    _ = ε * ∫ ω, g ω := by
        field_simp
        ring

/-- The reciprocal ratio `y / x` is close to `1 / c` if `x` is close to `c y`. -/
private theorem abs_div_sub_one_div_le {x y c η ε : ℝ} (hy : 0 < y) (h : |x - c * y| ≤ η * y)
    (hη1 : η < c / 2) (hη2 : η ≤ ε * c ^ 2 / 2) : |y / x - 1 / c| ≤ ε := by
  have hη : 0 ≤ η := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) hy
  have hc : 0 < c := by linarith
  have hx : c / 2 * y ≤ x := by nlinarith [(abs_le.1 h).1]
  have hx0 : 0 < x := (mul_pos (half_pos hc) hy).trans_le hx
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ ε * c ^ 2) (pow_pos hc 2)
  rw [div_sub_div _ _ hx0.ne' hc.ne', abs_div, abs_of_pos (mul_pos hx0 hc), div_le_iff₀
    (mul_pos hx0 hc), mul_one, mul_comm y c, abs_sub_comm]
  calc |x - c * y| ≤ ε * c ^ 2 / 2 * y := h.trans (mul_le_mul_of_nonneg_right hη2 hy.le)
    _ = ε * (c / 2 * y * c) := by ring
    _ ≤ ε * (x * c) := by gcongr

/-- **Stein's lattice theorem**: prediction from a lattice with a misspecified spectral density. Let
`f₀ ≥ 0` and `f₁` be measurable functions on `ℝ^d` with `A f₀ ≤ f₁ ≤ B f₀`, `A > 0`, such that
`f₁/f₀ → c` at infinity (so `c > 0` if `d ≥ 1`), `f₁` is bounded away from `0` on bounded sets,
and the alias sums `∑_{j ≠ 0} f₁(ω + 2πj/δ)` tend to `0` as `δ ↓ 0`, uniformly on bounded sets.
Write `eᵢ = latticeError fᵢ δ H` for the error of the predictor formed with `fᵢ`. Then for every
`ε > 0`, all small `δ > 0` and every `H`:
* `∫ ‖e₁‖² f₁ / ∫ ‖e₁‖² f₀` is within `ε` of `c`, if `∫ ‖e₁‖² f₁ > 0`;
* `∫ ‖e₀‖² f₀ / ∫ ‖e₀‖² f₁` is within `ε` of `1/c`, if `∫ ‖e₀‖² f₀ > 0`;
* `∫ ‖e₀ - e₁‖² f₀ ≤ ε ∫ ‖e₀‖² f₀`, if `∫ ‖e₀‖² f₀ > 0`.

The first two say that the mean squared error presumed by a wrong density is right up to the factor
`c` or `1/c`, the third that the wrong predictor is asymptotically optimal. The predictand need
not be measurable or have finite variance `∫ ‖H‖² f₁`; if the integral of the mean square of an
error does not converge, it is `0` in Lean and the claim about it is empty. -/
theorem lattice_misspecified_asymptotics (hf₀ : ∀ ω, 0 ≤ f₀ ω) (hfm₀ : AEStronglyMeasurable f₀)
    (hfm₁ : AEStronglyMeasurable f₁) {c : ℝ}
    (hlim : Tendsto (fun ω ↦ f₁ ω / f₀ ω) (cocompact _) (𝓝 c))
    (hcomp : ∃ A B : ℝ, 0 < A ∧ ∀ ω, A * f₀ ω ≤ f₁ ω ∧ f₁ ω ≤ B * f₀ ω)
    (hbdd : ∀ R : ℝ, ∃ a > 0, ∀ ω, ‖ω‖ ≤ R → a ≤ f₁ ω)
    (halias : ∀ R : ℝ, Tendsto (fun δ : ℝ ↦ ⨆ (ω : EuclideanSpace ℝ (Fin d)) (_ : ‖ω‖ ≤ R),
      ∑' j : {j : Fin d → ℤ // j ≠ 0},
        ENNReal.ofReal (f₁ (ω + (2 * Real.pi / δ) • latticePoint (j : Fin d → ℤ))))
      (𝓝[>] 0) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ H : EuclideanSpace ℝ (Fin d) → ℂ,
      (0 < ∫ ω, ‖latticeError f₁ δ H ω‖ ^ 2 * f₁ ω →
        |(∫ ω, ‖latticeError f₁ δ H ω‖ ^ 2 * f₁ ω) / (∫ ω, ‖latticeError f₁ δ H ω‖ ^ 2 * f₀ ω) -
          c| ≤ ε) ∧
      (0 < ∫ ω, ‖latticeError f₀ δ H ω‖ ^ 2 * f₀ ω →
        |(∫ ω, ‖latticeError f₀ δ H ω‖ ^ 2 * f₀ ω) / (∫ ω, ‖latticeError f₀ δ H ω‖ ^ 2 * f₁ ω) -
          1 / c| ≤ ε) ∧
      (0 < ∫ ω, ‖latticeError f₀ δ H ω‖ ^ 2 * f₀ ω →
        ∫ ω, ‖latticeError f₀ δ H ω - latticeError f₁ δ H ω‖ ^ 2 * f₀ ω ≤
          ε * ∫ ω, ‖latticeError f₀ δ H ω‖ ^ 2 * f₀ ω) := by
  obtain ⟨A, B, hA, hAB⟩ := hcomp
  have hbdd₀ (R : ℝ) := exists_pos_forall_le_of_le_mul hf₀ (fun ω ↦ (hAB ω).2) (hbdd R)
  have hpos (ω : EuclideanSpace ℝ (Fin d)) : 0 < f₀ ω := by
    obtain ⟨a, ha, h⟩ := hbdd₀ ‖ω‖
    exact ha.trans_le (h ω le_rfl)
  have hB₁ : ∃ B : ℝ, ∀ ω, 0 ≤ f₁ ω ∧ f₁ ω ≤ B * f₀ ω :=
    ⟨B, fun ω ↦ ⟨(mul_nonneg hA.le (hf₀ ω)).trans (hAB ω).1, (hAB ω).2⟩⟩
  have halias₀ (R : ℝ) := tendsto_iSup_alias_of_le (inv_nonneg.2 hA.le)
    (fun ω ↦ (le_inv_mul_iff₀ hA).2 (hAB ω).1) (halias R)
  -- The mean squares of `e₁` and of `e₀` under the two densities.
  have h₁ {c' η : ℝ} (hc' : Tendsto (fun ω ↦ f₁ ω / f₀ ω) (cocompact _) (𝓝 c')) (hη : 0 < η) :=
    eventually_abs_integral_norm_latticeError_sq_mul_sub_le hfm₁ hfm₀ hfm₁ hf₀ hc' hB₁
      ⟨A, B, hA, hAB⟩ hbdd halias hη
  have h₀ {c' η : ℝ} (hc' : Tendsto (fun ω ↦ f₁ ω / f₀ ω) (cocompact _) (𝓝 c')) (hη : 0 < η) :=
    eventually_abs_integral_norm_latticeError_sq_mul_sub_le hfm₀ hfm₀ hfm₁ hf₀ hc' hB₁
      ⟨1, 1, one_pos, fun ω ↦ ⟨(one_mul _).le, (one_mul _).ge⟩⟩ hbdd₀ halias₀ hη
  have hint {g : EuclideanSpace ℝ (Fin d) → ℝ} (h : 0 < ∫ ω, g ω) : Integrable g :=
    not_imp_comm.1 integral_undef h.ne'
  rcases (cocompact (EuclideanSpace ℝ (Fin d))).eq_or_neBot with hbot | hne
  · -- In dimension `0` the errors vanish: the ratios of their mean squares are near `0` and `1`.
    have hlim' (c' : ℝ) : Tendsto (fun ω ↦ f₁ ω / f₀ ω) (cocompact _) (𝓝 c') := by
      rw [hbot]
      exact tendsto_bot
    have h4 : (0 : ℝ) < 1 / 4 := by norm_num
    filter_upwards [h₁ (hlim' 0) h4, h₁ (hlim' 1) h4, h₀ (hlim' 0) h4, h₀ (hlim' 1) h4]
      with δ h1 h1' h0 h0' H
    have hy (hy : 0 < ∫ ω, ‖latticeError f₀ δ H ω‖ ^ 2 * f₀ ω) : False := by
      linarith [(abs_le.1 (h0 H (hint hy))).2, (abs_le.1 (h0' H (hint hy))).1]
    refine ⟨fun hx ↦ ?_, fun h ↦ (hy h).elim, fun h ↦ (hy h).elim⟩
    linarith [(abs_le.1 (h1 H (hint hx))).2, (abs_le.1 (h1' H (hint hx))).1]
  have hc : 0 < c := hA.trans_le <| ge_of_tendsto' hlim fun ω ↦ (le_div_iff₀ (hpos ω)).2 (hAB ω).1
  filter_upwards [h₁ hlim hε, h₀ hlim (lt_min (by positivity : 0 < c / 3)
      (by positivity : 0 < ε * c ^ 2 / 2)),
    eventually_integral_norm_latticeError_sub_sq_mul_le hA hAB hlim hbdd₀ halias₀ hε]
    with δ h1 h0 h2 H
  refine ⟨fun hx ↦ ?_, fun hy ↦ abs_div_sub_one_div_le hy (h0 H (hint hy))
    ((min_le_left _ _).trans_lt (by linarith)) (min_le_right _ _), fun hy ↦ h2 H (hint hy)⟩
  replace h1 := h1 H (hint hx)
  have hy : 0 < ∫ ω, ‖latticeError f₁ δ H ω‖ ^ 2 * f₀ ω := by
    refine (integral_nonneg fun ω ↦ mul_nonneg (sq_nonneg _) (hf₀ ω)).lt_of_ne fun h ↦ hx.ne' ?_
    simpa [← h] using h1
  rwa [← mul_div_cancel_right₀ c hy.ne', ← sub_div, abs_div, abs_of_pos hy, div_le_iff₀ hy]

end TauCeti
