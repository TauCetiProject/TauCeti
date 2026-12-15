/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Projection
public import TauCeti.MeasureTheory.Function.MeasurableSelection
public import TauCeti.Analysis.InnerProductSpace.Projection.Perturbed
public import TauCeti.Analysis.InnerProductSpace.Projection.SupSpan
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.MeasureTheory.Function.SpecialFunctions.Projection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Algebra.Order.Group.CompleteLattice

/-!
# Penalized model selection

In the Gaussian regression model `Y = f + σ ξ` on `ℝⁿ`, with `ξ` standard Gaussian, let `(S m)`
be a countable family of linear models, with least-squares fits `P_{S m} Y`, and let `π` be
positive weights with `∑ π m ≤ 1`. A penalized selector minimizes the criterion
`‖Y - P_{S m} Y‖² / n + pen m` over `m`. When the penalty dominates
`κ σ² (dim S m + log (1 / π m)) / n`, a measurable minimizer exists for `σ ≠ 0`. For `κ ≥ 8`
and any real `σ`, a measurable minimizing fit satisfies an oracle inequality: its risk is at most
a constant times the best trade-off
`inf_m (‖f - P_{S m} f‖² / n + pen m)` between approximation error and penalty, plus `σ² / n`.

The proof compares the criterion at the selected model `m̂` and at a fixed model `m`. This gives
a pointwise bound of the squared error by twice the trade-off at `m`, a centred Gaussian term,
and the excess `4 σ² ‖P_{K m̂} ξ‖² - 2 n pen m̂`, where `K m'` is `S m'` with the direction
`f - P_{S m'} f` adjoined, of dimension at most `dim S m' + 1`. The positive part of the excess
of each model has expectation at most `16 √2 σ² π m'`, by the exponential moment
`E exp (‖P_K ξ‖² / 4) = √2 ^ dim K` of a chi-squared variable, and the weights sum to at most
`1`.

## Main definitions

* `TauCeti.penalizedCriterion`: the criterion `‖Y - P_{S m} Y‖² / n + pen m`.

## Main results

* `TauCeti.exists_measurable_penalizedSelector`: a measurable penalized selector exists.
* `Submodule.lintegral_ofReal_norm_starProjection_sq_sub_le`: the expected positive part of
  `4 σ² ‖P_K ξ‖² - c` is at most `16 √2 σ² q` when `c ≥ 16 σ² (D + log (1 / q))` and
  `dim K ≤ D + 1`.
* `TauCeti.norm_starProjection_add_sub_sq_le_of_penalizedCriterion_le`: the pointwise oracle
  inequality.
* `TauCeti.integrable_and_integral_norm_starProjection_sub_sq_le`,
  `TauCeti.integral_norm_starProjection_sub_sq_div_le`: the oracle inequality for `κ ≥ 8`, with
  the constant `23`.
* `TauCeti.penalized_model_selection`: the oracle inequality with unspecified constants.

## References

* C. Giraud, *Introduction to High-Dimensional Statistics*, 2nd ed., Chapman and Hall/CRC, 2021,
  Theorem 2.2, p. 37.
* P. Massart, *Concentration Inequalities and Model Selection*, Lecture Notes in Mathematics
  1896, Springer, 2007, Theorem 4.2, p. 90.

The pointwise oracle inequality and the bound of the expected excess are adapted from
B. Braams, `lean-CKSD` (https://github.com/bjbraams/lean-CKSD),
`CKSD/Nonparametric/ModelSelection.lean` and `CKSD/Nonparametric/GaussianProjection.lean`; the
residual and risk expansions they use, in `TauCeti.Analysis.InnerProductSpace.Projection.Perturbed`,
are credited there.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

/-- The arithmetic of the excess bound: with `c ≥ 16 σ² (D + log (1 / q))` the factor
`exp (-c / (16 σ²))` absorbs `√2 ^ (D + 1)` and leaves the weight `q`. -/
private theorem mul_exp_mul_sqrt_two_pow_le {σ c q : ℝ} {D k : ℕ} (hq0 : 0 < q)
    (hk : k ≤ D + 1) (hc : 16 * σ ^ 2 * (D + Real.log (1 / q)) ≤ c) :
    16 * σ ^ 2 * Real.exp (-c / (16 * σ ^ 2)) * √2 ^ k ≤ 16 * √2 * σ ^ 2 * q := by
  by_cases hσ : σ = 0
  · simp [hσ]
  set x := Real.log (1 / q) with hx
  have hexp : Real.exp (-c / (16 * σ ^ 2)) ≤ Real.exp (-(D : ℝ)) * q := by
    have hqexp : q = Real.exp (-x) := by
      rw [hx, Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
    rw [hqexp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hsq : √2 ^ D ≤ Real.exp D := by
    rw [← Real.exp_one_pow]
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ D
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hED : Real.exp (-(D : ℝ)) * √2 ^ D ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]; exact hsq
  calc 16 * σ ^ 2 * Real.exp (-c / (16 * σ ^ 2)) * √2 ^ k
      ≤ 16 * σ ^ 2 * (Real.exp (-(D : ℝ)) * q) * √2 ^ (D + 1) := by
        gcongr
    _ = 16 * √2 * σ ^ 2 * q * (Real.exp (-(D : ℝ)) * √2 ^ D) := by ring
    _ ≤ 16 * √2 * σ ^ 2 * q * 1 := by gcongr
    _ = 16 * √2 * σ ^ 2 * q := mul_one _

/-- The chi-squared moment generating function with `k` degrees of freedom at `1 / 4`:
`(1 - 2 / 4) ^ (-k / 2) = √2 ^ k`. -/
private theorem one_sub_two_mul_inv_four_rpow (k : ℕ) :
    (1 - 2 * 4⁻¹ : ℝ) ^ (-(k / 2 : ℝ)) = √2 ^ k := by
  have h : (1 - 2 * 4⁻¹ : ℝ) = 2⁻¹ := by norm_num
  rw [h, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg,
    Real.rpow_div_two_eq_sqrt _ zero_le_two, Real.rpow_natCast]

end TauCeti

namespace Submodule

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The expected positive part of `4 σ² ‖P_K ξ‖² - c`, for `ξ` standard Gaussian, a subspace `K`
of dimension at most `D + 1` and `c ≥ 16 σ² (D + log (1 / q))` with `q > 0`, is at most
`16 √2 σ² q`. -/
theorem lintegral_ofReal_norm_starProjection_sq_sub_le (K : Submodule ℝ E) {σ c q : ℝ} {D : ℕ}
    (hq0 : 0 < q) (hK : Module.finrank ℝ K ≤ D + 1)
    (hc : 16 * σ ^ 2 * (D + Real.log (1 / q)) ≤ c) :
    ∫⁻ ξ, ENNReal.ofReal (4 * σ ^ 2 * ‖K.starProjection ξ‖ ^ 2 - c) ∂stdGaussian E ≤
      ENNReal.ofReal (16 * √2 * σ ^ 2 * q) := by
  by_cases hσ : σ = 0
  · subst σ
    have hc0 : 0 ≤ c := by simpa using hc
    simp [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hc0)]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hpt (ξ : E) : ENNReal.ofReal (4 * σ ^ 2 * ‖K.starProjection ξ‖ ^ 2 - c) ≤
      ENNReal.ofReal (16 * σ ^ 2 * Real.exp (-c / (16 * σ ^ 2))) *
        ENNReal.ofReal (Real.exp (4⁻¹ * ‖K.starProjection ξ‖ ^ 2)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    set w := ‖K.starProjection ξ‖ ^ 2
    have h1 := Real.add_one_le_exp ((4 * σ ^ 2 * w - c) / (16 * σ ^ 2))
    have h2 : (4 * σ ^ 2 * w - c) / (16 * σ ^ 2) = -c / (16 * σ ^ 2) + 4⁻¹ * w := by
      field_simp; ring
    rw [h2, Real.exp_add] at h1
    have h3 : 4 * σ ^ 2 * w - c = 16 * σ ^ 2 * (-c / (16 * σ ^ 2) + 4⁻¹ * w) := by
      field_simp; ring
    have : 0 < 16 * σ ^ 2 := by positivity
    rw [h3]
    nlinarith
  calc ∫⁻ ξ, ENNReal.ofReal (4 * σ ^ 2 * ‖K.starProjection ξ‖ ^ 2 - c) ∂stdGaussian E
      ≤ ∫⁻ ξ, ENNReal.ofReal (16 * σ ^ 2 * Real.exp (-c / (16 * σ ^ 2))) *
          ENNReal.ofReal (Real.exp (4⁻¹ * ‖K.starProjection ξ‖ ^ 2)) ∂stdGaussian E :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (16 * σ ^ 2 * Real.exp (-c / (16 * σ ^ 2))) *
          ENNReal.ofReal (√2 ^ Module.finrank ℝ K) := by
        rw [lintegral_const_mul _ (by fun_prop),
          lintegral_exp_mul_norm_starProjection_sq_stdGaussian K (by norm_num),
          TauCeti.one_sub_two_mul_inv_four_rpow]
    _ ≤ ENNReal.ofReal (16 * √2 * σ ^ 2 * q) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (TauCeti.mul_exp_mul_sqrt_two_pow_le hq0 hK hc)

end Gaussian

end Submodule

namespace TauCeti

section ModelSelection

variable {n : ℕ} {M : Type*}

/-- The penalized criterion `‖Y - P_{S m} Y‖² / n + pen m` of the model `m` at the observation
`Y`: the normalized residual sum of squares of the least-squares fit in `S m`, plus the
penalty. -/
noncomputable def penalizedCriterion (S : M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (pen : M → ℝ) (Y : EuclideanSpace ℝ (Fin n)) (m : M) : ℝ :=
  ‖Y - (S m).starProjection Y‖ ^ 2 / n + pen m

/-- Unfolding `penalizedCriterion`. -/
theorem penalizedCriterion_def (S : M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (pen : M → ℝ) (Y : EuclideanSpace ℝ (Fin n)) (m : M) :
    penalizedCriterion S pen Y m = ‖Y - (S m).starProjection Y‖ ^ 2 / n + pen m := (rfl)

/-- **Existence of a measurable penalized selector.** If the penalty dominates
`κ σ² (dim S m + log (1 / π m)) / n` for positive summable weights `π`, `κ > 0` and `σ ≠ 0`,
then the penalized criterion has a minimizer at every observation, and there is a measurable
selector of one. -/
theorem exists_measurable_penalizedSelector (hn : 0 < n) [Countable M] [Nonempty M]
    [MeasurableSpace M] (S : M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (π pen : M → ℝ) {κ σ : ℝ} (hκ : 0 < κ) (hσ : σ ≠ 0) (hπ : ∀ m, 0 < π m) (hsum : Summable π)
    (hpen : ∀ m, κ * σ ^ 2 * (Module.finrank ℝ (S m) + Real.log (1 / π m)) / n ≤ pen m) :
    ∃ mh : EuclideanSpace ℝ (Fin n) → M, Measurable mh ∧
      ∀ Y m, penalizedCriterion S pen Y (mh Y) ≤ penalizedCriterion S pen Y m := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hc (m : M) : Measurable fun Y ↦ penalizedCriterion S pen Y m := by
    simp only [penalizedCriterion_def]; fun_prop
  refine exists_measurable_forall_le (penalizedCriterion S pen)
    (fun m m' ↦ measurableSet_le (hc m) (hc m')) fun Y ↦ ?_
  -- At `Y` only finitely many models have a penalty below the criterion of a fixed model `m₀`,
  -- since their weights are bounded below.
  obtain ⟨m₀⟩ := ‹Nonempty M›
  set a := κ * σ ^ 2 / n with ha
  have ha0 : 0 < a := div_pos (by positivity) hnR
  set L := penalizedCriterion S pen Y m₀
  have hfin : {m | Real.exp (-L / a) ≤ π m}.Finite := by
    have := hsum.tendsto_cofinite_zero.eventually (eventually_lt_nhds (Real.exp_pos (-L / a)))
    rw [Filter.eventually_cofinite] at this
    simpa only [not_lt] using this
  have hsub : {m | penalizedCriterion S pen Y m ≤ L}.Finite := hfin.subset fun m hm ↦ by
    have h1 : a * Real.log (1 / π m) ≤ pen m := by
      refine le_trans ?_ (hpen m)
      rw [ha, div_mul_eq_mul_div]
      gcongr
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have h2 : pen m ≤ L :=
      (le_add_of_nonneg_left (by positivity)).trans (hm : penalizedCriterion S pen Y m ≤ L)
    rw [one_div, Real.log_inv] at h1
    rw [Set.mem_ofPred_eq, ← Real.le_log_iff_exp_le (hπ m), div_le_iff₀ ha0]
    linarith
  obtain ⟨m, -, hmin⟩ := Set.exists_min_image _ (penalizedCriterion S pen Y) hsub
    ⟨m₀, le_refl L⟩
  refine ⟨m, fun m' ↦ ?_⟩
  rcases le_total (penalizedCriterion S pen Y m') L with h | h
  · exact hmin m' h
  · exact (hmin m₀ (le_refl L)).trans h

/-- **The pointwise oracle inequality.** If the model `mh` has a criterion at `f + ε` no larger
than that of `m`, then
`‖P_{S mh} (f + ε) - f‖² ≤ 2 (‖f - P_{S m} f‖² + n pen m) + 4 ⟪f - P_{S m} f, ε⟫ +
(4 ‖P_K ε‖² - 2 n pen mh)`, where `K` is `S mh` with the direction `f - P_{S mh} f` adjoined. -/
theorem norm_starProjection_add_sub_sq_le_of_penalizedCriterion_le (hn : 0 < n)
    (S : M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (pen : M → ℝ) (mh m : M)
    (f ε : EuclideanSpace ℝ (Fin n))
    (hsel : penalizedCriterion S pen (f + ε) mh ≤ penalizedCriterion S pen (f + ε) m) :
    ‖(S mh).starProjection (f + ε) - f‖ ^ 2 ≤
      2 * (‖f - (S m).starProjection f‖ ^ 2 + n * pen m) +
        4 * ⟪f - (S m).starProjection f, ε⟫ +
        (4 * ‖(S mh ⊔ ℝ ∙ (f - (S mh).starProjection f)).starProjection ε‖ ^ 2 -
          2 * n * pen mh) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- Clear the denominator `n` in the comparison of the two criteria.
  have hsel' : ‖(f + ε) - (S mh).starProjection (f + ε)‖ ^ 2 + n * pen mh ≤
      ‖(f + ε) - (S m).starProjection (f + ε)‖ ^ 2 + n * pen m := by
    have h := mul_le_mul_of_nonneg_left hsel hnR.le
    simpa only [penalizedCriterion_def, mul_add, mul_div_cancel₀ _ hnR.ne'] using h
  have e1 := Submodule.norm_sub_starProjection_add_sq (S mh) f ε
  have e2 := Submodule.norm_sub_starProjection_add_sq (S m) f ε
  have h1 := neg_two_mul_inner_le (f - (S mh).starProjection f) ε
  have h3 := Submodule.norm_starProjection_sup_span_singleton_sq (S mh)
    (Submodule.sub_starProjection_mem_orthogonal f) ε
  rw [Submodule.norm_starProjection_add_sub_sq, h3]
  linarith [sq_nonneg ‖(S m).starProjection ε‖, sq_nonneg ‖(S mh).starProjection ε‖]

/-- Positive weights with `∑ π m ≤ 1` satisfy `log (1 / π m) ≥ 0`. -/
private theorem log_one_div_weight_nonneg {π : M → ℝ} (hπ : ∀ m, 0 < π m) (hsum : Summable π)
    (hsum1 : ∑' m, π m ≤ 1) (m : M) : 0 ≤ Real.log (1 / π m) :=
  Real.log_nonneg (one_le_one_div (hπ m) ((hsum.le_tsum m fun j _ ↦ (hπ j).le).trans hsum1))

variable [Countable M]

/-- The expected sum over the models of the positive parts of the excesses
`4 σ² ‖P_{K m} ξ‖² - 2 n pen m` is at most `16 √2 σ²`. -/
private theorem lintegral_tsum_excess_le (hn : 0 < n)
    (K : M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (d : M → ℕ)
    (hK : ∀ m, Module.finrank ℝ (K m) ≤ d m + 1) (π pen : M → ℝ) {κ σ : ℝ} (hκ : 8 ≤ κ)
    (hπ : ∀ m, 0 < π m) (hsum : Summable π) (hsum1 : ∑' m, π m ≤ 1)
    (hpen : ∀ m, κ * σ ^ 2 * (d m + Real.log (1 / π m)) / n ≤ pen m) :
    ∫⁻ ξ, ∑' m, ENNReal.ofReal (4 * σ ^ 2 * ‖(K m).starProjection ξ‖ ^ 2 - 2 * n * pen m)
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤ ENNReal.ofReal (16 * √2 * σ ^ 2) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hc (m : M) : 16 * σ ^ 2 * (d m + Real.log (1 / π m)) ≤ 2 * n * pen m := by
    have hx := log_one_div_weight_nonneg hπ hsum hsum1 m
    have h0 : 0 ≤ σ ^ 2 * (d m + Real.log (1 / π m)) := by positivity
    have h1 := (div_le_iff₀ hnR).1 (hpen m)
    nlinarith [mul_le_mul_of_nonneg_right hκ h0]
  rw [lintegral_tsum fun m ↦ by fun_prop]
  calc ∑' m, ∫⁻ ξ, ENNReal.ofReal (4 * σ ^ 2 * ‖(K m).starProjection ξ‖ ^ 2 - 2 * n * pen m)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n))
      ≤ ∑' m, ENNReal.ofReal (16 * √2 * σ ^ 2 * π m) :=
        tsum_le_tsum fun m ↦ Submodule.lintegral_ofReal_norm_starProjection_sq_sub_le (K m)
          (hπ m) (hK m) (hc m)
    _ = ENNReal.ofReal (∑' m, 16 * √2 * σ ^ 2 * π m) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (by positivity) (hπ m).le)
          (hsum.mul_left _)).symm
    _ ≤ ENNReal.ofReal (16 * √2 * σ ^ 2) := by
        rw [tsum_mul_left]
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) hsum1)

variable [MeasurableSpace M] [MeasurableSingletonClass M]

/-- **Oracle inequality against one model.** For a penalty dominating
`κ σ² (dim S m + log (1 / π m)) / n` with `κ ≥ 8` and a measurable penalized selector `mh`, the
squared error of the selected fit at `Y = f + σ ξ` is integrable, with expectation at most
`2 (‖f - P_{S m} f‖² + n pen m) + 16 √2 σ²` for every model `m`. -/
theorem integrable_and_integral_norm_starProjection_sub_sq_le (hn : 0 < n)
    (S : M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (π pen : M → ℝ) {κ σ : ℝ}
    (f : EuclideanSpace ℝ (Fin n)) {mh : EuclideanSpace ℝ (Fin n) → M} (hκ : 8 ≤ κ)
    (hπ : ∀ m, 0 < π m) (hsum : Summable π) (hsum1 : ∑' m, π m ≤ 1)
    (hpen : ∀ m, κ * σ ^ 2 * (Module.finrank ℝ (S m) + Real.log (1 / π m)) / n ≤ pen m)
    (hmh : Measurable mh)
    (hsel : ∀ Y m, penalizedCriterion S pen Y (mh Y) ≤ penalizedCriterion S pen Y m) (m : M) :
    Integrable (fun ξ ↦ ‖(S (mh (f + σ • ξ))).starProjection (f + σ • ξ) - f‖ ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
      ∫ ξ, ‖(S (mh (f + σ • ξ))).starProjection (f + σ • ξ) - f‖ ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
        2 * (‖f - (S m).starProjection f‖ ^ 2 + n * pen m) + 16 * √2 * σ ^ 2 := by
  set μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hY : Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦ f + σ • ξ := by fun_prop
  set K : M → Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    fun m' ↦ S m' ⊔ ℝ ∙ (f - (S m').starProjection f)
  have hKrank (m' : M) : Module.finrank ℝ (K m') ≤ Module.finrank ℝ (S m') + 1 :=
    Submodule.finrank_sup_span_singleton_le _ _
  set Z : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun ξ ↦
    ∑' m', ENNReal.ofReal (4 * σ ^ 2 * ‖(K m').starProjection ξ‖ ^ 2 - 2 * n * pen m')
  have hZm : Measurable Z := Measurable.tsum fun m' ↦ by fun_prop
  have hZint : ∫⁻ ξ, Z ξ ∂μ ≤ ENNReal.ofReal (16 * √2 * σ ^ 2) :=
    lintegral_tsum_excess_le hn K _ hKrank π pen hκ hπ hsum hsum1 hpen
  have hZfin : ∫⁻ ξ, Z ξ ∂μ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZint
  have hZae : ∀ᵐ ξ ∂μ, Z ξ < ∞ := ae_lt_top hZm hZfin
  set g := f - (S m).starProjection f with hg
  set A := ‖g‖ ^ 2 + n * pen m with hA
  set H : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦ 2 * A + 4 * σ * ⟪g, ξ⟫ + (Z ξ).toReal with hH
  have hpt : ∀ᵐ ξ ∂μ, ‖(S (mh (f + σ • ξ))).starProjection (f + σ • ξ) - f‖ ^ 2 ≤ H ξ := by
    filter_upwards [hZae] with ξ hξ
    have h1 := norm_starProjection_add_sub_sq_le_of_penalizedCriterion_le hn S pen
      (mh (f + σ • ξ)) m f (σ • ξ) (hsel (f + σ • ξ) m)
    have h2 : 4 * σ ^ 2 * ‖(K (mh (f + σ • ξ))).starProjection ξ‖ ^ 2 -
        2 * n * pen (mh (f + σ • ξ)) ≤ (Z ξ).toReal := by
      refine (le_max_left _ 0).trans ?_
      rw [← ENNReal.toReal_ofReal']
      exact ENNReal.toReal_mono hξ.ne (le_tsum (fun m' ↦ ENNReal.ofReal
        (4 * σ ^ 2 * ‖(K m').starProjection ξ‖ ^ 2 - 2 * n * pen m')) _)
    rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_right] at h1
    simp only [hH, hA, hg]
    linarith
  have hTint : Integrable (fun ξ ↦ (Z ξ).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hZm.aemeasurable hZfin
  have hXint : Integrable (fun ξ ↦ ⟪g, ξ⟫) μ := IsGaussian.integrable_id.const_inner g
  have hH1 : Integrable (fun ξ ↦ 4 * σ * ⟪g, ξ⟫) μ := hXint.const_mul _
  have hH2 : Integrable (fun ξ ↦ 2 * A + 4 * σ * ⟪g, ξ⟫) μ := (integrable_const _).add hH1
  have hHint : Integrable H μ := hH2.add hTint
  have hX0 : ∫ ξ, ⟪g, ξ⟫ ∂μ = 0 := integral_strongDual_stdGaussian (innerSL ℝ g)
  have hT : ∫ ξ, (Z ξ).toReal ∂μ ≤ 16 * √2 * σ ^ 2 := by
    rw [integral_toReal hZm.aemeasurable hZae]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hZint
  have hmeas : Measurable fun ξ ↦ ‖(S (mh (f + σ • ξ))).starProjection (f + σ • ξ) - f‖ ^ 2 :=
    ((Submodule.measurable_starProjection_comp S (hmh.comp hY) hY).sub_const f).norm.pow_const 2
  have hint : Integrable (fun ξ ↦ ‖(S (mh (f + σ • ξ))).starProjection (f + σ • ξ) - f‖ ^ 2) μ :=
    hHint.mono' hmeas.aestronglyMeasurable
      (hpt.mono fun ξ hξ ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨hint, (integral_mono_ae hint hHint hpt).trans ?_⟩
  simp only [hH]
  rw [integral_add hH2 hTint, integral_add (integrable_const _) hH1, integral_const,
    integral_const_mul, hX0]
  simpa using hT

/-- **Oracle inequality with explicit constants.** For a penalty dominating
`κ σ² (dim S m + log (1 / π m)) / n` with `κ ≥ 8` and a measurable penalized selector `mh`,
`E ‖P_{S mh} Y - f‖² / n ≤ 23 (inf_m (‖f - P_{S m} f‖² / n + pen m) + σ² / n)` at
`Y = f + σ ξ`. -/
theorem integral_norm_starProjection_sub_sq_div_le (hn : 0 < n)
    (S : M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (π pen : M → ℝ) {κ σ : ℝ}
    (f : EuclideanSpace ℝ (Fin n)) {mh : EuclideanSpace ℝ (Fin n) → M} (hκ : 8 ≤ κ)
    (hπ : ∀ m, 0 < π m) (hsum : Summable π) (hsum1 : ∑' m, π m ≤ 1)
    (hpen : ∀ m, κ * σ ^ 2 * (Module.finrank ℝ (S m) + Real.log (1 / π m)) / n ≤ pen m)
    (hmh : Measurable mh)
    (hsel : ∀ Y m, penalizedCriterion S pen Y (mh Y) ≤ penalizedCriterion S pen Y m) :
    ∫ ξ, ‖(S (mh (f + σ • ξ))).starProjection (f + σ • ξ) - f‖ ^ 2 / n
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      23 * ((⨅ m, (‖f - (S m).starProjection f‖ ^ 2 / n + pen m)) + σ ^ 2 / n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have : Nonempty M := ⟨mh 0⟩
  have h23 : 16 * √2 ≤ 23 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hpen0 (m : M) : 0 ≤ pen m := by
    refine le_trans ?_ (hpen m)
    have := log_one_div_weight_nonneg hπ hsum hsum1 m
    positivity
  have hmodel (m : M) :
      ∫ ξ, ‖(S (mh (f + σ • ξ))).starProjection (f + σ • ξ) - f‖ ^ 2 / n
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
        23 * (‖f - (S m).starProjection f‖ ^ 2 / n + pen m + σ ^ 2 / n) := by
    have hm := (integrable_and_integral_norm_starProjection_sub_sq_le hn S π pen f hκ hπ hsum
      hsum1 hpen hmh hsel m).2
    rw [integral_div]
    calc
      _ ≤ (2 * (‖f - (S m).starProjection f‖ ^ 2 + n * pen m) + 16 * √2 * σ ^ 2) / n :=
        div_le_div_of_nonneg_right hm hnR.le
      _ ≤ (23 * (‖f - (S m).starProjection f‖ ^ 2 + n * pen m) + 23 * σ ^ 2) / n := by
        gcongr
        · exact add_nonneg (sq_nonneg _) (mul_nonneg hnR.le (hpen0 m))
        · norm_num
      _ = 23 * (‖f - (S m).starProjection f‖ ^ 2 / n + pen m + σ ^ 2 / n) := by
        field_simp
  have hb : BddBelow (range fun m ↦ ‖f - (S m).starProjection f‖ ^ 2 / n + pen m) :=
    ⟨0, forall_mem_range.mpr fun m ↦ add_nonneg (by positivity) (hpen0 m)⟩
  rw [ciInf_add hb, Real.mul_iInf_of_nonneg (by norm_num)]
  exact le_ciInf hmodel

end ModelSelection

/-- **Oracle inequality for penalized model selection** (Giraud, Theorem 2.2): there is a
universal `κ₀` such that for every `κ > κ₀` there is a constant `C` with
`E ‖P_{S mh} Y - f‖² / n ≤ C (inf_m (‖f - P_{S m} f‖² / n + pen m) + σ² / n)` for every
measurable penalized selector `mh` with a penalty dominating
`κ σ² (dim S m + log (1 / π m)) / n`. Here `κ₀ = 8` and `C = 23`. -/
theorem penalized_model_selection :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ > κ₀, ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 0 < n → ∀ {M : Type} [Countable M] [MeasurableSpace M]
        [MeasurableSingletonClass M] (S : M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
        (π pen : M → ℝ) (σ : ℝ) (f : EuclideanSpace ℝ (Fin n))
        (mh : EuclideanSpace ℝ (Fin n) → M),
        (∀ m, 0 < π m) → Summable π → ∑' m, π m ≤ 1 →
        (∀ m, κ * σ ^ 2 * (Module.finrank ℝ (S m) + Real.log (1 / π m)) / n ≤ pen m) →
        Measurable mh → (∀ Y m, penalizedCriterion S pen Y (mh Y) ≤ penalizedCriterion S pen Y m) →
        Integrable (fun ξ ↦ ‖(S (mh (f + σ • ξ))).starProjection (f + σ • ξ) - f‖ ^ 2)
            (stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
          ∫ ξ, ‖(S (mh (f + σ • ξ))).starProjection (f + σ • ξ) - f‖ ^ 2 / n
              ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
            C * ((⨅ m, (‖f - (S m).starProjection f‖ ^ 2 / n + pen m)) + σ ^ 2 / n) := by
  refine ⟨8, by norm_num, fun κ hκ ↦ ⟨23, by norm_num, ?_⟩⟩
  intro n hn M _ _ _ S π pen σ f mh hπ hsum hsum1 hpen hmh hsel
  exact ⟨(integrable_and_integral_norm_starProjection_sub_sq_le hn S π pen f hκ.le hπ hsum
    hsum1 hpen hmh hsel (mh 0)).1,
    integral_norm_starProjection_sub_sq_div_le hn S π pen f hκ.le hπ hsum hsum1 hpen hmh hsel⟩

end TauCeti
