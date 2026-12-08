/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Projection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Penalized model selection

In the Gaussian regression model `Y = f + σ ξ` on `ℝⁿ`, with `ξ` standard Gaussian, let `(S m)`
be a countable family of linear models, with least-squares fits `P_{S m} Y`, and let `π` be
positive weights with `∑ π m ≤ 1`. A penalized selector minimizes the criterion
`‖Y - P_{S m} Y‖² / n + pen m` over `m`. When the penalty dominates
`κ σ² (dim S m + log (1 / π m)) / n`, a measurable minimizer exists, and for `κ ≥ 8` the selected
fit satisfies an oracle inequality: its risk is at most a constant times the best trade-off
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

* `TauCeti.exists_measurable_forall_le`: a countable family of measurable real functions, with
  a finite sublevel set at every point, has a measurable pointwise minimizer.
* `TauCeti.exists_measurable_penalizedSelector`: a measurable penalized selector exists.
* `Submodule.lintegral_exp_norm_starProjection_sq_div_four_stdGaussian`: the exponential moment
  `E exp (‖P_K ξ‖² / 4) = √2 ^ dim K`.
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

The residual and risk expansions, the pointwise oracle inequality and the bound of the expected
excess are adapted from B. Braams, `lean-CKSD` (https://github.com/bjbraams/lean-CKSD),
`CKSD/Nonparametric/ModelSelection.lean` and `CKSD/Nonparametric/GaussianProjection.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

section Selector

variable {X M : Type*} [MeasurableSpace X] [Countable M] [MeasurableSpace M]

/-- **Measurable minimizing selector.** Let `c x m` be real functions of `x`, measurable for each
`m` in a countable type, such that at every `x` some sublevel set `{m | c x m ≤ c x m₀}` is
finite. Then there is a measurable `mh` with `mh x` a minimizer of `c x`. The selector takes the
first minimizer in an enumeration of the index type. -/
theorem exists_measurable_forall_le (c : X → M → ℝ) (hc : ∀ m, Measurable fun x ↦ c x m)
    (hfin : ∀ x, ∃ m₀, {m | c x m ≤ c x m₀}.Finite) :
    ∃ mh : X → M, Measurable mh ∧ ∀ x m, c x (mh x) ≤ c x m := by
  obtain ⟨e, he⟩ := exists_injective_nat M
  set A : X → Set M := fun x ↦ {m | ∀ m', c x m ≤ c x m'} with hA
  have hne (x : X) : (A x).Nonempty := by
    obtain ⟨m₀, hm₀⟩ := hfin x
    obtain ⟨m, -, hmin⟩ := Set.exists_min_image _ (c x) hm₀ ⟨m₀, le_refl (c x m₀)⟩
    refine ⟨m, fun m' ↦ ?_⟩
    rcases le_total (c x m') (c x m₀) with h | h
    · exact hmin m' h
    · exact (hmin m₀ (le_refl (c x m₀))).trans h
  have hmin (x : X) : ∃ m ∈ A x, ∀ m' ∈ A x, e m ≤ e m' := by
    obtain ⟨m, hm, hle⟩ := (measure e).wf.has_min (A x) (hne x)
    exact ⟨m, hm, fun m' hm' ↦ not_lt.1 (hle m' hm')⟩
  choose mh hmh hle using hmin
  have hAm (m : M) : MeasurableSet {x | m ∈ A x} := by
    have : {x | m ∈ A x} = ⋂ m', {x | c x m ≤ c x m'} := by ext; simp [hA]
    rw [this]
    exact MeasurableSet.iInter fun m' ↦ measurableSet_le (hc m) (hc m')
  refine ⟨mh, measurable_to_countable' fun m ↦ ?_, fun x ↦ hmh x⟩
  have : mh ⁻¹' {m} = {x | m ∈ A x} ∩ ⋂ m', {x | m' ∈ A x → e m ≤ e m'} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter]
    refine ⟨fun h ↦ h ▸ ⟨hmh x, hle x⟩, fun h ↦ he ?_⟩
    exact le_antisymm (hle x m h.1) (h.2 _ (hmh x))
  rw [this]
  refine (hAm m).inter (MeasurableSet.iInter fun m' ↦ ?_)
  by_cases h : e m ≤ e m'
  · simp [h]
  · simp only [h, imp_false]
    exact (hAm m').compl

end Selector

/-- The arithmetic of the excess bound: with `2 n p ≥ 16 σ² (D + log (1 / q))` the factor
`exp (-2 n p / (16 σ²))` absorbs `√2 ^ (D + 1)` and leaves the weight `q`. -/
private theorem mul_exp_mul_sqrt_two_pow_le {σ κ p q : ℝ} {n D k : ℕ} (hn : 0 < n) (hσ : 0 < σ)
    (hκ : 8 ≤ κ) (hq0 : 0 < q) (hq1 : q ≤ 1) (hk : k ≤ D + 1)
    (hp : κ * σ ^ 2 * (D + Real.log (1 / q)) / n ≤ p) :
    16 * σ ^ 2 * Real.exp (-(2 * n * p) / (16 * σ ^ 2)) * √2 ^ k ≤ 16 * √2 * σ ^ 2 * q := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set x := Real.log (1 / q) with hx
  have hx0 : 0 ≤ x := Real.log_nonneg (by rw [le_div_iff₀ hq0]; linarith)
  have hDx : 16 * σ ^ 2 * (D + x) ≤ 2 * n * p := by
    have h1 : κ * σ ^ 2 * (D + x) ≤ n * p := by
      rw [div_le_iff₀ hnR] at hp; linarith
    have h2 : 8 * σ ^ 2 * (D + x) ≤ κ * σ ^ 2 * (D + x) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
    linarith
  have hexp : Real.exp (-(2 * n * p) / (16 * σ ^ 2)) ≤ Real.exp (-(D : ℝ)) * q := by
    rw [show q = Real.exp (-x) by
      rw [hx, Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv], ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hsq : √2 ^ D ≤ Real.exp D := by
    rw [← Real.exp_one_pow]
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ D
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hED : Real.exp (-(D : ℝ)) * √2 ^ D ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]; exact hsq
  calc 16 * σ ^ 2 * Real.exp (-(2 * n * p) / (16 * σ ^ 2)) * √2 ^ k
      ≤ 16 * σ ^ 2 * (Real.exp (-(D : ℝ)) * q) * √2 ^ (D + 1) := by
        gcongr
    _ = 16 * √2 * σ ^ 2 * q * (Real.exp (-(D : ℝ)) * √2 ^ D) := by ring
    _ ≤ 16 * √2 * σ ^ 2 * q * 1 := by gcongr
    _ = 16 * √2 * σ ^ 2 * q := mul_one _

end TauCeti

namespace Submodule

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : Submodule ℝ E)
  [K.HasOrthogonalProjection]

/-- Residual expansion for a perturbed point:
`‖(f + ε) - P (f + ε)‖² = ‖f - P f‖² + 2 ⟪f - P f, ε⟫ + ‖ε‖² - ‖P ε‖²`. -/
theorem norm_sub_starProjection_add_sq (f ε : E) :
    ‖(f + ε) - K.starProjection (f + ε)‖ ^ 2 =
      ‖f - K.starProjection f‖ ^ 2 + 2 * ⟪f - K.starProjection f, ε⟫ + ‖ε‖ ^ 2 -
        ‖K.starProjection ε‖ ^ 2 := by
  have h1 : (f + ε) - K.starProjection (f + ε) =
      (f - K.starProjection f) + (ε - K.starProjection ε) := by
    rw [map_add]; abel
  have h2 : ⟪f - K.starProjection f, K.starProjection ε⟫ = 0 :=
    Submodule.starProjection_inner_eq_zero f _ (K.starProjection_apply_mem ε)
  have h3 : ⟪K.starProjection ε, ε - K.starProjection ε⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero ε _ (K.starProjection_apply_mem ε)
  have h4 : ‖ε‖ ^ 2 = ‖K.starProjection ε‖ ^ 2 + ‖ε - K.starProjection ε‖ ^ 2 := by
    conv_lhs => rw [show ε = K.starProjection ε + (ε - K.starProjection ε) by abel]
    rw [norm_add_sq_real, h3]; ring
  rw [h1, norm_add_sq_real, inner_sub_right, h2, sub_zero]
  linarith

/-- Risk expansion for a perturbed point: `‖P (f + ε) - f‖² = ‖f - P f‖² + ‖P ε‖²`. -/
theorem norm_starProjection_add_sub_sq (f ε : E) :
    ‖K.starProjection (f + ε) - f‖ ^ 2 =
      ‖f - K.starProjection f‖ ^ 2 + ‖K.starProjection ε‖ ^ 2 := by
  have h1 : K.starProjection (f + ε) - f = K.starProjection ε - (f - K.starProjection f) := by
    rw [map_add]; abel
  have h2 : ⟪K.starProjection ε, f - K.starProjection f⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero f _ (K.starProjection_apply_mem ε)
  rw [h1, norm_sub_sq_real, h2]; ring

/-- Adjoining to `K` a direction `g` orthogonal to it: the squared norm of the projection onto
`K ⊔ ℝ ∙ g` is at least `‖P_K ε‖² + ⟪g, ε⟫² / ‖g‖²`. -/
theorem norm_starProjection_sq_add_le_sup_span {g : E} [(K ⊔ ℝ ∙ g).HasOrthogonalProjection]
    (hg : g ∈ Kᗮ) (ε : E) :
    ‖K.starProjection ε‖ ^ 2 + ⟪g, ε⟫ ^ 2 / ‖g‖ ^ 2 ≤ ‖(K ⊔ ℝ ∙ g).starProjection ε‖ ^ 2 := by
  set t := ⟪g, ε⟫ / ‖g‖ ^ 2 with ht
  set v := K.starProjection ε + t • g with hv
  have htg : t * ‖g‖ ^ 2 = ⟪g, ε⟫ := by
    rcases eq_or_ne g 0 with rfl | h0
    · simp
    · rw [ht, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))]
  have hmem : v ∈ K ⊔ ℝ ∙ g :=
    Submodule.add_mem_sup (K.starProjection_apply_mem ε)
      (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self g))
  have h0 : ⟪K.starProjection ε, g⟫ = 0 :=
    (Submodule.mem_orthogonal K g).1 hg _ (K.starProjection_apply_mem ε)
  have h1 : ⟪K.starProjection ε, ε⟫ = ‖K.starProjection ε‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (K.starProjection_apply_mem ε)]
  have hvv : ‖v‖ ^ 2 = ‖K.starProjection ε‖ ^ 2 + ⟪g, ε⟫ ^ 2 / ‖g‖ ^ 2 := by
    rw [hv, norm_add_sq_real, norm_smul, inner_smul_right, h0, mul_pow, Real.norm_eq_abs, sq_abs,
      sq t, mul_assoc, htg, ht]
    ring
  have hvε : ⟪v, ε⟫ = ‖v‖ ^ 2 := by
    rw [hvv, hv, inner_add_left, inner_smul_left, h1, ht]
    simp only [conj_trivial]
    ring
  have hle : ‖v‖ ^ 2 ≤ ‖v‖ * ‖(K ⊔ ℝ ∙ g).starProjection ε‖ := by
    rw [← hvε, ← Submodule.starProjection_eq_self_iff.2 hmem,
      Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 hmem]
    exact real_inner_le_norm _ _
  rw [← hvv]
  have : ‖v‖ ≤ ‖(K ⊔ ℝ ∙ g).starProjection ε‖ := not_lt.1 fun h ↦ by
    nlinarith [norm_nonneg v, norm_nonneg ((K ⊔ ℝ ∙ g).starProjection ε)]
  exact pow_le_pow_left₀ (norm_nonneg v) this 2

end Projection

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Exponential moment of a projected standard Gaussian vector**:
`E exp (‖P_K ξ‖² / 4) = √2 ^ dim K`, the moment generating function of the chi-squared law with
`dim K` degrees of freedom at `1 / 4`. -/
theorem lintegral_exp_norm_starProjection_sq_div_four_stdGaussian (K : Submodule ℝ E) :
    ∫⁻ ξ, ENNReal.ofReal (Real.exp (‖K.starProjection ξ‖ ^ 2 / 4)) ∂stdGaussian E =
      ENNReal.ofReal (√2 ^ Module.finrank ℝ K) := by
  set k := Module.finrank ℝ K
  have hval : mgf id (TauCeti.Probability.chiSquaredMeasure k) (1 / 4) = √2 ^ k := by
    rw [TauCeti.Probability.mgf_id_chiSquaredMeasure (Nat.cast_nonneg k) (by norm_num),
      show (1 - 2 * (1 / 4 : ℝ)) = 2⁻¹ by norm_num, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), neg_neg, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hint : Integrable (fun x : ℝ ↦ Real.exp (1 / 4 * id x))
      (TauCeti.Probability.chiSquaredMeasure k) := by
    by_contra h
    have h0 : mgf id (TauCeti.Probability.chiSquaredMeasure k) (1 / 4) = 0 := integral_undef h
    rw [hval] at h0
    exact (pow_pos (Real.sqrt_pos.2 two_pos) k).ne' h0
  have hlin : ∫⁻ x, ENNReal.ofReal (Real.exp (1 / 4 * id x))
      ∂TauCeti.Probability.chiSquaredMeasure k = ENNReal.ofReal (√2 ^ k) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ (Real.exp_pos _).le)]
    exact congrArg ENNReal.ofReal hval
  rw [← hlin, ← K.map_norm_sq_starProjection_stdGaussian, lintegral_map (by fun_prop) (by fun_prop)]
  refine lintegral_congr fun ξ ↦ ?_
  rw [id, div_eq_inv_mul, one_div]

/-- The expected positive part of `4 σ² ‖P_K ξ‖² - 2 n p`, for `ξ` standard Gaussian, a
subspace `K` of dimension at most `D + 1` and `p ≥ κ σ² (D + log (1 / q)) / n` with `κ ≥ 8`, is at
most `16 √2 σ² q`. -/
theorem lintegral_ofReal_norm_starProjection_sq_sub_le (K : Submodule ℝ E) {σ κ p q : ℝ}
    {n D : ℕ} (hn : 0 < n) (hσ : 0 < σ) (hκ : 8 ≤ κ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hK : Module.finrank ℝ K ≤ D + 1) (hp : κ * σ ^ 2 * (D + Real.log (1 / q)) / n ≤ p) :
    ∫⁻ ξ, ENNReal.ofReal (4 * σ ^ 2 * ‖K.starProjection ξ‖ ^ 2 - 2 * n * p) ∂stdGaussian E ≤
      ENNReal.ofReal (16 * √2 * σ ^ 2 * q) := by
  set c := 2 * n * p
  have hpt (ξ : E) : ENNReal.ofReal (4 * σ ^ 2 * ‖K.starProjection ξ‖ ^ 2 - c) ≤
      ENNReal.ofReal (16 * σ ^ 2 * Real.exp (-c / (16 * σ ^ 2))) *
        ENNReal.ofReal (Real.exp (‖K.starProjection ξ‖ ^ 2 / 4)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    set w := ‖K.starProjection ξ‖ ^ 2
    have h1 := Real.add_one_le_exp ((4 * σ ^ 2 * w - c) / (16 * σ ^ 2))
    have h2 : (4 * σ ^ 2 * w - c) / (16 * σ ^ 2) = -c / (16 * σ ^ 2) + w / 4 := by
      field_simp; ring
    rw [h2, Real.exp_add] at h1
    have h3 : 4 * σ ^ 2 * w - c = 16 * σ ^ 2 * (-c / (16 * σ ^ 2) + w / 4) := by
      field_simp; ring
    have : 0 < 16 * σ ^ 2 := by positivity
    rw [h3]
    nlinarith
  calc ∫⁻ ξ, ENNReal.ofReal (4 * σ ^ 2 * ‖K.starProjection ξ‖ ^ 2 - c) ∂stdGaussian E
      ≤ ∫⁻ ξ, ENNReal.ofReal (16 * σ ^ 2 * Real.exp (-c / (16 * σ ^ 2))) *
          ENNReal.ofReal (Real.exp (‖K.starProjection ξ‖ ^ 2 / 4)) ∂stdGaussian E :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (16 * σ ^ 2 * Real.exp (-c / (16 * σ ^ 2))) *
          ENNReal.ofReal (√2 ^ Module.finrank ℝ K) := by
        rw [lintegral_const_mul _ (by fun_prop),
          lintegral_exp_norm_starProjection_sq_div_four_stdGaussian]
    _ ≤ ENNReal.ofReal (16 * √2 * σ ^ 2 * q) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (TauCeti.mul_exp_mul_sqrt_two_pow_le hn hσ hκ hq0 hq1 hK hp)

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
`κ σ² (dim S m + log (1 / π m)) / n` for positive summable weights `π` and `κ, σ > 0`, then the
penalized criterion has a minimizer at every observation, and there is a measurable selector of
one. At a given observation only finitely many models have a penalty below the criterion of a
fixed model, since their weights are bounded below. -/
theorem exists_measurable_penalizedSelector (hn : 0 < n) [Countable M] [Nonempty M]
    [MeasurableSpace M] (S : M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (π pen : M → ℝ) {κ σ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (hπ : ∀ m, 0 < π m) (hsum : Summable π)
    (hpen : ∀ m, κ * σ ^ 2 * (Module.finrank ℝ (S m) + Real.log (1 / π m)) / n ≤ pen m) :
    ∃ mh : EuclideanSpace ℝ (Fin n) → M, Measurable mh ∧
      ∀ Y m, penalizedCriterion S pen Y (mh Y) ≤ penalizedCriterion S pen Y m := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine exists_measurable_forall_le (penalizedCriterion S pen)
    (fun m ↦ by simp only [penalizedCriterion_def]; fun_prop) fun Y ↦ ?_
  obtain ⟨m₀⟩ := ‹Nonempty M›
  set a := κ * σ ^ 2 / n with ha
  have ha0 : 0 < a := div_pos (by positivity) hnR
  set L := penalizedCriterion S pen Y m₀
  have hfin : {m | Real.exp (-L / a) ≤ π m}.Finite := by
    have := hsum.tendsto_cofinite_zero.eventually (eventually_lt_nhds (Real.exp_pos (-L / a)))
    rw [Filter.eventually_cofinite] at this
    simpa only [not_lt] using this
  refine ⟨m₀, hfin.subset fun m hm ↦ ?_⟩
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

local notation "𝔼ⁿ" => EuclideanSpace ℝ (Fin n)

/-- `-2 t ≤ a² / 2 + 2 t² / a²` for `t = ⟪g, ε⟫` and `a = ‖g‖`. -/
private theorem neg_two_mul_inner_le (g ε : 𝔼ⁿ) :
    -2 * ⟪g, ε⟫ ≤ ‖g‖ ^ 2 / 2 + 2 * (⟪g, ε⟫ ^ 2 / ‖g‖ ^ 2) := by
  by_cases hg : g = 0
  · subst hg; simp
  have hg' : ‖g‖ ≠ 0 := norm_ne_zero_iff.2 hg
  have h : 0 ≤ (‖g‖ ^ 2 + 2 * ⟪g, ε⟫) ^ 2 / (2 * ‖g‖ ^ 2) := by positivity
  have he : (‖g‖ ^ 2 + 2 * ⟪g, ε⟫) ^ 2 / (2 * ‖g‖ ^ 2) =
      ‖g‖ ^ 2 / 2 + 2 * ⟪g, ε⟫ + 2 * (⟪g, ε⟫ ^ 2 / ‖g‖ ^ 2) := by
    field_simp [hg']
    ring
  linarith

/-- **The pointwise oracle inequality.** If the model `mh` has a criterion at `f + ε` no larger
than that of `m`, then
`‖P_{S mh} (f + ε) - f‖² ≤ 2 (‖f - P_{S m} f‖² + n pen m) + 4 ⟪f - P_{S m} f, ε⟫ +
(4 ‖P_K ε‖² - 2 n pen mh)`, where `K` is `S mh` with the direction `f - P_{S mh} f` adjoined. -/
theorem norm_starProjection_add_sub_sq_le_of_penalizedCriterion_le (hn : 0 < n)
    (S : M → Submodule ℝ 𝔼ⁿ) (pen : M → ℝ) (mh m : M) (f ε : 𝔼ⁿ)
    (hsel : penalizedCriterion S pen (f + ε) mh ≤ penalizedCriterion S pen (f + ε) m) :
    ‖(S mh).starProjection (f + ε) - f‖ ^ 2 ≤
      2 * (‖f - (S m).starProjection f‖ ^ 2 + n * pen m) +
        4 * ⟪f - (S m).starProjection f, ε⟫ +
        (4 * ‖(S mh ⊔ ℝ ∙ (f - (S mh).starProjection f)).starProjection ε‖ ^ 2 -
          2 * n * pen mh) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [penalizedCriterion_def, penalizedCriterion_def, div_add' _ _ _ hnR.ne',
    div_add' _ _ _ hnR.ne', div_le_div_iff_of_pos_right hnR,
    Submodule.norm_sub_starProjection_add_sq, Submodule.norm_sub_starProjection_add_sq] at hsel
  rw [Submodule.norm_starProjection_add_sub_sq]
  have h1 := neg_two_mul_inner_le (f - (S mh).starProjection f) ε
  have h3 := Submodule.norm_starProjection_sq_add_le_sup_span (S mh)
    (Submodule.sub_starProjection_mem_orthogonal f) ε
  nlinarith

/-- Adjoining one vector to a subspace raises its dimension by at most `1`. -/
private theorem finrank_sup_span_singleton_le (K : Submodule ℝ 𝔼ⁿ) (v : 𝔼ⁿ) :
    Module.finrank ℝ ↥(K ⊔ ℝ ∙ v) ≤ Module.finrank ℝ K + 1 := by
  refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _)
  rcases eq_or_ne v 0 with rfl | hv
  · rw [Submodule.span_zero_singleton, finrank_bot]
    exact zero_le_one
  · exact (finrank_span_singleton hv).le

variable [Countable M]

/-- The expected sum over the models of the positive parts of the excesses
`4 σ² ‖P_{K m} ξ‖² - 2 n pen m` is at most `16 √2 σ²`. -/
private theorem lintegral_tsum_excess_le (hn : 0 < n) (K : M → Submodule ℝ 𝔼ⁿ) (d : M → ℕ)
    (hK : ∀ m, Module.finrank ℝ (K m) ≤ d m + 1) (π pen : M → ℝ) {κ σ : ℝ} (hκ : 8 ≤ κ)
    (hσ : 0 < σ) (hπ : ∀ m, 0 < π m) (hsum : Summable π) (hsum1 : ∑' m, π m ≤ 1)
    (hpen : ∀ m, κ * σ ^ 2 * (d m + Real.log (1 / π m)) / n ≤ pen m) :
    ∫⁻ ξ, ∑' m, ENNReal.ofReal (4 * σ ^ 2 * ‖(K m).starProjection ξ‖ ^ 2 - 2 * n * pen m)
      ∂stdGaussian 𝔼ⁿ ≤ ENNReal.ofReal (16 * √2 * σ ^ 2) := by
  have hπ1 (m : M) : π m ≤ 1 := (hsum.le_tsum m fun j _ ↦ (hπ j).le).trans hsum1
  rw [lintegral_tsum fun m ↦ by fun_prop]
  calc ∑' m, ∫⁻ ξ, ENNReal.ofReal (4 * σ ^ 2 * ‖(K m).starProjection ξ‖ ^ 2 - 2 * n * pen m)
        ∂stdGaussian 𝔼ⁿ
      ≤ ∑' m, ENNReal.ofReal (16 * √2 * σ ^ 2 * π m) :=
        tsum_le_tsum fun m ↦ Submodule.lintegral_ofReal_norm_starProjection_sq_sub_le (K m) hn hσ hκ
          (hπ m) (hπ1 m) (hK m) (hpen m)
    _ = ENNReal.ofReal (∑' m, 16 * √2 * σ ^ 2 * π m) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (by positivity) (hπ m).le)
          (hsum.mul_left _)).symm
    _ ≤ ENNReal.ofReal (16 * √2 * σ ^ 2) := by
        rw [tsum_mul_left]
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) hsum1)

variable [MeasurableSpace M] [MeasurableSingletonClass M]

/-- The fit of the selected model is a measurable function of the noise. -/
private theorem measurable_selected_fit (S : M → Submodule ℝ 𝔼ⁿ) (σ : ℝ) (f : 𝔼ⁿ)
    {mh : 𝔼ⁿ → M} (hmh : Measurable mh) :
    Measurable fun ξ : 𝔼ⁿ ↦ (S (mh (f + σ • ξ))).starProjection (f + σ • ξ) := by
  have h : Measurable fun p : 𝔼ⁿ × M ↦ (S p.2).starProjection p.1 :=
    measurable_from_prod_countable_left
      (f := fun p : 𝔼ⁿ × M ↦ (S p.2).starProjection p.1)
      fun m ↦ (S m).starProjection.continuous.measurable
  have h1 : Measurable fun ξ : 𝔼ⁿ ↦ f + σ • ξ := by fun_prop
  exact Measurable.comp (g := fun p : 𝔼ⁿ × M ↦ (S p.2).starProjection p.1)
    (f := fun ξ : 𝔼ⁿ ↦ (f + σ • ξ, mh (f + σ • ξ))) h (h1.prodMk (hmh.comp h1))

/-- **Oracle inequality against one model.** For a penalty dominating
`κ σ² (dim S m + log (1 / π m)) / n` with `κ ≥ 8` and a measurable penalized selector `mh`, the
squared error of the selected fit at `Y = f + σ ξ` is integrable, with expectation at most
`2 (‖f - P_{S m} f‖² + n pen m) + 16 √2 σ²` for every model `m`. -/
theorem integrable_and_integral_norm_starProjection_sub_sq_le (hn : 0 < n)
    (S : M → Submodule ℝ 𝔼ⁿ) (π pen : M → ℝ) {κ σ : ℝ} (f : 𝔼ⁿ) {mh : 𝔼ⁿ → M} (hκ : 8 ≤ κ)
    (hσ : 0 < σ) (hπ : ∀ m, 0 < π m) (hsum : Summable π) (hsum1 : ∑' m, π m ≤ 1)
    (hpen : ∀ m, κ * σ ^ 2 * (Module.finrank ℝ (S m) + Real.log (1 / π m)) / n ≤ pen m)
    (hmh : Measurable mh)
    (hsel : ∀ Y m, penalizedCriterion S pen Y (mh Y) ≤ penalizedCriterion S pen Y m) (m : M) :
    Integrable (fun ξ ↦ ‖(S (mh (f + σ • ξ))).starProjection (f + σ • ξ) - f‖ ^ 2)
        (stdGaussian 𝔼ⁿ) ∧
      ∫ ξ, ‖(S (mh (f + σ • ξ))).starProjection (f + σ • ξ) - f‖ ^ 2 ∂stdGaussian 𝔼ⁿ ≤
        2 * (‖f - (S m).starProjection f‖ ^ 2 + n * pen m) + 16 * √2 * σ ^ 2 := by
  set μ := stdGaussian 𝔼ⁿ
  set K : M → Submodule ℝ 𝔼ⁿ := fun m' ↦ S m' ⊔ ℝ ∙ (f - (S m').starProjection f)
  have hKrank (m' : M) : Module.finrank ℝ (K m') ≤ Module.finrank ℝ (S m') + 1 :=
    finrank_sup_span_singleton_le _ _
  set Z : 𝔼ⁿ → ℝ≥0∞ := fun ξ ↦
    ∑' m', ENNReal.ofReal (4 * σ ^ 2 * ‖(K m').starProjection ξ‖ ^ 2 - 2 * n * pen m')
  have hZm : Measurable Z := Measurable.tsum fun m' ↦ by fun_prop
  have hZint : ∫⁻ ξ, Z ξ ∂μ ≤ ENNReal.ofReal (16 * √2 * σ ^ 2) :=
    lintegral_tsum_excess_le hn K _ hKrank π pen hκ hσ hπ hsum hsum1 hpen
  have hZfin : ∫⁻ ξ, Z ξ ∂μ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZint
  have hZae : ∀ᵐ ξ ∂μ, Z ξ < ∞ := ae_lt_top hZm hZfin
  set g := f - (S m).starProjection f with hg
  set A := ‖g‖ ^ 2 + n * pen m with hA
  set H : 𝔼ⁿ → ℝ := fun ξ ↦ 2 * A + 4 * σ * ⟪g, ξ⟫ + (Z ξ).toReal with hH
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
    ((measurable_selected_fit S σ f hmh).sub_const f).norm.pow_const 2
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
    (S : M → Submodule ℝ 𝔼ⁿ) (π pen : M → ℝ) {κ σ : ℝ} (f : 𝔼ⁿ) {mh : 𝔼ⁿ → M} (hκ : 8 ≤ κ)
    (hσ : 0 < σ) (hπ : ∀ m, 0 < π m) (hsum : Summable π) (hsum1 : ∑' m, π m ≤ 1)
    (hpen : ∀ m, κ * σ ^ 2 * (Module.finrank ℝ (S m) + Real.log (1 / π m)) / n ≤ pen m)
    (hmh : Measurable mh)
    (hsel : ∀ Y m, penalizedCriterion S pen Y (mh Y) ≤ penalizedCriterion S pen Y m) :
    ∫ ξ, ‖(S (mh (f + σ • ξ))).starProjection (f + σ • ξ) - f‖ ^ 2 / n ∂stdGaussian 𝔼ⁿ ≤
      23 * ((⨅ m, (‖f - (S m).starProjection f‖ ^ 2 / n + pen m)) + σ ^ 2 / n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have : Nonempty M := ⟨mh 0⟩
  have h23 : 16 * √2 ≤ 23 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 23), ← sub_le_iff_le_add]
  refine le_ciInf fun m ↦ ?_
  have hm := (integrable_and_integral_norm_starProjection_sub_sq_le hn S π pen f hκ hσ hπ hsum
    hsum1 hpen hmh hsel m).2
  have hπ1 : π m ≤ 1 := (hsum.le_tsum m fun j _ ↦ (hπ j).le).trans hsum1
  have hpen0 : 0 ≤ pen m := by
    refine le_trans ?_ (hpen m)
    have : 0 ≤ Real.log (1 / π m) := Real.log_nonneg (by rw [le_div_iff₀ (hπ m)]; linarith)
    positivity
  rw [integral_div, sub_le_iff_le_add, div_le_iff₀ (by norm_num), div_le_iff₀ hnR]
  have h1 : (‖f - (S m).starProjection f‖ ^ 2 / n + pen m + σ ^ 2 / n) * 23 * n =
      23 * (‖f - (S m).starProjection f‖ ^ 2 + n * pen m) + 23 * σ ^ 2 := by
    field_simp
  rw [h1]
  nlinarith [sq_nonneg σ, sq_nonneg ‖f - (S m).starProjection f‖,
    mul_nonneg hnR.le hpen0]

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
        0 < σ → (∀ m, 0 < π m) → Summable π → ∑' m, π m ≤ 1 →
        (∀ m, κ * σ ^ 2 * (Module.finrank ℝ (S m) + Real.log (1 / π m)) / n ≤ pen m) →
        Measurable mh → (∀ Y m, penalizedCriterion S pen Y (mh Y) ≤ penalizedCriterion S pen Y m) →
        Integrable (fun ξ ↦ ‖(S (mh (f + σ • ξ))).starProjection (f + σ • ξ) - f‖ ^ 2)
            (stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
          ∫ ξ, ‖(S (mh (f + σ • ξ))).starProjection (f + σ • ξ) - f‖ ^ 2 / n
              ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
            C * ((⨅ m, (‖f - (S m).starProjection f‖ ^ 2 / n + pen m)) + σ ^ 2 / n) := by
  refine ⟨8, by norm_num, fun κ hκ ↦ ⟨23, by norm_num, ?_⟩⟩
  intro n hn M _ _ _ S π pen σ f mh hσ hπ hsum hsum1 hpen hmh hsel
  exact ⟨(integrable_and_integral_norm_starProjection_sub_sq_le hn S π pen f hκ.le hσ hπ hsum
    hsum1 hpen hmh hsel (mh 0)).1,
    integral_norm_starProjection_sub_sq_div_le hn S π pen f hκ.le hσ hπ hsum hsum1 hpen hmh hsel⟩

end TauCeti
