/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.RandomField.MetricEntropy
public import TauCeti.Statistics.Learning.Rademacher.Basic
import TauCeti.Analysis.Normed.Module.RademacherSum.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.RandomField.GaussianField.Dudley
import TauCeti.Statistics.Learning.Rademacher.Bounded

/-!
# Dudley's entropy bound for the empirical Rademacher complexity

Let `f : T → Z → ℝ` be a class of functions and `z` a sample of size `n`. Under uniform random
signs `σ`, the Rademacher process `t ↦ n^{-1/2} ∑ i, σ_i f t (z i)` has sub-Gaussian increments for
its canonical distance, which is the distance of `f s` and `f t` in `L²` of the empirical measure of
the sample. So Dudley's entropy bound applies to it: `√n` times the empirical Rademacher complexity
is at most `12 ∫_0^{D/2} (log N(ε))^{1/2} dε`, where `N(ε)` are the covering numbers of the class
for that distance and `D` is its diameter.

## Main definitions

* `TauCeti.rademacherProcess f z`: the Rademacher process of the class `f` on the sample `z`.

## Main results

* `TauCeti.canonicalDist_rademacherProcess`: the canonical distance of the Rademacher process, under
  uniform random signs.
* `TauCeti.canonicalDist_rademacherProcess_indicator`: the same for a class of indicators of sets.
* `TauCeti.hasSubgaussianMGF_sum_labelSign_mul`: for uniform random signs `σ`, the sum
  `∑ i, σ_i x i` is sub-Gaussian with variance proxy `∑ i, x i ^ 2`.
* `TauCeti.hasSubgaussianMGF_rademacherProcess_sub`: the increments of the Rademacher process are
  sub-Gaussian for its canonical distance.
* `TauCeti.expect_rademacherProcess` and `TauCeti.expect_iSup_rademacherProcess`: the process has
  mean zero, and its expected supremum is `√n` times the empirical Rademacher complexity of the
  class, if the class is bounded on the sample.
* `TauCeti.ofReal_sqrt_mul_toENNReal_empiricalRademacherComplexity_le_entropyIntegral`: the entropy
  bound, for every class. If `n ≥ 1` and the class is unbounded on the sample, both sides are `∞`.

## References

* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University, 2016,
  Corollary 5.25 (Dudley) and Section 7.1 (symmetrization).
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, Section 13.1.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal symmDiff

namespace TauCeti

variable {T Z : Type*} {n : ℕ}

/-- The Rademacher process of a class `f` on a sample `z` of size `n`: the normalized signed sums
`n^{-1/2} ∑ i, σ_i f t (z i)`, indexed by `t`, as functions of the sign vector `σ`. -/
def rademacherProcess (f : T → Z → ℝ) (z : Fin n → Z) (t : T) (σ : Fin n → Bool) : ℝ :=
  (√n)⁻¹ * ∑ i, labelSign (σ i) * f t (z i)

@[simp]
theorem rademacherProcess_apply (f : T → Z → ℝ) (z : Fin n → Z) (t : T) (σ : Fin n → Bool) :
    rademacherProcess f z t σ = (√n)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) :=
  (rfl)

/-- For uniform random signs, the canonical distance of the Rademacher process is
`(n⁻¹ ∑ i, (f s (z i) - f t (z i)) ^ 2)^{1/2}`, the distance of `f s` and `f t` in `L²` of the
empirical measure of the sample `z`. -/
theorem canonicalDist_rademacherProcess (f : T → Z → ℝ) (z : Fin n → Z) (s t : T) :
    canonicalDist (rademacherProcess f z) (uniformOn Set.univ) s t =
      √((∑ i, (f s (z i) - f t (z i)) ^ 2) / n) := by
  have hsub (σ : Fin n → Bool) : (rademacherProcess f z s σ - rademacherProcess f z t σ) ^ 2 =
      (n : ℝ)⁻¹ * ‖∑ i, labelUnit (σ i) • (f s (z i) - f t (z i))‖ ^ 2 := by
    simp only [rademacherProcess_apply, labelUnit_smul, smul_eq_mul, mul_sub, sum_sub_distrib,
      Real.norm_eq_abs, sq_abs]
    rw [← mul_sub, mul_pow, inv_pow, Real.sq_sqrt n.cast_nonneg]
  rw [canonicalDist_def, Probability.integral_uniformOn_univ_eq_expect]
  simp_rw [hsub]
  rw [← mul_expect, expect_comp_labelUnit
    (fun ε : Fin n → ℤˣ ↦ ‖∑ i, ε i • (f s (z i) - f t (z i))‖ ^ 2),
    expect_norm_sum_units_smul_sq ℝ, inv_mul_eq_div]
  simp only [Real.norm_eq_abs, sq_abs]

/-- For uniform random signs, the canonical distance of the Rademacher process of a class of
indicators of sets `s t` is the square root of the proportion of sample points in `s t ∆ s t'`. -/
theorem canonicalDist_rademacherProcess_indicator (s : T → Set Z)
    (z : Fin n → Z) (t t' : T) :
    canonicalDist (rademacherProcess (fun t ↦ (s t).indicator 1) z) (uniformOn Set.univ) t t' =
      √((uniformOn (Set.univ : Set (Fin n))).real (z ⁻¹' (s t ∆ s t'))) := by
  classical
  refine (canonicalDist_rademacherProcess (fun t ↦ (s t).indicator 1) z t t').trans ?_
  have h (i : Fin n) : ((s t).indicator (1 : Z → ℝ) (z i) - (s t').indicator 1 (z i)) ^ 2 =
      if i ∈ z ⁻¹' (s t ∆ s t') then 1 else 0 := by
    rw [← Set.apply_indicator_symmDiff (g := fun x : ℝ ↦ x ^ 2) neg_sq]
    simp [Set.indicator_apply, ite_pow, -Set.preimage_symmDiff]
  simp_rw [h]
  rw [sum_boole, Probability.uniformOn_univ_real, Set.ncard_eq_toFinset_card', Nat.card_fin,
    Set.filter_mem_univ_eq_toFinset]

/-- For uniform random signs `σ`, the sum `∑ i, σ_i x i` is sub-Gaussian with variance proxy
`∑ i, x i ^ 2`. -/
theorem hasSubgaussianMGF_sum_labelSign_mul {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    HasSubgaussianMGF (fun σ : ι → Bool ↦ ∑ i, labelSign (σ i) * x i) (∑ i, ‖x i‖₊ ^ 2)
      (uniformOn Set.univ) where
  integrable_exp_mul _ := .of_finite
  mgf_le u := by
    classical
    have hexp (σ : ι → Bool) : u * ∑ i, labelSign (σ i) * x i =
        ∑ i, labelSign (σ i) * (u * x i) := by
      simp only [mul_sum, mul_left_comm u]
    rw [mgf, Probability.integral_uniformOn_univ, smul_eq_mul,
      inv_mul_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
    simp only [hexp]
    refine (sum_exp_sum_labelSign_mul_le _).trans_eq ?_
    simp only [Fintype.card_pi, Fintype.card_bool, prod_const, card_univ, Nat.cast_pow,
      Nat.cast_ofNat, mul_pow, mul_comm (u ^ 2), ← sum_div, ← sum_mul, NNReal.coe_sum,
      NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs]

/-- For uniform random signs, the increments of the Rademacher process are sub-Gaussian, with
variance proxy the square of the canonical distance. -/
theorem hasSubgaussianMGF_rademacherProcess_sub (f : T → Z → ℝ) (z : Fin n → Z) (s t : T) :
    HasSubgaussianMGF (fun σ ↦ rademacherProcess f z s σ - rademacherProcess f z t σ)
      (canonicalDist (rademacherProcess f z) (uniformOn Set.univ) s t ^ 2).toNNReal
      (uniformOn Set.univ) := by
  have h := hasSubgaussianMGF_sum_labelSign_mul fun i ↦ (√n)⁻¹ * (f s (z i) - f t (z i))
  have hsum (σ : Fin n → Bool) : ∑ i, labelSign (σ i) * ((√n)⁻¹ * (f s (z i) - f t (z i))) =
      rademacherProcess f z s σ - rademacherProcess f z t σ := by
    simp only [rademacherProcess_apply, mul_left_comm _ (√n)⁻¹, ← mul_sum, mul_sub, sum_sub_distrib]
  have hc : ∑ i, ‖(√n)⁻¹ * (f s (z i) - f t (z i))‖₊ ^ 2 =
      (canonicalDist (rademacherProcess f z) (uniformOn Set.univ) s t ^ 2).toNNReal := by
    refine NNReal.coe_injective ?_
    rw [canonicalDist_rademacherProcess, Real.sq_sqrt (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    simp only [NNReal.coe_sum, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs, mul_pow,
      inv_pow, Real.sq_sqrt n.cast_nonneg, ← mul_sum]
    rw [inv_mul_eq_div]
  simpa only [hsum, hc] using h

/-- For uniform random signs, the Rademacher process has mean zero. -/
theorem expect_rademacherProcess (f : T → Z → ℝ) (z : Fin n → Z) (t : T) :
    𝔼 σ, rademacherProcess f z t σ = 0 := by
  simp only [rademacherProcess_apply]
  rw [← mul_expect, expect_sum_comm]
  simp_rw [← expect_mul, Fintype.expect_eq_sum_div_card, sum_labelSign_apply]
  simp

/-- For uniform random signs, the expected supremum of the Rademacher process of a class whose
values on the sample are bounded is `√n` times the empirical Rademacher complexity. For the empty
class both sides are `0`. -/
theorem expect_iSup_rademacherProcess (f : T → Z → ℝ) (z : Fin n → Z) {M : ℝ}
    (hM : ∀ t i, |f t (z i)| ≤ M) :
    𝔼 σ, ⨆ t, rademacherProcess f z t σ = √n * (empiricalRademacherComplexity f z).toReal := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  rw [empiricalRademacherComplexity_eq_coe f z hM, EReal.toReal_coe, mul_expect]
  refine expect_congr rfl fun σ _ ↦ ?_
  rw [Real.mul_iSup_of_nonneg (Real.sqrt_nonneg n)]
  refine iSup_congr fun t ↦ ?_
  rw [rademacherProcess_apply, ← mul_assoc, ← div_eq_mul_inv, Real.sqrt_div_self]

/-- Let `X` be a process on sign vectors that has mean zero at `c` for uniform random signs. Its
expected supremum exceeds by at most `ε` the expected maximum of `X t - X c` over some finite set of
indices `t`. -/
private theorem exists_finset_expect_iSup_le (X : T → (Fin n → Bool) → ℝ) {c : T}
    (hc : 𝔼 σ, X c σ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset T) (hF : F.Nonempty),
      𝔼 σ, ⨆ t, X t σ ≤ 𝔼 σ, F.sup' hF (fun t ↦ X t σ - X c σ) + ε := by
  classical
  have : Nonempty T := ⟨c⟩
  have hτ (σ : Fin n → Bool) : ∃ t, ⨆ t, X t σ < X t σ + ε := by
    obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ t, X t σ) hε)
    exact ⟨t, sub_lt_iff_lt_add.1 ht⟩
  choose τ hτ using hτ
  have hF : (univ.image τ).Nonempty := univ_nonempty.image τ
  refine ⟨univ.image τ, hF, ?_⟩
  calc 𝔼 σ, ⨆ t, X t σ
      ≤ 𝔼 σ, ((univ.image τ).sup' hF (fun t ↦ X t σ - X c σ) + X c σ + ε) :=
        expect_le_expect fun σ _ ↦ by
          have h := le_sup' (fun t ↦ X t σ - X c σ) (mem_image_of_mem τ (mem_univ σ))
          linarith only [h, hτ σ]
    _ = _ := by simp only [expect_add_distrib, hc, add_zero, expect_const univ_nonempty]

/-- The entropy bound for a class whose values on the sample are bounded. -/
private theorem ofReal_sqrt_mul_toReal_empiricalRademacherComplexity_le_entropyIntegral
    (f : T → Z → ℝ) (z : Fin n → Z) {M : ℝ} (hM : ∀ t i, |f t (z i)| ≤ M) :
    ENNReal.ofReal (√n * (empiricalRademacherComplexity f z).toReal) ≤
      12 * entropyIntegral (rademacherProcess f z) (uniformOn Set.univ)
        (canonicalDiam (rademacherProcess f z) (uniformOn Set.univ) / 2) := by
  rcases isEmpty_or_nonempty T with hT | ⟨⟨c⟩⟩
  · simp
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨F, hF, hle⟩ := exists_finset_expect_iSup_le (rademacherProcess f z)
    (expect_rademacherProcess f z c) (NNReal.coe_pos.2 hε)
  rw [expect_iSup_rademacherProcess f z hM, ← Probability.integral_uniformOn_univ_eq_expect] at hle
  refine (ENNReal.ofReal_le_ofReal hle).trans (ENNReal.ofReal_add_le.trans ?_)
  rw [ENNReal.ofReal_coe_nnreal]
  exact add_le_add_left (ofReal_integral_sup'_sub_le_entropyIntegral_of_hasSubgaussianMGF
    (isSecondOrderField_iff.2 fun _ ↦ .of_discrete)
      (hasSubgaussianMGF_rademacherProcess_sub f z) hF c) _

/-- A class of finite diameter for the canonical distance of its Rademacher process is bounded on
the sample. -/
private theorem exists_forall_abs_le_of_canonicalDiam_ne_top (f : T → Z → ℝ)
    (z : Fin n → Z)
    (h : canonicalDiam (rademacherProcess f z) (uniformOn Set.univ) ≠ ∞) :
    ∃ M, ∀ t i, |f t (z i)| ≤ M := by
  rcases isEmpty_or_nonempty T with hT | ⟨⟨c⟩⟩
  · exact ⟨0, isEmptyElim⟩
  set D := canonicalDiam (rademacherProcess f z) (uniformOn Set.univ)
  refine ⟨√n * D.toReal + ∑ i, |f c (z i)|, fun t i ↦ ?_⟩
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have hd := canonicalDist_le_of_canonicalDiam_le ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal h).ge t c
  rw [canonicalDist_rademacherProcess, Real.sqrt_div' _ hn.le, div_le_iff₀' (Real.sqrt_pos.2 hn)]
    at hd
  have hi : |f t (z i) - f c (z i)| ≤ √(∑ i, (f t (z i) - f c (z i)) ^ 2) :=
    Real.abs_le_sqrt (single_le_sum (f := fun i ↦ (f t (z i) - f c (z i)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ i))
  have hc := single_le_sum (f := fun i ↦ |f c (z i)|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)
  have := abs_sub_abs_le_abs_sub (f t (z i)) (f c (z i))
  linarith only [hd, hi, hc, this]

/-- **Dudley's entropy bound for the empirical Rademacher complexity.** For every class `f` and
every sample `z` of size `n`, `√n` times the empirical Rademacher complexity is at most
`12 ∫_0^{D/2} (log N(ε))^{1/2} dε`, as an inequality in `ℝ≥0∞`. The covering numbers `N(ε)` and the
diameter `D` are those of the class for the distance
`(n⁻¹ ∑ i, (f s (z i) - f t (z i)) ^ 2)^{1/2}` (`TauCeti.canonicalDist_rademacherProcess`). The
complexity `⊥` of the empty class counts as `0`. -/
theorem ofReal_sqrt_mul_toENNReal_empiricalRademacherComplexity_le_entropyIntegral
    (f : T → Z → ℝ) (z : Fin n → Z) :
    ENNReal.ofReal √n * (empiricalRademacherComplexity f z).toENNReal ≤
      12 * entropyIntegral (rademacherProcess f z) (uniformOn Set.univ)
        (canonicalDiam (rademacherProcess f z) (uniformOn Set.univ) / 2) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  set J := entropyIntegral (rademacherProcess f z) (uniformOn Set.univ)
    (canonicalDiam (rademacherProcess f z) (uniformOn Set.univ) / 2)
  rcases eq_or_ne J ∞ with htop | htop
  · simp [htop]
  -- a finite entropy integral makes the class bounded on the sample
  obtain ⟨M, hM⟩ := exists_forall_abs_le_of_canonicalDiam_ne_top f z
    ((isSecondOrderField_iff.2 fun _ ↦ .of_discrete).canonicalDiam_lt_top_of_entropyIntegral_lt_top
      htop.lt_top).ne
  have hR : empiricalRademacherComplexity f z ≠ ⊤ := by
    rw [empiricalRademacherComplexity_eq_coe f z hM]
    exact EReal.coe_ne_top _
  rw [EReal.toENNReal_of_ne_top hR, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact ofReal_sqrt_mul_toReal_empiricalRademacherComplexity_le_entropyIntegral f z hM

end TauCeti
