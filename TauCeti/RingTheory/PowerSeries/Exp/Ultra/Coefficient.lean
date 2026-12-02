/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Data.Finsupp.Factorial
import TauCeti.Data.Finsupp.Multiset
import TauCeti.RingTheory.MvPowerSeries.NormCoeff
import TauCeti.RingTheory.MvPowerSeries.Rescale

/-!
# Dominant terms in derivatives of a formal exponential

For an integral exponent `H` with zero constant coefficient and an integral prefactor `U` over
a nonarchimedean field, normalize each partial derivative of `U exp(cH)` by `c⁻¹`. After removing
the exponential, the normalized derivatives differ from `U` times the corresponding product of
first partials of `H` by coefficients of norm at most `‖c‖⁻¹`, provided `1 ≤ ‖c‖`. When setting
the differentiated variables to zero kills `H`, this gives a coefficient estimate for the original
exponential product. If `1 < ‖c‖`, the error vanishes modulo the maximal ideal, giving the exact
norm when the leading coefficient has norm one.

The dominant-term argument is used in `New.IsCouplingFamily.norm_coeff_pairExponent` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Sharpness/Couplings.lean).
-/

public section

namespace MvPowerSeries

open Finsupp

private theorem ne_zero_of_one_le_norm {A : Type*} [SeminormedAddGroup A] {c : A}
    (hc : 1 ≤ ‖c‖) : c ≠ 0 := fun h ↦ zero_lt_one.not_ge (by simpa [h] using hc)

variable {σ K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

omit [IsUltrametricDist K] in
private theorem smul_pderiv_mul_subst_exp {H : MvPowerSeries σ K} (hH : constantCoeff H = 0)
    {c : K} (hc : c ≠ 0) (V : MvPowerSeries σ K) (i : σ) :
    c⁻¹ • pderiv i (V * (PowerSeries.exp K).subst (c • H)) =
      (c⁻¹ • pderiv i V + V * pderiv i H) * (PowerSeries.exp K).subst (c • H) := by
  have hs : PowerSeries.HasSubst (c • H) := .of_constantCoeff_zero (by simp [hH])
  rw [Derivation.leibniz, PowerSeries.pderiv_subst hs, PowerSeries.derivative_exp]
  simp only [smul_eq_mul, smul_eq_C_mul, Derivation.leibniz, pderiv_C, mul_zero, add_zero]
  calc
    _ = (C c⁻¹ * pderiv i V + V * ((C c⁻¹ * C c) * pderiv i H)) *
        (PowerSeries.exp K).subst (C c * H) := by ring
    _ = _ := by rw [← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]

omit [CharZero K] in
private theorem norm_coeff_exp_step {H P V : MvPowerSeries σ K} {c : K} (hc : 1 ≤ ‖c‖)
    (hH : ∀ t, ‖coeff t H‖ ≤ 1) (hV : ∀ t, ‖coeff t V‖ ≤ 1)
    (hVP : ∀ t, ‖coeff t (V - P)‖ ≤ ‖c‖⁻¹) (i : σ) (t : σ →₀ ℕ) :
    ‖coeff t (c⁻¹ • pderiv i V + V * pderiv i H)‖ ≤ 1 ∧
      ‖coeff t (c⁻¹ • pderiv i V + V * pderiv i H - P * pderiv i H)‖ ≤ ‖c‖⁻¹ := by
  have hsmall : ‖coeff t (c⁻¹ • pderiv i V)‖ ≤ ‖c‖⁻¹ := by
    simpa [norm_mul, norm_inv, coeff_smul, mul_comm] using
      mul_le_mul_of_nonneg_left (norm_coeff_pderiv_le hV i t) (inv_nonneg.mpr (norm_nonneg c))
  have hdiff : c⁻¹ • pderiv i V + V * pderiv i H - P * pderiv i H =
      c⁻¹ • pderiv i V + (V - P) * pderiv i H := by ring
  refine ⟨?_, ?_⟩
  · rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (hsmall.trans (inv_le_one_of_one_le₀ hc))
      ((norm_coeff_mul_le_mul hV (norm_coeff_pderiv_le hH i) t).trans_eq (mul_one 1)))
  · rw [hdiff, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hsmall
      ((norm_coeff_mul_le_mul hVP (norm_coeff_pderiv_le hH i) t).trans_eq (mul_one _)))

private theorem exists_normalized_exp_factor [DecidableEq σ] {U H : MvPowerSeries σ K}
    (hH₀ : constantCoeff H = 0) (hU : ∀ t, ‖coeff t U‖ ≤ 1) (hH : ∀ t, ‖coeff t H‖ ≤ 1)
    {c : K} (hc : 1 ≤ ‖c‖) (b : Multiset σ) :
    let E := (PowerSeries.exp K).subst (c • H)
    ∃ V : MvPowerSeries σ K,
      (∀ α : σ →₀ ℕ,
        ((α + b.toFinsupp).prod fun _ n ↦ (n.factorial : K)) *
            coeff (α + b.toFinsupp) (U * E) =
          (α.prod fun _ n ↦ (n.factorial : K)) * c ^ b.card * coeff α (V * E)) ∧
      (∀ t, ‖coeff t V‖ ≤ 1) ∧
      (∀ t, ‖coeff t (V - U * (b.map fun i ↦ pderiv i H).prod)‖ ≤ ‖c‖⁻¹) := by
  have hc₀ := ne_zero_of_one_le_norm hc
  dsimp only
  induction b using Multiset.induction_on with
  | empty => exact ⟨U, by simp, hU, by simp⟩
  | cons i b ih =>
    obtain ⟨V, hV, hV₁, hVP⟩ := ih
    let W := c⁻¹ • pderiv i V + V * pderiv i H
    have hb (t : σ →₀ ℕ) := norm_coeff_exp_step hc hH hV₁ hVP i t
    refine ⟨W, ?_, fun t ↦ (hb t).1, fun t ↦ ?_⟩
    · intro α
      have hw : c • (W * (PowerSeries.exp K).subst (c • H)) =
          pderiv i (V * (PowerSeries.exp K).subst (c • H)) := by
        rw [← smul_pderiv_mul_subst_exp hH₀ hc₀ V i, smul_smul, mul_inv_cancel₀ hc₀, one_smul]
      have hw' := congrArg (coeff α) hw
      rw [coeff_smul, coeff_pderiv] at hw'
      simp only [← Multiset.singleton_add, Multiset.toFinsupp_add,
        Multiset.toFinsupp_singleton, Multiset.card_add, Multiset.card_singleton]
      rw [← add_assoc, hV, Finsupp.prod_factorial_add_single, pow_add, pow_one]
      calc
        _ = (α.prod fun _ n ↦ (n.factorial : K)) * c ^ b.card *
            (coeff (α + single i 1) (V * (PowerSeries.exp K).subst (c • H)) * (α i + 1)) := by ring
        _ = _ := by rw [← hw']; ring
    · simpa only [W, Multiset.map_cons, Multiset.prod_cons, mul_left_comm, mul_comm, mul_assoc]
        using (hb t).2

/-- Suppose the coefficients of `U` and `H` have norm at most one, and that setting the
variables in the support of `β` to zero makes `H` vanish. At a multidegree `α` disjoint from
those variables, if `1 ≤ ‖c‖`, the coefficient of `U exp(cH)` at `α + β`, multiplied by
`β! / c^β.degree`, differs from the coefficient of `U * ∏ᵢ (∂ᵢ H)^βᵢ` at `α` by at most `‖c‖⁻¹`.
Here `β!` is the product of the coordinate factorials. -/
theorem norm_normalized_coeff_mul_subst_exp_sub_le (U H : MvPowerSeries σ K)
    (hU : ∀ t, ‖coeff t U‖ ≤ 1) (hH : ∀ t, ‖coeff t H‖ ≤ 1)
    {c : K} (hc : 1 ≤ ‖c‖) (α β : σ →₀ ℕ)
    (hα : ∀ i ∈ β.support, α i = 0)
    (hzero : ∀ t : σ →₀ ℕ, (∀ i ∈ β.support, t i = 0) → coeff t H = 0) :
    ‖(β.prod fun _ n ↦ (n.factorial : K)) *
        coeff (α + β) (U * (PowerSeries.exp K).subst (c • H)) / c ^ β.degree -
          coeff α (U * β.prod fun i n ↦ pderiv i H ^ n)‖ ≤ ‖c‖⁻¹ := by
  classical
  let E := (PowerSeries.exp K).subst (c • H)
  let r : σ → K := (↑β.support : Set σ)ᶜ.indicator 1
  have h₀ : constantCoeff H = 0 := by simpa using hzero 0 (by simp)
  have hrH : rescale r H = 0 := by
    ext t
    rw [coeff_rescale_indicator_compl]
    split_ifs with h
    · simpa using hzero t h
    · simp
  have hrE : rescale r E = 1 := by
    have ha : PowerSeries.HasSubst (c • H) := .of_constantCoeff_zero (by simp [h₀])
    have he : rescale r (c • H) = 0 := by
      rw [smul_eq_C_mul, map_mul, hrH, mul_zero]
    dsimp only [E]
    rw [PowerSeries.rescale_subst _ r ha, he]
    simp [PowerSeries.subst_zero_eq_C_constantCoeff]
  obtain ⟨V, hV, -, hdiff⟩ := exists_normalized_exp_factor h₀ hU hH hc β.toMultiset
  have hd : Disjoint α.support β.support := Finset.disjoint_left.mpr fun i hi hi' ↦
    mem_support_iff.mp hi (hα i hi')
  have hcoeff : coeff α (V * E) = coeff α V := by
    have hc' (f : MvPowerSeries σ K) : coeff α (rescale r f) = coeff α f := by
      have hz : ∀ i ∈ (↑β.support : Set σ), α i = 0 := hα
      rw [coeff_rescale_indicator_compl, ite_eq_left hz]
    rw [← hc' (V * E), map_mul, hrE, mul_one, hc']
  have heq := hV α
  rw [toMultiset_toFinsupp, prod_add_index_of_disjoint hd, hcoeff,
    card_toMultiset_eq_degree] at heq
  have hnormalized : (β.prod fun _ n ↦ (n.factorial : K)) * coeff (α + β) (U * E) /
      c ^ β.degree = coeff α V := by
    apply (div_eq_iff (pow_ne_zero _ (ne_zero_of_one_le_norm hc))).2
    apply mul_left_cancel₀ (α.prod_factorial_ne_zero (R := K))
    linear_combination heq
  rw [hnormalized]
  simpa only [Finset.prod_multiset_map_count, toFinset_toMultiset, count_toMultiset,
    Finsupp.prod, map_sub]
    using hdiff α

/-- Under the hypotheses of `norm_normalized_coeff_mul_subst_exp_sub_le`, if `1 < ‖c‖` and
`U * ∏ᵢ (∂ᵢ H)^βᵢ` has a coefficient of norm one at `α`, the coefficient of `U exp(cH)` at
`α + β` has norm `‖c‖^β.degree / ‖β!‖`. -/
theorem norm_coeff_mul_subst_exp_of_norm_coeff_mul_prod_pderiv_eq_one (U H : MvPowerSeries σ K)
    (hU : ∀ t, ‖coeff t U‖ ≤ 1) (hH : ∀ t, ‖coeff t H‖ ≤ 1)
    {c : K} (hc : 1 < ‖c‖) (α β : σ →₀ ℕ)
    (hα : ∀ i ∈ β.support, α i = 0)
    (hzero : ∀ t : σ →₀ ℕ, (∀ i ∈ β.support, t i = 0) → coeff t H = 0)
    (hlead : ‖coeff α (U * β.prod fun i n ↦ pderiv i H ^ n)‖ = 1) :
    ‖coeff (α + β) (U * (PowerSeries.exp K).subst (c • H))‖ =
      ‖c‖ ^ β.degree / ‖β.prod fun _ n ↦ (n.factorial : K)‖ := by
  have h := norm_normalized_coeff_mul_subst_exp_sub_le U H hU hH hc.le α β hα hzero
  have he := (IsUltrametricDist.norm_eq_of_norm_sub_lt_left
      (x := coeff α (U * β.prod fun i n ↦ pderiv i H ^ n)) (by
    have hlt := h.trans_lt (inv_lt_one_of_one_lt₀ hc)
    simpa only [hlead, norm_sub_rev] using hlt)).symm
  rw [hlead, norm_div, norm_mul, norm_pow] at he
  have hf : ‖β.prod fun _ n ↦ (n.factorial : K)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (β.prod_factorial_ne_zero (R := K))
  have hc' : ‖c‖ ^ β.degree ≠ 0 := by positivity
  field_simp [hc', hf] at he ⊢
  linear_combination he

end MvPowerSeries
