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
import TauCeti.RingTheory.PowerSeries.Exp.Subst

/-!
# Dominant terms in derivatives of a formal exponential

For an integral exponent `H` with zero constant coefficient and an integral prefactor `U` over
a nonarchimedean field, scale each partial derivative of `U exp(cH)` by `c⁻¹`. After removing
the exponential, the scaled derivatives differ from `U` times the corresponding product of
first partials of `H` by coefficients of norm at most `‖c‖⁻¹`, provided `1 ≤ ‖c‖`. When setting
the differentiated variables to zero kills `H`, this gives a coefficient estimate for the original
exponential product. If `1 < ‖c‖`, the error vanishes modulo the maximal ideal, giving the exact
norm when the leading coefficient has norm one.

Adapted from Tau Ceti PR #50510 by sqrt-of-2.

The dominant-term argument is used in `New.IsCouplingFamily.norm_coeff_pairExponent` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Sharpness/Couplings.lean).
-/

public section

namespace MvPowerSeries

open Finsupp

variable {σ K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

omit [IsUltrametricDist K] in
private theorem smul_pderiv_mul_subst_exp {H : MvPowerSeries σ K} (hH : constantCoeff H = 0)
    {c : K} (hc : c ≠ 0) (V : MvPowerSeries σ K) (i : σ) :
    c⁻¹ • pderiv i (V * (PowerSeries.exp K).subst (c • H)) =
      (c⁻¹ • pderiv i V + V * pderiv i H) * (PowerSeries.exp K).subst (c • H) := by
  have hs : PowerSeries.HasSubst (c • H) := .of_constantCoeff_zero (by simp [hH])
  rw [Derivation.leibniz, pderiv_subst_exp hs]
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

private theorem exists_scaled_exp_factor [DecidableEq σ] {U H : MvPowerSeries σ K}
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
  have hc₀ := norm_pos_iff.mp (zero_lt_one.trans_le hc)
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
theorem norm_prod_factorial_mul_coeff_mul_subst_exp_div_pow_sub_coeff_le (U H : MvPowerSeries σ K)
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
    rw [rescale_powerSeriesSubst _ r ha, he]
    simp [PowerSeries.subst_zero_eq_C_constantCoeff]
  obtain ⟨V, hV, -, hdiff⟩ := exists_scaled_exp_factor h₀ hU hH hc β.toMultiset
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
    apply (div_eq_iff (pow_ne_zero _ (norm_pos_iff.mp (zero_lt_one.trans_le hc)))).2
    apply mul_left_cancel₀ (α.prod_factorial_ne_zero (R := K))
    linear_combination heq
  rw [hnormalized]
  simpa only [Finset.prod_multiset_map_count, toFinset_toMultiset, count_toMultiset,
    Finsupp.prod, map_sub]
    using hdiff α

/-- Under the hypotheses of `norm_prod_factorial_mul_coeff_mul_subst_exp_div_pow_sub_coeff_le`, if
`1 < ‖c‖` and `U * ∏ᵢ (∂ᵢ H)^βᵢ` has a coefficient of norm one at `α`, the coefficient of
`U exp(cH)` at `α + β` has norm `‖c‖^β.degree / ‖β!‖`. -/
theorem norm_coeff_mul_subst_exp_of_norm_coeff_mul_prod_pderiv_eq_one (U H : MvPowerSeries σ K)
    (hU : ∀ t, ‖coeff t U‖ ≤ 1) (hH : ∀ t, ‖coeff t H‖ ≤ 1)
    {c : K} (hc : 1 < ‖c‖) (α β : σ →₀ ℕ)
    (hα : ∀ i ∈ β.support, α i = 0)
    (hzero : ∀ t : σ →₀ ℕ, (∀ i ∈ β.support, t i = 0) → coeff t H = 0)
    (hlead : ‖coeff α (U * β.prod fun i n ↦ pderiv i H ^ n)‖ = 1) :
    ‖coeff (α + β) (U * (PowerSeries.exp K).subst (c • H))‖ =
      ‖c‖ ^ β.degree / ‖β.prod fun _ n ↦ (n.factorial : K)‖ := by
  have h :=
    norm_prod_factorial_mul_coeff_mul_subst_exp_div_pow_sub_coeff_le U H hU hH hc.le α β hα hzero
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

private theorem smul_rescale_pderiv {A : Type*} [CommSemiring A] (r : σ → A) (i : σ)
    (H : MvPowerSeries σ A) : r i • rescale r (pderiv i H) = pderiv i (rescale r H) := by
  ext t
  simp only [coeff_smul, coeff_rescale, coeff_pderiv, Finsupp.prod_add_index'
    (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    Finsupp.prod_single_index (h := fun j n ↦ r j ^ n) (pow_zero _), pow_one]
  ac_rfl

private theorem zero_on_support_of_rescale_eq_zero {K : Type*} [CommSemiring K] [IsDomain K]
    (U H : MvPowerSeries σ K) (α β : σ →₀ ℕ) (r : σ → K)
    (hr : ∀ i ∈ α.support, r i ≠ 0) (hrH : rescale r H = 0)
    (h : coeff α (U * β.prod fun i n ↦ pderiv i H ^ n) ≠ 0) :
    ∀ i ∈ β.support, α i = 0 := by
  classical
  intro i hi
  by_contra ha
  have hri := hr i (Finsupp.mem_support_iff.mpr ha)
  have hd : rescale r (pderiv i H) = 0 := by
    have h' := smul_rescale_pderiv r i H
    rw [hrH, map_zero] at h'
    ext t
    have hc := congrArg (coeff t) h'
    rw [coeff_smul, map_zero, mul_eq_zero] at hc
    simpa using hc.resolve_left hri
  have hp : rescale r (β.prod fun k n ↦ pderiv k H ^ n) = 0 := by
    rw [map_finsuppProd]
    apply Finset.prod_eq_zero hi
    -- The factor at this support index is the positive power of the vanishing derivative.
    change rescale r (pderiv i H ^ β i) = 0
    rw [map_pow, hd, zero_pow (Finsupp.mem_support_iff.mp hi)]
  have hz := congrArg (coeff α) (show rescale r (U * β.prod fun k n ↦ pderiv k H ^ n) = 0 by
    rw [map_mul, hp, mul_zero])
  rw [coeff_rescale, map_zero] at hz
  exact (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun k hk ↦ pow_ne_zero _ (hr k hk))) h) hz

/-- It suffices that the exponent vanishes under a rescaling that is nonzero on every variable of
the residual multidegree. Variables outside the coefficient being read may be discarded. -/
theorem norm_coeff_mul_subst_exp_of_norm_coeff_mul_prod_pderiv_eq_one_of_rescale_eq_zero
    (U H : MvPowerSeries σ K)
    (hU : ∀ t, ‖coeff t U‖ ≤ 1) (hH : ∀ t, ‖coeff t H‖ ≤ 1)
    {c : K} (hc : 1 < ‖c‖) (α β : σ →₀ ℕ)
    (r : σ → K) (hr : ∀ i ∈ α.support, r i ≠ 0) (hrH : rescale r H = 0)
    (hlead : ‖coeff α (U * β.prod fun i n ↦ pderiv i H ^ n)‖ = 1) :
    ‖coeff (α + β) (U * (PowerSeries.exp K).subst (c • H))‖ =
      ‖c‖ ^ β.degree / ‖β.prod fun _ n ↦ (n.factorial : K)‖ := by
  classical
  have hα := zero_on_support_of_rescale_eq_zero U H α β r hr hrH
    (norm_pos_iff.mp (by rw [hlead]; exact zero_lt_one))
  let s : Set σ := ((↑α.support : Set σ) ∪ ↑β.support)ᶜ
  let q : σ → K := sᶜ.indicator 1
  have hp (f : MvPowerSeries σ K) (t : σ →₀ ℕ) :
      coeff t (rescale q f) = if ∀ j ∈ s, t j = 0 then coeff t f else 0 :=
    coeff_rescale_indicator_compl s f t
  have hnorm (f : MvPowerSeries σ K) (hf : ∀ t, ‖coeff t f‖ ≤ 1) (t) :
      ‖coeff t (rescale q f)‖ ≤ 1 := by
    rw [hp]
    split_ifs <;> simp_all
  have hz (t : σ →₀ ℕ) (ht : ∀ i ∈ β.support, t i = 0) : coeff t (rescale q H) = 0 := by
    rw [hp]
    split_ifs with h
    · have hprod : (t.prod fun j n ↦ r j ^ n) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro i hi
        have hti := Finsupp.mem_support_iff.mp hi
        have hβ : i ∉ β.support := fun hβ ↦ hti (ht i hβ)
        have hαi : i ∈ α.support := by
          by_contra hαi
          exact hti (h i (show i ∈ s from fun h' ↦ h'.elim hαi hβ))
        exact pow_ne_zero _ (hr i hαi)
      have hvan := congrArg (coeff t) hrH
      rw [coeff_rescale, map_zero, mul_eq_zero] at hvan
      exact hvan.resolve_left hprod
    · rfl
  have hαs (i) (hi : i ∈ s) : α i = 0 :=
    Finsupp.notMem_support_iff.mp fun h ↦ hi (Or.inl h)
  have hβs (i) (hi : i ∈ s) : β i = 0 :=
    Finsupp.notMem_support_iff.mp fun h ↦ hi (Or.inr h)
  have hd : rescale q (β.prod fun i n ↦ pderiv i H ^ n) =
      β.prod fun i n ↦ pderiv i (rescale q H) ^ n := by
    rw [map_finsuppProd]
    apply Finset.prod_congr rfl
    intro i hi
    have hqi : q i = 1 := Set.indicator_of_mem (fun h ↦ h (Or.inr hi)) _
    simpa only [map_pow, hqi, one_smul] using congrArg (· ^ β i) (smul_rescale_pderiv q i H)
  have hl : ‖coeff α (rescale q U * β.prod fun i n ↦ pderiv i (rescale q H) ^ n)‖ = 1 := by
    rw [← hd, ← map_mul, hp, ite_eq_left hαs, hlead]
  have h₀ : constantCoeff H = 0 := by
    simpa using congrArg (coeff (0 : σ →₀ ℕ)) hrH
  have hs : PowerSeries.HasSubst (c • H) := .of_constantCoeff_zero (by simp [h₀])
  have he : rescale q (c • H) = c • rescale q H := by simp [smul_eq_C_mul, rescale_C]
  have h := norm_coeff_mul_subst_exp_of_norm_coeff_mul_prod_pderiv_eq_one (rescale q U)
    (rescale q H) (hnorm U hU) (hnorm H hH) hc α β hα hz hl
  rwa [← he, ← rescale_powerSeriesSubst _ q hs, ← map_mul, hp,
    ite_eq_left (show ∀ i ∈ s, (α + β) i = 0 from fun i hi ↦ by simp [hαs i hi, hβs i hi])] at h

end MvPowerSeries
