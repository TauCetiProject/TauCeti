/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.MvPowerSeries.ImplicitFunction
import TauCeti.RingTheory.MvPowerSeries.NormCoeff
import TauCeti.RingTheory.MvPowerSeries.Order

/-!
# Inverse of a twisted system of Lubin–Tate logarithms

For a self-map `ς` of the variables, the twisted logarithm at `x` has terms
`p⁻ᵉ X_(ς^[e] x)^(q^e)`. For a finite set of variables and `q ≥ 2` the system has a unique
zero-constant substitution inverse, which is two-sided. For a prime `p` and an ultrametric
normed field with `‖(p : K)‖ = p⁻¹`, its degree-`d` coefficients for `d > 0` have norm at most
`p ^ ((d - 1) / (q - 1))`. This bounds the coefficients of the rescaled inverse on the
polydisc of radius `p ^ (-1 / (q - 1))` and gives convergence at strictly smaller radii
over complete fields.

## References

Levent Alpöge's [Riemann-hypothesis formalization](https://github.com/leanprover-community/riemann-hypothesis)
proves the case `q = p²` in
[`src/Formalism/GaussJetBounds/GenLogInverse.lean`](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/GaussJetBounds/GenLogInverse.lean),
where the twisted system is `Formalism.DworkPowerSeriesWeights.genLog`.
-/

public section

namespace TauCeti

open Finset MvPowerSeries

open scoped Classical in
/-- The twisted logarithm at `x`, with summands `p⁻ᵉ X_(ς^[e] x)^(q^e)`.
For `q ≥ 2`, only indices `e` smaller than the total degree can contribute. -/
noncomputable def twistedLog (K : Type*) [Field K] (p : ℕ) {S : Type*} (ς : S → S) (q : ℕ)
    (x : S) : MvPowerSeries S K :=
  fun n => ∑ e ∈ range (Finsupp.degree n + 1),
    if n = Finsupp.single (ς^[e] x) (q ^ e) then ((p : K) ^ e)⁻¹ else 0

section Formal

variable {K S : Type*} [Field K] {p q : ℕ} {ς : S → S}

open scoped Classical in
/-- A twisted logarithm coefficient is the sum of the weights of the matching iterates. -/
theorem coeff_twistedLog (x : S) (n : S →₀ ℕ) :
    coeff n (twistedLog K p ς q x) = ∑ e ∈ range (n.degree + 1),
      if n = Finsupp.single (ς^[e] x) (q ^ e) then ((p : K) ^ e)⁻¹ else 0 :=
  (rfl)

/-- When `q ≥ 2`, each iterate gives the only contribution at its monomial. -/
@[simp] theorem coeff_single_iterate_twistedLog (hq : 2 ≤ q) (x : S) (e : ℕ) :
    coeff (Finsupp.single (ς^[e] x) (q ^ e)) (twistedLog K p ς q x) = ((p : K) ^ e)⁻¹ := by
  classical
  have he : e ∈ range ((Finsupp.single (ς^[e] x) (q ^ e)).degree + 1) := by
    simpa only [mem_range, Finsupp.degree_single] using
      Nat.lt_succ_of_lt (Nat.lt_pow_self (by omega : 1 < q) (n := e))
  rw [coeff_twistedLog, sum_eq_single_of_mem e he]
  · simp
  · intro j _ hj
    exact ite_eq_right fun h ↦ hj (Nat.pow_right_injective hq (by
      simpa only [Finsupp.degree_single] using congrArg Finsupp.degree h.symm))

/-- Monomials outside the iterates of the twisted logarithm have zero coefficient. -/
@[simp] theorem coeff_twistedLog_of_ne (x : S) (n : S →₀ ℕ)
    (hn : ∀ e : ℕ, n ≠ Finsupp.single (ς^[e] x) (q ^ e)) :
    coeff n (twistedLog K p ς q x) = 0 := by
  simp [coeff_twistedLog, hn]

/-- The twisted logarithm has no constant term. -/
@[simp] theorem constantCoeff_twistedLog (x : S) :
    constantCoeff (twistedLog K p ς q x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_twistedLog]
  simp [eq_comm (a := (0 : S →₀ ℕ)), Finsupp.single_eq_zero]

/-- The first `m` terms determine the logarithm below degree `q^m`. -/
private theorem le_order_twistedLog_sub_sum (hq : 2 ≤ q) (x : S) (m : ℕ) :
    ((q ^ m : ℕ) : ℕ∞) ≤
      (twistedLog K p ς q x -
        ∑ e ∈ range m, ((p : K) ^ e)⁻¹ • (X (ς^[e] x) : MvPowerSeries S K) ^ q ^ e).order := by
  classical
  refine nat_le_order fun n hn ↦ ?_
  rw [map_sub, sub_eq_zero, coeff_twistedLog, map_sum]
  simp only [coeff_smul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  have hzero (e : ℕ) (he : n.degree < q ^ e) :
      (if n = Finsupp.single (ς^[e] x) (q ^ e) then ((p : K) ^ e)⁻¹ else 0) = 0 :=
    ite_eq_right fun h ↦ he.ne (by
      simpa only [Finsupp.degree_single] using congrArg Finsupp.degree h)
  rcases le_total (n.degree + 1) m with hm | hm
  · refine sum_subset (range_mono hm) fun e _ he ↦ hzero e ?_
    exact (show n.degree < e by simpa only [mem_range, not_lt, Nat.succ_le_iff] using he).trans
      (Nat.lt_pow_self (by omega : 1 < q))
  · symm
    refine sum_subset (range_mono hm) fun e _ he ↦ hzero e ?_
    exact hn.trans_le (Nat.pow_le_pow_right (by omega) (by simpa only [mem_range, not_lt] using he))

/-- For `q ≥ 2`, the twisted logarithm agrees with `X x` through degree one. -/
theorem two_le_order_twistedLog_sub_X (hq : 2 ≤ q) (x : S) :
    (2 : ℕ∞) ≤ (twistedLog K p ς q x - X x).order := by
  have h := le_order_twistedLog_sub_sum (K := K) (p := p) (ς := ς) hq x 1
  exact (show (2 : ℕ∞) ≤ (q : ℕ∞) by exact_mod_cast hq).trans (by simpa using h)

private theorem coeff_subst_twistedLog {g : S → MvPowerSeries S K} (hg : HasSubst g)
    (hg₀ : ∀ x, constantCoeff (g x) = 0) (hq : 2 ≤ q) (x : S) (n : S →₀ ℕ) :
    coeff n (subst g (twistedLog K p ς q x)) =
      coeff n (g x) +
        ∑ e ∈ range n.degree, ((p : K) ^ (e + 1))⁻¹ *
          coeff n (g (ς^[e + 1] x) ^ q ^ (e + 1)) := by
  let m := n.degree + 1
  let F : MvPowerSeries S K :=
    ∑ e ∈ range m, ((p : K) ^ e)⁻¹ • (X (ς^[e] x) : MvPowerSeries S K) ^ q ^ e
  have horder := (le_order_twistedLog_sub_sum (K := K) (p := p) (ς := ς) hq x m).trans
    (order_le_order_subst hg hg₀ (twistedLog K p ς q x - F))
  have hlt : n.degree < q ^ m :=
    n.degree.lt_succ_self.trans (Nat.lt_pow_self (by omega : 1 < q))
  have h := coeff_of_lt_order (d := n) ((Nat.cast_lt.mpr hlt).trans_le horder)
  rw [subst_sub hg, map_sub, sub_eq_zero] at h
  rw [h, ← coe_substAlgHom hg]
  simp only [F, map_sum, map_smul, map_pow, substAlgHom_X, m]
  rw [Finset.sum_range_succ']
  simp [add_comm]

end Formal

section Norm

variable {K S : Type*} [NormedField K] [IsUltrametricDist K] [Finite S]

private theorem norm_coeff_le_of_subst_twistedLog {p : ℕ} (hp : p.Prime)
    (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) {ς : S → S} {q : ℕ} (hq : 2 ≤ q)
    {g : S → MvPowerSeries S K} (hg₀ : ∀ x, constantCoeff (g x) = 0)
    (hg : ∀ x, subst g (twistedLog K p ς q x) = X x) (x : S) (n : S →₀ ℕ) (hn : n ≠ 0) :
    ‖coeff n (g x)‖ ≤ (p : ℝ) ^ (((n.degree : ℝ) - 1) / ((q : ℝ) - 1)) := by
  have hp₁ : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hpR : 0 < (p : ℝ) := zero_lt_one.trans_le hp₁
  have hqR : 0 < (q : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < q by omega))
  let r : ℝ := (p : ℝ) ^ ((q : ℝ) - 1)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos hpR _
  have hrpow (d : ℕ) (k : ℝ) : r ^ ((d : ℝ) - k) =
      (p : ℝ) ^ (((d : ℝ) - k) / ((q : ℝ) - 1)) := by
    dsimp only [r]
    rw [← Real.rpow_mul hpR.le, div_eq_mul_inv, mul_comm]
  induction hN : n.degree using Nat.strong_induction_on generalizing x n with
  | ind N ih =>
    rw [← hN]
    have hnR : 1 ≤ (n.degree : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h ↦ hn ((Finsupp.degree_eq_zero_iff n).mp h))
    have heq := congrArg (coeff n) (hg x)
    rw [coeff_subst_twistedLog (hasSubst_of_constantCoeff_zero hg₀) hg₀ hq] at heq
    rw [eq_sub_of_add_eq heq, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (norm_coeff_X_le_one x n).trans ?_
      calc
        1 = (p : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hp₁ (div_nonneg (sub_nonneg.mpr hnR) hqR.le)
    rw [norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.rpow_nonneg hpR.le _) ?_
    intro e _
    let k := q ^ (e + 1)
    have hk : 2 ≤ k := hq.trans (le_self_pow (by omega) (Nat.succ_ne_zero e))
    have hpow := norm_coeff_pow_le_rpow_sub (hg₀ (ς^[e + 1] x)) hr n hk fun t ht ht₀ ↦ by
      rw [hrpow]
      simpa using ih t.degree (ht.trans_le hN.le) (ς^[e + 1] x) t ht₀ rfl
    -- Write the power using `k` to match the bound in `hpow`.
    change ‖((p : K) ^ (e + 1))⁻¹ * coeff n (g (ς^[e + 1] x) ^ k)‖ ≤ _
    calc
      _ = (p : ℝ) ^ (e + 1) * ‖coeff n (g (ς^[e + 1] x) ^ k)‖ := by
        simp [hpK, inv_pow]
      _ ≤ (p : ℝ) ^ (e + 1) * (p : ℝ) ^ (((n.degree : ℝ) - k) / ((q : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (by simpa only [hrpow] using hpow) (pow_nonneg hpR.le _)
      _ = (p : ℝ) ^ (((e + 1 : ℕ) : ℝ) + ((n.degree : ℝ) - k) / ((q : ℝ) - 1)) := by
        rw [Real.rpow_add hpR, Real.rpow_natCast]
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le hp₁
        have hgeom : 1 + ((e + 1 : ℕ) : ℝ) * ((q : ℝ) - 1) ≤ (k : ℝ) := by
          simpa only [k, Nat.cast_pow] using
            one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ q) (e + 1)
        apply (le_div_iff₀ hqR).mpr
        rw [add_mul, div_mul_cancel₀ _ hqR.ne']
        linarith

end Norm

/-- A twisted logarithm system has a unique zero-constant inverse for substitution. It is
two-sided, and the coefficient of degree `d > 0` has norm at most `p ^ ((d - 1) / (q - 1))`
when `‖(p : K)‖ = p⁻¹`. -/
theorem exists_twistedLog_inverse_norm_coeff_le (K : Type*) [NormedField K] [IsUltrametricDist K]
    (p : ℕ) (hp : p.Prime) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {S : Type*} [Finite S] (ς : S → S) (q : ℕ) (hq : 2 ≤ q) :
    ∃ g : S → MvPowerSeries S K,
      (∀ x, constantCoeff (g x) = 0) ∧
      (∀ x, subst g (twistedLog K p ς q x) = X x) ∧
      (∀ g' : S → MvPowerSeries S K, (∀ x, constantCoeff (g' x) = 0) →
        (∀ x, subst g' (twistedLog K p ς q x) = X x) → g' = g) ∧
      (∀ x, subst (twistedLog K p ς q) (g x) = X x) ∧
      ∀ x (n : S →₀ ℕ), n ≠ 0 →
        ‖coeff n (g x)‖ ≤ (p : ℝ) ^ (((n.degree : ℝ) - 1) / ((q : ℝ) - 1)) := by
  let L := twistedLog K p ς q
  have hL₂ : ∀ x, (2 : ℕ∞) ≤ (L x - X x).order := two_le_order_twistedLog_sub_X hq
  obtain ⟨⟨g, hg₀⟩, hg, huniq⟩ :=
    existsUnique_subst_eq_of_two_le_order_sub_X L hL₂ X constantCoeff_X
  have hright (x : S) : subst g (L x) = X x := by
    simpa only [substAlgHom_apply] using hg x
  have hleft := subst_eq_X_of_subst_eq_X L hL₂ hg₀ hright
  refine ⟨g, hg₀, hright, ?_, hleft, norm_coeff_le_of_subst_twistedLog hp hpK hq hg₀ hright⟩
  intro g' hg'₀ hg'
  exact congrArg Subtype.val (huniq ⟨g', hg'₀⟩ fun x ↦ by
    simpa only [substAlgHom_apply] using hg' x)

end TauCeti
