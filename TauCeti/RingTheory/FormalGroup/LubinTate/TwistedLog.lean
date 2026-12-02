/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.MvPowerSeries.GaussNorm
import TauCeti.RingTheory.MvPowerSeries.ImplicitFunction
import TauCeti.RingTheory.MvPowerSeries.NormCoeff
import TauCeti.RingTheory.MvPowerSeries.Order

/-!
# Inverse of a twisted system of Lubin–Tate logarithms

For `q ≥ 2` and a self-map `ς` of the variables, the twisted logarithm at `x` has terms
`p⁻ᵉ X_(ς^[e] x)^(q^e)`. The inverse theorem assumes finitely many variables, `q ≥ 2`,
`p ≥ 1`, and an ultrametric normed field `K` with `‖(p : K)‖ = p⁻¹`. It gives a unique
zero-constant substitution inverse, which is two-sided and whose degree-`d` coefficients
for `d > 0` have norm at most `p ^ ((d - 1) / (q - 1))`.
As an informal consequence, on a polydisc of radius `s < ρ = p ^ (-1 / (q - 1))`, each
degree-`d` term has norm at most `ρ * (s / ρ) ^ d`, so the inverse series converges over a
complete field.

## References

Levent Alpöge's [Riemann-hypothesis formalization](https://github.com/leanprover-community/riemann-hypothesis)
defines the `q = p²` system as `Formalism.DworkPowerSeriesWeights.genLog` in
[`src/Formalism/GaussJetBounds/GenLogInverse.lean`](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/GaussJetBounds/GenLogInverse.lean),
alongside the statements `GenLogInverse` and `GenLogWeight`.
The proofs `generalized_log_inverse` and `generalized_log_weight` are in
[`LogarithmWeightComparison.lean`](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/GaussJetBounds/GaussJetProofs/LogarithmWeightComparison.lean#L227-L252).
-/

public section

namespace TauCeti

open Finset MvPowerSeries

open scoped Classical in
/-- For `q ≥ 2`, the twisted logarithm at `x` is the series with summands
`p⁻ᵉ X_(ς^[e] x)^(q^e)`. The coefficient of `n` is defined using the cutoff `e ≤ n.degree`. -/
noncomputable def twistedLog (K : Type*) [Field K] (p : ℕ) {S : Type*} (ς : S → S) (q : ℕ)
    (x : S) : MvPowerSeries S K :=
  fun n => ∑ e ∈ range (Finsupp.degree n + 1),
    if n = Finsupp.single (ς^[e] x) (q ^ e) then ((p : K) ^ e)⁻¹ else 0

section Formal

variable {K S : Type*} [Field K] {p q : ℕ} {ς : S → S}

open scoped Classical in
/-- A twisted logarithm coefficient sums the weights of the matching iterates with
`e ≤ n.degree`. -/
theorem coeff_twistedLog (x : S) (n : S →₀ ℕ) :
    coeff n (twistedLog K p ς q x) = ∑ e ∈ range (n.degree + 1),
      if n = Finsupp.single (ς^[e] x) (q ^ e) then ((p : K) ^ e)⁻¹ else 0 := by
  rw [coeff_apply, twistedLog]

/-- The twisted logarithm commutes with a homomorphism of its coefficient fields. -/
@[simp] theorem map_twistedLog {L : Type*} [Field L] (f : K →+* L) (x : S) :
    map f (twistedLog K p ς q x) = twistedLog L p ς q x := by
  classical
  ext n
  rw [coeff_map, coeff_twistedLog, coeff_twistedLog, map_sum]
  exact sum_congr rfl fun e _ ↦ by split_ifs <;> simp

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

/-- The coefficient at the first nonlinear iterate is `p⁻¹`. -/
@[simp] theorem coeff_single_twistedLog (hq : 2 ≤ q) (x : S) :
    coeff (Finsupp.single (ς x) q) (twistedLog K p ς q x) = (p : K)⁻¹ := by
  simpa only [Function.iterate_one, pow_one] using
    coeff_single_iterate_twistedLog (K := K) (p := p) (ς := ς) hq x 1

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
theorem le_order_twistedLog_sub_sum (hq : 2 ≤ q) (x : S) (m : ℕ) :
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
    have hne : n.degree < e := by simpa only [mem_range, not_lt, Nat.succ_le_iff] using he
    exact hne.trans (Nat.lt_pow_self (by omega : 1 < q))
  · symm
    refine sum_subset (range_mono hm) fun e _ he ↦ hzero e ?_
    exact hn.trans_le (Nat.pow_le_pow_right (by omega) (by simpa only [mem_range, not_lt] using he))

/-- For `q ≥ 2`, the twisted logarithm agrees with `X x` through degree one. -/
theorem two_le_order_twistedLog_sub_X (hq : 2 ≤ q) (x : S) :
    (2 : ℕ∞) ≤ (twistedLog K p ς q x - X x).order := by
  have h := le_order_twistedLog_sub_sum (K := K) (p := p) (ς := ς) hq x 1
  have hq' : (2 : ℕ∞) ≤ (q : ℕ∞) := by exact_mod_cast hq
  exact hq'.trans (by simpa using h)

/-- The degree-one coefficients of the twisted logarithm are those of `X x`. -/
@[simp] theorem coeff_single_one_twistedLog (hq : 2 ≤ q) (x y : S) :
    coeff (Finsupp.single y 1) (twistedLog K p ς q x) =
      coeff (Finsupp.single y 1) (X x : MvPowerSeries S K) := by
  apply coeff_eq_of_lt_order_sub
  rw [Finsupp.degree_single]
  exact (by decide : (1 : ℕ∞) < 2).trans_le (two_le_order_twistedLog_sub_X hq x)

/-- For substitution by an admissible family with zero constant coefficients, the first `m`
iterates of the logarithm suffice to compute a coefficient of degree below `q^m`. -/
theorem coeff_subst_twistedLog_of_lt {T : Type*} {g : S → MvPowerSeries T K}
    (hg : HasSubst g) (hg₀ : ∀ x, constantCoeff (g x) = 0) (hq : 2 ≤ q)
    (x : S) (n : T →₀ ℕ) {m : ℕ} (hm : n.degree < q ^ m) :
    coeff n (subst g (twistedLog K p ς q x)) =
      ∑ e ∈ range m, ((p : K) ^ e)⁻¹ * coeff n (g (ς^[e] x) ^ q ^ e) := by
  let F : MvPowerSeries S K :=
    ∑ e ∈ range m, ((p : K) ^ e)⁻¹ • (X (ς^[e] x) : MvPowerSeries S K) ^ q ^ e
  have horder := (le_order_twistedLog_sub_sum (K := K) (p := p) (ς := ς) hq x m).trans
    (order_le_order_subst hg hg₀ (twistedLog K p ς q x - F))
  rw [subst_sub hg] at horder
  rw [coeff_eq_of_lt_order_sub (d := n) ((Nat.cast_lt.mpr hm).trans_le horder),
    ← coe_substAlgHom hg]
  simp only [F, map_sum, map_smul, map_pow, substAlgHom_X, smul_eq_mul]

/-- Substituting a zero-constant family into a twisted logarithm gives a finite sum at each
coefficient, with the linear term separated. -/
theorem coeff_subst_twistedLog {T : Type*} {g : S → MvPowerSeries T K} (hg : HasSubst g)
    (hg₀ : ∀ x, constantCoeff (g x) = 0) (hq : 2 ≤ q) (x : S) (n : T →₀ ℕ) :
    coeff n (subst g (twistedLog K p ς q x)) =
      coeff n (g x) +
        ∑ e ∈ range n.degree, ((p : K) ^ (e + 1))⁻¹ *
          coeff n (g (ς^[e + 1] x) ^ q ^ (e + 1)) := by
  have hlt : n.degree < q ^ (n.degree + 1) :=
    n.degree.lt_succ_self.trans (Nat.lt_pow_self (by omega : 1 < q))
  rw [coeff_subst_twistedLog_of_lt hg hg₀ hq x n hlt, Finset.sum_range_succ']
  simp [add_comm]

/-- The nonlinear tail of the twisted logarithm is the next logarithm with each variable
raised to `q`, scaled by `p⁻¹`. -/
theorem twistedLog_sub_smul_subst (hq : 2 ≤ q) (x : S) :
    twistedLog K p ς q x -
      (p : K)⁻¹ • subst (fun y ↦ (X y : MvPowerSeries S K) ^ q) (twistedLog K p ς q (ς x)) =
      X x := by
  have hq₀ : q ≠ 0 := by omega
  rw [sub_eq_iff_eq_add]
  ext n
  let m := n.degree + 1
  have hm : n.degree < q ^ m :=
    n.degree.lt_succ_self.trans (Nat.lt_pow_self (by omega : 1 < q))
  have hm' : n.degree < q ^ (m + 1) :=
    hm.trans_le (Nat.pow_le_pow_right (by omega) m.le_succ)
  have hpow₀ (y : S) : constantCoeff ((X y : MvPowerSeries S K) ^ q) = 0 := by
    simp [hq₀]
  have hL := coeff_eq_of_lt_order_sub (d := n)
    ((Nat.cast_lt.mpr hm').trans_le
      (le_order_twistedLog_sub_sum (K := K) (p := p) (ς := ς) hq x (m + 1)))
  rw [hL, map_add, coeff_smul, coeff_subst_twistedLog_of_lt (HasSubst.X_pow hq₀) hpow₀ hq _ _ hm,
    map_sum, Finset.sum_range_succ', mul_sum]
  simp only [Function.iterate_zero_apply, pow_zero, inv_one, pow_one, one_smul]
  rw [add_comm (coeff n (X x))]
  congr 1
  exact sum_congr rfl fun e _ ↦ by
    simp only [Function.iterate_succ_apply, pow_succ' q, pow_mul, pow_succ' (p : K), mul_inv_rev,
      map_smul, smul_eq_mul]
    ac_rfl

end Formal

section Norm

variable {K S : Type*} [NormedField K] [IsUltrametricDist K] [Finite S]

/-- A zero-constant family whose substitution into the twisted logarithm recovers the variables
satisfies the inverse coefficient bound. -/
theorem norm_coeff_le_of_subst_twistedLog {p : ℕ} (hp : 1 ≤ p)
    (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) {ς : S → S} {q : ℕ} (hq : 2 ≤ q)
    {g : S → MvPowerSeries S K} (hg₀ : ∀ x, constantCoeff (g x) = 0)
    (hg : ∀ x, subst g (twistedLog K p ς q x) = X x) (x : S) (n : S →₀ ℕ) (hn : n ≠ 0) :
    ‖coeff n (g x)‖ ≤ (p : ℝ) ^ (((n.degree : ℝ) - 1) / ((q : ℝ) - 1)) := by
  have hp₁ : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hpR : 0 < (p : ℝ) := zero_lt_one.trans_le hp₁
  have hq₁ : 1 < q := by omega
  have hqR : 0 < (q : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hq₁)
  let r : ℝ := (p : ℝ) ^ ((q : ℝ) - 1)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos hpR _
  have hrpow (d : ℕ) (k : ℝ) : r ^ ((d : ℝ) - k) =
      (p : ℝ) ^ (((d : ℝ) - k) / ((q : ℝ) - 1)) := by
    dsimp only [r]
    rw [← Real.rpow_mul hpR.le, div_eq_inv_mul]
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
    calc
      _ = (p : ℝ) ^ (e + 1) * ‖coeff n (g (ς^[e + 1] x) ^ q ^ (e + 1))‖ := by
        simp [hpK, inv_pow]
      _ ≤ (p : ℝ) ^ (e + 1) * (p : ℝ) ^ (((n.degree : ℝ) - k) / ((q : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (by simpa only [k, hrpow] using hpow) (pow_nonneg hpR.le _)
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

/-- Over an ultrametric normed field `K` with `p ≥ 1` and `‖(p : K)‖ = p⁻¹`, for finitely
many variables and `q ≥ 2`, the twisted logarithm system has a unique zero-constant substitution
inverse. The inverse is two-sided and its degree-`d` coefficients for `d > 0` have norm at most
`p ^ ((d - 1) / (q - 1))`. -/
theorem exists_twistedLog_inverse_norm_coeff_le (K : Type*) [NormedField K] [IsUltrametricDist K]
    (p : ℕ) (hp : 1 ≤ p) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹)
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
