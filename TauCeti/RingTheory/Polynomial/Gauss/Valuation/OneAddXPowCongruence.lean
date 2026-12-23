/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Gauss.Valuation.ResidueField
import TauCeti.Algebra.Polynomial.Lifts
import TauCeti.RingTheory.Polynomial.Distinguished
import TauCeti.RingTheory.Valuation.AddValuation
import TauCeti.RingTheory.Valuation.GeomSum

/-!
# Gauss valuations under congruences modulo powers of `1 + X` minus one

At radius `v p ≤ r ≤ 1`, a congruence modulo `(1 + X) ^ (p ^ n) - 1`, up to multiplication
by a power of `1 + X`, preserves Gauss valuations if the quotient has Gauss value at most `1`
and the reference polynomial has Gauss value greater than `r ^ (n + 1)`.
For a reference product of an initial polynomial and cleared Euler factors, the constant term of
the initial polynomial and the weighted leading coefficient of the Euler product give a lower
bound. If this bound exceeds `(v c) ^ (n + 1)` and the residue field has more than `1 + P.natDegree`
elements, the bound is achieved or exceeded by `P` at some point on the circle `v x = v c`.

`AddValuation.exists_eval_le_of_one_add_X_pow_congruence` is the additive form for polynomials
with integral coefficients and a reference factor `B` of unit leading coefficient: the
integrality of the quotient comes from the monic modulus.

This is the polynomial estimate used in
`New.Selmer.StickelbergerSystem.exists_point_ellVal_universalChar_le` in
`grh/src/New/Congruences/Selmer/StickelbergerLine.lean` of [lsernau/grh-lean][short-proof].
The estimates in `Valuation` are multiplicative, so small errors have small values; the
`AddValuation` form uses the opposite order.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Congruences/Selmer/StickelbergerLine.lean
-/

public section

namespace Valuation

open Polynomial

/-- A congruence modulo `(1 + X)^(p^n) - 1` preserves the Gauss valuation of `Q` if the
quotient has Gauss valuation at most one and `r^(n+1)`, an upper bound for the value of the
modulus at radius `v p ≤ r ≤ 1`, is strictly smaller than the value of `Q`. The factor
`(1 + X)^k` does not affect the value on the unit disc. -/
theorem gaussValuation_eq_of_one_add_X_pow_congruence {R Γ₀ : Type*} [Ring R]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀) {p : ℕ}
    {r : Γ₀} (hrp : v (p : R) ≤ r) (hr : r ≤ 1) {n k : ℕ} {P Q H : R[X]}
    (hcong : P - (1 + X) ^ k * Q = ((1 + X) ^ p ^ n - 1) * H)
    (hH : H.gaussValuation v r ≤ 1) (hQ : r ^ (n + 1) < Q.gaussValuation v r) :
    P.gaussValuation v r = Q.gaussValuation v r := by
  have hunit : (1 + X : R[X]).gaussValuation v r = 1 := by
    have he : (1 + X : R[X]) = X - C (-1) := by simp [add_comm]
    simp only [he, gaussValuation_X_sub_C, v.map_neg, map_one, max_eq_right hr]
  have hscaled : ((1 + X) ^ k * Q).gaussValuation v r = Q.gaussValuation v r := by
    simp [gaussValuation_pow, hunit]
  have hmod := (v.gauss r).map_one_add_pow_pow_sub_one_le (x := X) (by simpa using hr) p n
  simp only [Valuation.gauss_apply, ← C_eq_natCast, gaussValuation_C, gaussValuation_X] at hmod
  have hsmall : (P - (1 + X) ^ k * Q).gaussValuation v r < Q.gaussValuation v r := by
    rw [hcong, gaussValuation_mul]
    refine (mul_le_of_le_one_right' hH).trans_lt (hmod.trans_lt ?_)
    rw [max_eq_right (by simpa using hrp), ← pow_succ']
    exact hQ
  have h := (v.gauss r).map_eq_of_sub_lt (y := P) (x := (1 + X) ^ k * Q)
    (by simpa only [Valuation.gauss_apply, hscaled] using hsmall)
  simpa only [Valuation.gauss_apply, hscaled] using h

/-- Suppose `P` is congruent to `(1 + X)^k * (A * B)` modulo `(1 + X)^(p^n) - 1`,
with the quotient of Gauss value at most `1` at radius `v p ≤ v c ≤ 1`. If the value of
`A`'s constant coefficient times the weighted value of `B`'s leading coefficient exceeds
`(v c)^(n+1)` and the residue field has more than `1 + P.natDegree` elements, there is a point
on the circle `v x = v c` at which `P` has value at least that product. -/
theorem exists_valuation_eval_ge_of_one_add_X_pow_congruence {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) {p : ℕ}
    (c : K) (hcp : v (p : K) ≤ v c) (hc : v c ≤ 1) {n k : ℕ} {P A B H : K[X]}
    (hcong : P - (1 + X) ^ k * (A * B) = ((1 + X) ^ p ^ n - 1) * H)
    (hH : H.gaussValuation v (v c) ≤ 1)
    (hsep : v c ^ (n + 1) < v (A.coeff 0) * (v B.leadingCoeff * v c ^ B.natDegree))
    (hcard : ((1 + P.natDegree : ℕ) : ENat) <
      ENat.card (IsLocalRing.ResidueField v.valuationSubring)) :
    ∃ x : K, v x = v c ∧ v (A.coeff 0) * (v B.leadingCoeff * v c ^ B.natDegree) ≤ v (P.eval x) := by
  have hA : v (A.coeff 0) ≤ A.gaussValuation v (v c) := by
    simpa using le_gaussValuation v (v c) A 0
  have hB := le_gaussValuation v (v c) B B.natDegree
  rw [coeff_natDegree] at hB
  have hprod : v (A.coeff 0) * (v B.leadingCoeff * v c ^ B.natDegree) ≤
      (A * B).gaussValuation v (v c) := by
    rw [gaussValuation_mul]
    exact mul_le_mul' hA hB
  obtain ⟨x, hx, hP⟩ := exists_forall_valuation_eval_eq_gaussValuation_of_sum_natDegree_lt
    v {()} (fun _ ↦ P) c (by simpa using hcard)
  refine ⟨x, hx, ?_⟩
  rw [hP () (by simp), v.gaussValuation_eq_of_one_add_X_pow_congruence hcp hc hcong hH
    (hsep.trans_le hprod)]
  exact hprod

end Valuation

namespace AddValuation

open Polynomial

/-- **An additive form of the congruence estimate, for integral polynomials.** Let `v` be an
additive valuation of `K` whose residue field has more than `1 + deg(P)` elements, and let `P`,
`A`, `B` have integral coefficients, with `P ≡ (1 + X) ^ k A B` modulo `(1 + X) ^ p ^ N - 1` and
`B` of unit leading coefficient. If `0 ≤ v(c) ≤ v(p)` and `v(A(0)) + deg(B) v(c) < (N + 1) v(c)`,
then `v(P(x)) ≤ v(A(0)) + deg(B) v(c)` at some `x` with `v(x) = v(c)`. -/
theorem exists_eval_le_of_one_add_X_pow_congruence {K Γ : Type*} [Field K] [AddCommGroup Γ]
    [LinearOrder Γ] [IsOrderedAddMonoid Γ] (v : AddValuation K (WithTop Γ)) {p N k : ℕ}
    {P A B H : K[X]} (hP : P ∈ lifts v.toValuation.integer.subtype)
    (hA : A ∈ lifts v.toValuation.integer.subtype) (hB : B ∈ lifts v.toValuation.integer.subtype)
    (hcong : P - (1 + X) ^ k * (A * B) = ((1 + X) ^ p ^ N - 1) * H)
    (hB_lead : v B.leadingCoeff = 0) {c : K} (hc : 0 ≤ v c) (hcp : v c ≤ v (p : K))
    (hsep : v (A.coeff 0) + B.natDegree • v c < (N + 1) • v c)
    (hcard : ((1 + P.natDegree : ℕ) : ENat) <
      ENat.card (IsLocalRing.ResidueField v.toValuation.valuationSubring)) :
    ∃ x : K, v x = v c ∧ v (P.eval x) ≤ v (A.coeff 0) + B.natDegree • v c := by
  set V := v.toValuation
  -- The quotient `H` has integral coefficients, as `(1 + X) ^ p ^ N - 1` is monic over them.
  have hF : P - (1 + X) ^ k * (A * B) ∈ lifts V.integer.subtype := by
    have hX : (1 + X : K[X]) ^ k ∈ lifts V.integer.subtype :=
      pow_mem (add_mem (one_mem _) (X_mem_lifts _)) k
    rw [lifts_iff_liftsRing] at hP hA hB hX ⊢
    exact sub_mem hP (mul_mem hX (mul_mem hA hB))
  have hc' : V c ≤ 1 := (mem_integer_toValuation_iff v).2 hc
  -- If `p ^ N = 0`, the modulus is `0` and the quotient can be taken to be `0`.
  obtain ⟨H, hcong, hH⟩ : ∃ H : K[X], P - (1 + X) ^ k * (A * B) = ((1 + X) ^ p ^ N - 1) * H ∧
      H.gaussValuation V (V c) ≤ 1 := by
    rcases eq_or_ne (p ^ N) 0 with h0 | h0
    · exact ⟨0, by simpa [h0] using hcong, by simp [gaussValuation_zero]⟩
    refine ⟨H, hcong, (monotone_gaussValuation V H hc').trans
      ((Valuation.gaussValuation_le_one_iff_mem_lifts V).2 ?_)⟩
    exact mem_lifts_of_eq_map_mul (TauCeti.Polynomial.monic_one_add_X_pow_sub_one h0) hF
      (by simpa using hcong)
  have hsep' : V c ^ (N + 1) < V (A.coeff 0) * (V B.leadingCoeff * V c ^ B.natDegree) := by
    simpa only [_root_.map_mul, _root_.map_pow] using (toValuation_lt_toValuation_iff v
      (x := c ^ (N + 1)) (y := A.coeff 0 * (B.leadingCoeff * c ^ B.natDegree))).2
      (by simpa [hB_lead] using hsep)
  obtain ⟨x, hx, hPx⟩ := Valuation.exists_valuation_eval_ge_of_one_add_X_pow_congruence V c
    ((toValuation_le_toValuation_iff v).2 hcp) hc' hcong hH hsep' hcard
  refine ⟨x, (toValuation_eq_toValuation_iff v).1 hx, ?_⟩
  simpa [hB_lead] using (toValuation_le_toValuation_iff v
    (x := A.coeff 0 * (B.leadingCoeff * c ^ B.natDegree)) (y := P.eval x)).1
    (by simpa only [_root_.map_mul, _root_.map_pow] using hPx)

end AddValuation

#lint
