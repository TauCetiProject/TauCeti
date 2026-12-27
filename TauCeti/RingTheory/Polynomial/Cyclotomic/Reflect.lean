/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.IndexMonoid
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# Cyclotomic polynomials are palindromic

For `n ≠ 1` the coefficient sequence of the cyclotomic polynomial `Φ_n` reads the same in both
directions: over any commutative ring, reflecting `cyclotomic n R` at its degree `φ(n)` returns
`cyclotomic n R`, so its coefficients of index `k` and `φ(n) - k` agree for `k ≤ φ(n)`. The
exception is `Φ_1 = X - 1`, whose reflection `1 - X` is `-Φ_1`.

Palindromicity is what makes the two-variable cyclotomic values `Φ_n(a, b)` symmetric in `a`
and `b` for `n ≠ 1`.

## Main results

* `Polynomial.reflect_cyclotomic`: `(cyclotomic n R).reflect n.totient = cyclotomic n R` for
  `n ≠ 1`.
* `Polynomial.coeff_cyclotomic_totient_sub`: for `n ≠ 1` and `k ≤ φ(n)`, the coefficients of
  `cyclotomic n R` of index `φ(n) - k` and `k` agree.
* `Polynomial.reverse_cyclotomic`: `(cyclotomic n R).reverse = cyclotomic n R` for `n ≠ 1`.
* `Polynomial.reverse_cyclotomic_one` gives the opposite sign for the first cyclotomic polynomial.
* `Polynomial.reverse_prod_cyclotomic`: a finite product of `cyclotomic (m i) R` with
  `m i ≠ 1` is reciprocal.
* `Polynomial.associated_aeval_inv_cyclotomic`,
  `TauCeti.associated_aeval_inv_of_mem_cycloIndex`,
  `TauCeti.associated_aeval_zpow_of_mem_cycloIndex`: for a unit `u`, the values of `Φ_n`, or of a
  product of cyclotomic polynomials, at `u⁻¹` and at `u` differ by a unit, and so do those at
  `u ^ a` and at `u ^ |a|`.
* `TauCeti.aeval_zpow_cyclotomic_div_gcd_eq_zero`: the integer power `ζ ^ a` of a root of `Φ_m` is a
  root of `Φ_(m / gcd(m, a))`.
-/

public section

namespace Polynomial

section

variable {R : Type*} [CommRing R]

/- The proof is by strong induction through the factorization `X ^ n - 1 = ∏_{d ∣ n} Φ_d`: the
reflection of `X ^ n - 1` at `n` is `-(X ^ n - 1)`, the proper divisors of `n ≥ 2` contribute the
single sign of `Φ_1`, and the remaining factor is cancelled because it is monic. The statement
below, covering `n = 1` as well, is the one carried through that induction. -/

/-- Reflecting `Φ_n` at `φ(n)` negates it when `n = 1` and fixes it otherwise. -/
private theorem reflect_cyclotomic_eq_C_mul (n : ℕ) :
    (cyclotomic n R).reflect n.totient = C (if n = 1 then -1 else 1) * cyclotomic n R := by
  induction n using Nat.strong_induction_on with | _ n ih
  rcases Nat.lt_trichotomy n 1 with hn | rfl | hn
  · obtain rfl : n = 0 := by omega
    simp [reflect_one]
  · simp [reflect_sub, reflect_one]
  -- For `n ≥ 2`, write `X ^ n - 1 = Φ_n * Q` with `Q` the product over the proper divisors.
  set Q := ∏ d ∈ n.properDivisors, cyclotomic d R with hQ
  have hX : (X ^ n - 1 : R[X]) = cyclotomic n R * Q := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one (by omega), ← Nat.cons_self_properDivisors (by omega),
      Finset.prod_cons]
  have hdeg : n.totient + ∑ d ∈ n.properDivisors, d.totient = n := by
    rw [← Finset.sum_cons Nat.self_notMem_properDivisors, Nat.cons_self_properDivisors (by omega),
      Nat.sum_totient]
  -- By induction, reflecting `Q` only picks up the sign of its factor `Φ_1`.
  have hreflQ : Q.reflect (∑ d ∈ n.properDivisors, d.totient) = -Q := by
    rw [hQ, reflect_prod n.properDivisors (fun d ↦ cyclotomic d R) Nat.totient
        (fun d _ ↦ natDegree_cyclotomic_le),
      Finset.prod_congr rfl fun d hd => ih d (Nat.mem_properDivisors.1 hd).2,
      Finset.prod_mul_distrib, ← map_prod, Finset.prod_ite_eq']
    simp [Nat.one_mem_properDivisors_iff_one_lt.2 hn]
  have hQdeg : Q.natDegree ≤ ∑ d ∈ n.properDivisors, d.totient :=
    (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun d _ => natDegree_cyclotomic_le)
  have hreflX : (X ^ n - 1 : R[X]).reflect n = -(X ^ n - 1) := by
    rw [reflect_sub, reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero, reflect_one]
    ring
  have key : (cyclotomic n R).reflect n.totient * -Q = -(cyclotomic n R * Q) := by
    rw [← hreflQ, ← reflect_mul _ _ natDegree_cyclotomic_le hQdeg, hdeg, ← hX, hreflX]
  have hmonic : Q.Monic := monic_prod_of_monic _ _ fun d _ => cyclotomic.monic d R
  have hzero : ((cyclotomic n R).reflect n.totient - cyclotomic n R) * Q = 0 := by
    linear_combination -key
  simp [sub_eq_zero.mp (hmonic.mul_left_eq_zero_iff.mp hzero), hn.ne']

/-- **Cyclotomic polynomials are palindromic.** For `n ≠ 1`, reflecting `Φ_n` at its degree
`φ(n)` returns `Φ_n`. -/
@[simp]
theorem reflect_cyclotomic {n : ℕ} (hn : n ≠ 1) :
    (cyclotomic n R).reflect n.totient = cyclotomic n R := by
  simp [reflect_cyclotomic_eq_C_mul, hn]

/-- For `n ≠ 1` and `k ≤ φ(n)`, the coefficients of `Φ_n` of index `φ(n) - k` and `k` agree. -/
@[simp]
theorem coeff_cyclotomic_totient_sub {n k : ℕ} (hn : n ≠ 1) (hk : k ≤ n.totient) :
    (cyclotomic n R).coeff (n.totient - k) = (cyclotomic n R).coeff k := by
  conv_rhs => rw [← reflect_cyclotomic hn]
  rw [coeff_reflect, revAt_le hk]

end

/-- **Cyclotomic polynomials are reciprocal.** For `n ≠ 1`, reversing `Φ_n` returns `Φ_n`. -/
@[simp]
theorem reverse_cyclotomic {R : Type*} [Ring R] {n : ℕ} (hn : n ≠ 1) :
    (cyclotomic n R).reverse = cyclotomic n R := by
  nontriviality R
  rw [reverse, natDegree_cyclotomic, ← map_cyclotomic_int n R, reflect_map,
    reflect_cyclotomic hn]

/-- The first cyclotomic polynomial is anti-reciprocal. -/
@[simp↓]
theorem reverse_cyclotomic_one {R : Type*} [Ring R] :
    (cyclotomic 1 R).reverse = -cyclotomic 1 R := by
  simpa [neg_sub] using reverse_X_pow_sub_C 1 (1 : R)

/-- A finite product of cyclotomic polynomials of orders different from `1` is reciprocal. -/
theorem reverse_prod_cyclotomic {R ι : Type*} [CommRing R] (s : Finset ι) (m : ι → ℕ)
    (hm : ∀ i ∈ s, m i ≠ 1) :
    (∏ i ∈ s, cyclotomic (m i) R).reverse = ∏ i ∈ s, cyclotomic (m i) R := by
  simp_rw [Finset.prod_eq_multiset_prod]
  rw [reverse_multiset_prod_of_monic (by simp [cyclotomic.monic]), Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun i hi ↦ reverse_cyclotomic (hm i hi))

/-- For a unit `u`, the values of `Φ_n` at `u⁻¹` and at `u` differ by a unit. -/
theorem associated_aeval_inv_cyclotomic {R A : Type*} [CommRing R] [Semiring A] [Algebra R A]
    (n : ℕ) (u : Aˣ) :
    Associated (aeval (↑u⁻¹ : A) (cyclotomic n R)) (aeval (u : A) (cyclotomic n R)) := by
  rcases eq_or_ne n 1 with rfl | hn
  · let := Algebra.semiringToRing R (A := A)
    exact ⟨-u, by simp [sub_mul]⟩
  · let := u.invertible
    have h := eval₂_reverse_mul_pow' (cyclotomic n R) (algebraMap R A) (u : A)
    rw [reverse_cyclotomic hn, invOf_units] at h
    exact ⟨u ^ (cyclotomic n R).natDegree, h⟩

end Polynomial

namespace TauCeti

open LaurentPolynomial Polynomial

/-- For a unit `u`, the values of a product `f` of cyclotomic polynomials at `u⁻¹` and at `u` differ
by a unit. -/
theorem associated_aeval_inv_of_mem_cycloIndex {R A : Type*} [CommRing R] [Semiring A]
    [Algebra R A] {S : Set ℕ} {f : R[X]} (hf : f ∈ cycloIndex R S) (u : Aˣ) :
    Associated (aeval (↑u⁻¹ : A) f) (aeval (u : A) f) := by
  -- It suffices to treat the variable of the commutative ring of Laurent polynomials.
  let t : R[T;T⁻¹]ˣ :=
    ⟨T 1, T (-1), by rw [← T_add, add_neg_cancel, T_zero], by rw [← T_add, neg_add_cancel, T_zero]⟩
  have h : Associated (aeval (↑t⁻¹ : R[T;T⁻¹]) f) (aeval (t : R[T;T⁻¹]) f) := by
    induction hf using cycloIndex_induction with
    | one => simp
    | gen n _ => exact associated_aeval_inv_cyclotomic n t
    | mul f g _ _ hf hg => simpa only [map_mul] using hf.mul_mul hg
  simpa [← aeval_algHom_apply, t] using h.map (laurentEval (R := R) u)

/-- For a unit `u` and an integer `a`, the values of a product `f` of cyclotomic polynomials at
`u ^ a` and at `u ^ |a|` differ by a unit. -/
theorem associated_aeval_zpow_of_mem_cycloIndex {R A : Type*} [CommRing R] [Semiring A]
    [Algebra R A] {S : Set ℕ} {f : R[X]} (hf : f ∈ cycloIndex R S) (u : Aˣ) (a : ℤ) :
    Associated (aeval (↑(u ^ a) : A) f) (aeval ((u : A) ^ a.natAbs) f) := by
  rcases a.natAbs_eq with h | h
  · conv_lhs => rw [h, zpow_natCast, Units.val_pow_eq_pow_val]
  · conv_lhs => rw [h, zpow_neg, zpow_natCast]
    simpa using associated_aeval_inv_of_mem_cycloIndex hf (u ^ a.natAbs)

/-- In any algebra, the integer power `ζ ^ a` of a unit `ζ` that is a root of `Φ_m` is a
root of `Φ_(m / gcd(m, a))`. -/
theorem aeval_zpow_cyclotomic_div_gcd_eq_zero {R B : Type*} [CommRing R] [Semiring B] [Algebra R B]
    {m : ℕ} {ζ : Bˣ} (hζ : aeval (ζ : B) (cyclotomic m R) = 0) (a : ℤ) :
    aeval (↑(ζ ^ a) : B) (cyclotomic (m / m.gcd a.natAbs) R) = 0 :=
  (associated_aeval_zpow_of_mem_cycloIndex (cyclotomic_mem_cycloIndex (Set.mem_univ _)) ζ
    a).eq_zero_iff.mpr (aeval_pow_cyclotomic_div_gcd_eq_zero hζ _)

end TauCeti
