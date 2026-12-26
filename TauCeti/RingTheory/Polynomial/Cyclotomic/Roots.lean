/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.RingTheory.Polynomial.Cyclotomic.AdjoinRoot
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Roots of cyclotomic and related polynomials at primitive roots of unity

A primitive `e`-th root of unity in a domain is a root of the cyclotomic polynomial `Φ_e` over any
ring, once its coefficients are mapped into the domain along a ring homomorphism. In an integral
domain containing a suitable primitive root of unity, this file also records the root multisets of
`∑ k ∈ Finset.range (n + 1), X ^ k`, `X ^ n + 1`, and `(X ^ (n - 1) + 1) * (X + 1)`. In any integral
domain, the `n`-th roots of unity are `1` together with the roots of `∑ k ∈ Finset.range n, X ^ k`.

## Main results

* `IsPrimitiveRoot.eval₂_cyclotomic`: for `e > 0`, a primitive `e`-th root of unity in a domain is
  a root of `cyclotomic e S` along any ring homomorphism `S →+* R`;
  `IsPrimitiveRoot.aeval_cyclotomic` is the case of an algebra map, and
  `IsPrimitiveRoot.aeval_sub_one_cyclotomic_comp_X_add_one` says that `ζ - 1` is a root of
  `Φ_e(X + 1)` for such a root `ζ`.
* `Polynomial.aeval_primitiveRoots_val_cyclotomic`: the primitive `n`-th roots of unity `ξ` of a
  domain `A` form together a root of `Φ_n` in `∏_ξ A`.
* `IsPrimitiveRoot.cyclotomic_dvd_iff_forall_aeval_eq_zero`,
  `IsPrimitiveRoot.cyclotomic_dvd_iff_aeval_primitiveRoots_val_eq_zero`: over a subring of a domain
  `A` containing a primitive `n`-th root of unity, `Φ_n` divides exactly the polynomials vanishing
  at all primitive `n`-th roots of unity of `A`, that is at the root of `Φ_n` in `∏_ξ A`.
* `Polynomial.nthRoots_one_eq_cons_roots_sum_range_X_pow`: the `n`-th roots of unity are `1`
  together with the roots of `∑ k < n, X ^ k`, over any integral domain.
* `Polynomial.roots_sum_range_X_pow`, `Polynomial.roots_X_pow_add_one`, and
  `Polynomial.roots_X_pow_add_one_mul_X_add_one`: root multisets of `∑ k < n + 1, X ^ k`,
  `X ^ n + 1`, and `(X ^ (n - 1) + 1) * (X + 1)` over any integral domain with a primitive root of
  unity.
* `Polynomial.isRoot_prod_cyclotomic_pow_iff`: a primitive `p ^ k`-th root of unity is a root of
  `∏_{j ∈ s} Φ_{p ^ j}` exactly when `k ∈ s`.
* `Polynomial.pow_eq_one_of_isRoot_cyclotomic`: in any commutative ring, a root of `Φ_n` is an
  `n`-th root of unity, for every `n`.
* `Polynomial.isUnit_pow_sub_one_of_isRoot_cyclotomic`: in a commutative `ℚ`-algebra, `ζ ^ a - 1` is
  a unit for a root `ζ` of `Φ_n` and `n ∤ a`.
* `Polynomial.pow_choose_two_eq_neg_one_pow_of_isRoot_cyclotomic`: in any commutative ring, a root
  `ζ` of `Φ_n` satisfies `ζ ^ n.choose 2 = (-1) ^ (n + 1)`.
* `Polynomial.natCast_eq_zero_of_isRoot_cyclotomic_mul`: if `ζ ^ d = 1` and `c ≠ 1`, a root `ζ` of
  `Φ_{d * c}` makes `c` vanish.
* `Polynomial.exists_isPrimitiveRoot_of_isRoot_cyclotomic`: in any commutative ring, a root of
  `Φ_n` is a primitive `m`-th root of unity for a positive divisor `m` of `n` with `Φ_n` a power of
  `Φ_m`.
* `Polynomial.isUnit_sub_one_iff_of_isRoot_cyclotomic`: for a prime `p` and a root `z` of
  `Φ_{p ^ (k + 1)}` in any commutative ring, `z - 1` is a unit exactly when `p` is, since `z - 1`
  divides `p` and `p` divides `(z - 1) ^ p ^ (k + 1)`.
-/

public section

open Polynomial

namespace IsPrimitiveRoot

/-- For `e > 0`, a primitive `e`-th root of unity `r` in a domain `R` is a root of the cyclotomic
polynomial `Φ_e` over any ring, mapped to `R` along any ring homomorphism `f`. Mathlib's
`IsPrimitiveRoot.isRoot_cyclotomic` is the case of `Φ_e` taken over `R` itself. -/
theorem eval₂_cyclotomic {e : ℕ} {S R : Type*} [Ring S] [CommRing R] [IsDomain R] [NeZero e]
    (f : S →+* R) {r : R} (hr : IsPrimitiveRoot r e) : (cyclotomic e S).eval₂ f r = 0 := by
  rw [← eval_map, map_cyclotomic]
  exact hr.isRoot_cyclotomic (NeZero.pos e)

/-- For `e > 0`, a primitive `e`-th root of unity `r` in a domain `R` that is an `S`-algebra is a
root of the cyclotomic polynomial `Φ_e` over `S`. -/
theorem aeval_cyclotomic {e : ℕ} {S R : Type*} [CommRing S] [CommRing R] [IsDomain R] [NeZero e]
    [Algebra S R] {r : R} (hr : IsPrimitiveRoot r e) : aeval r (cyclotomic e S) = 0 := by
  rw [aeval_def]
  exact hr.eval₂_cyclotomic (algebraMap S R)

/-- For `e > 0` and a primitive `e`-th root of unity `r` in a domain `R` that is an `S`-algebra,
`r - 1` is a root of the shifted cyclotomic polynomial `Φ_e(X + 1)` over `S`. -/
theorem aeval_sub_one_cyclotomic_comp_X_add_one {e : ℕ} {S R : Type*} [CommRing S] [CommRing R]
    [IsDomain R] [NeZero e] [Algebra S R] {r : R} (hr : IsPrimitiveRoot r e) :
    aeval (r - 1) ((cyclotomic e S).comp (X + 1)) = 0 := by
  simpa [aeval_comp] using hr.aeval_cyclotomic (S := S)

/-- An integer polynomial vanishing at a primitive root of positive order in characteristic
zero vanishes at every primitive root of the same order in any integral domain. -/
theorem aeval_eq_zero_of_aeval_eq_zero {n : ℕ} [NeZero n] {R S : Type*}
    [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [CharZero S]
    {ζ : R} {μ : S} (hζ : IsPrimitiveRoot ζ n) (hμ : IsPrimitiveRoot μ n)
    {g : ℤ[X]} (hg : aeval μ g = 0) : aeval ζ g = 0 := by
  refine aeval_eq_zero_of_dvd_aeval_eq_zero ?_ (hζ.aeval_cyclotomic (S := ℤ))
  rw [cyclotomic_eq_minpoly hμ (NeZero.pos n)]
  exact minpoly.isIntegrallyClosed_dvd (hμ.isIntegral (NeZero.pos n)) hg

/-- Let `A` be a domain containing `R` and a primitive `n`-th root of unity. The cyclotomic
polynomial `Φ_n` divides a polynomial over `R` exactly when that polynomial vanishes at all
primitive `n`-th roots of unity of `A`. -/
theorem cyclotomic_dvd_iff_forall_aeval_eq_zero {n : ℕ} {R A : Type*} [CommRing R] [CommRing A]
    [IsDomain A] [Algebra R A] [FaithfulSMul R A] {ζ : A} (hζ : IsPrimitiveRoot ζ n) {p : R[X]} :
    cyclotomic n R ∣ p ↔ ∀ ξ ∈ primitiveRoots n A, aeval ξ p = 0 := by
  rw [← map_dvd_map (algebraMap R A) (FaithfulSMul.algebraMap_injective R A)
    (cyclotomic.monic n R), map_cyclotomic, cyclotomic_eq_prod_X_sub_primitiveRoots hζ,
    Finset.prod_X_sub_C_dvd_iff]
  simp only [IsRoot.def, eval_map_algebraMap]

/-- Let `A` be a domain containing `R` and a primitive `n`-th root of unity. The cyclotomic
polynomial `Φ_n` divides a polynomial over `R` exactly when that polynomial vanishes at the root
`(ξ)_ξ` of `Φ_n` in `∏_ξ A` formed by all primitive `n`-th roots of unity `ξ` of `A`. -/
theorem cyclotomic_dvd_iff_aeval_primitiveRoots_val_eq_zero {n : ℕ} {R A : Type*} [CommRing R]
    [CommRing A] [IsDomain A] [Algebra R A] [FaithfulSMul R A] {ζ : A} (hζ : IsPrimitiveRoot ζ n)
    {p : R[X]} :
    cyclotomic n R ∣ p ↔ aeval (fun ξ : primitiveRoots n A ↦ (ξ : A)) p = 0 := by
  rw [hζ.cyclotomic_dvd_iff_forall_aeval_eq_zero, aeval_pi_apply, _root_.funext_iff]
  simp only [Subtype.forall, Pi.zero_apply]

end IsPrimitiveRoot

namespace Polynomial

/-- The primitive `n`-th roots of unity of a domain `A` form together a root of `Φ_n` in the product
algebra `∏_ξ A`. -/
theorem aeval_primitiveRoots_val_cyclotomic {n : ℕ} [NeZero n] {R A : Type*}
    [CommRing R] [CommRing A] [IsDomain A] [Algebra R A] :
    aeval (fun ξ : primitiveRoots n A ↦ (ξ : A)) (cyclotomic n R) = 0 := by
  rw [aeval_pi_apply]
  exact _root_.funext fun ξ ↦ (isPrimitiveRoot_of_mem_primitiveRoots ξ.property).aeval_cyclotomic

/-- In an integral domain `K`, the `n`-th roots of unity (`n ≠ 0`) are `1` together with the roots
of `∑ k ∈ Finset.range n, X ^ k`, since that sum times `X - 1` is `X ^ n - 1`. -/
theorem nthRoots_one_eq_cons_roots_sum_range_X_pow {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    (hn : n ≠ 0) :
    nthRoots n (1 : K) = 1 ::ₘ (∑ k ∈ Finset.range n, (X : K[X]) ^ k).roots := by
  have hp : (∑ k ∈ Finset.range n, (X : K[X]) ^ k) * (X - C 1) = X ^ n - C 1 := by
    simpa only [C_1] using geom_sum_mul (X : K[X]) n
  rw [nthRoots, ← hp, roots_mul (hp ▸ X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn) 1),
    roots_X_sub_C, add_comm, Multiset.singleton_add]

/-- In an integral domain `K` with a primitive `(n + 1)`-th root of unity `ζ`, the root multiset of
`∑ k ∈ Finset.range (n + 1), X ^ k` consists of `ζ ^ 1, ζ ^ 2, …, ζ ^ n`, each with multiplicity
one. -/
theorem roots_sum_range_X_pow {K : Type*} [CommRing K] [IsDomain K] {ζ : K} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ (n + 1)) :
    (∑ k ∈ Finset.range (n + 1), (X : K[X]) ^ k).roots =
      Multiset.ofList ((List.range n).map fun k => ζ ^ (k + 1)) := by
  have hroots : 1 ::ₘ (∑ k ∈ Finset.range (n + 1), (X : K[X]) ^ k).roots =
      (Multiset.range (n + 1)).map fun k => ζ ^ k * 1 := by
    rw [← nthRoots_one_eq_cons_roots_sum_range_X_pow n.succ_ne_zero,
      hζ.nthRoots_eq (one_pow (n + 1))]
  rw [← Multiset.coe_range, List.range_succ_eq_map, Multiset.map_coe, List.map_cons, List.map_map,
    pow_zero, one_mul, ← Multiset.cons_coe] at hroots
  exact (Multiset.cons_inj_right 1).1 hroots |>.trans
    (congrArg Multiset.ofList (List.map_congr_left fun k _ => mul_one _))

/-- In an integral domain `K` with a primitive `(2 * n)`-th root of unity `ζ`, the root multiset
of `X ^ n + 1` consists of the odd powers `ζ ^ 1, ζ ^ 3, …, ζ ^ (2n - 1)`, each with multiplicity
one. -/
theorem roots_X_pow_add_one {K : Type*} [CommRing K] [IsDomain K] {ζ : K} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ (2 * n)) :
    ((X : K[X]) ^ n + 1).roots =
      Multiset.ofList ((List.range n).map fun k => ζ ^ (2 * k + 1)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [pow_zero, ← C_1, ← C_add, roots_C]
    simp
  have hneg : ζ ^ n = -1 := (hζ.pow (by omega) (mul_comm 2 n)).eq_neg_one_of_two_right
  have hζ2 : IsPrimitiveRoot (ζ ^ 2) n := hζ.pow (by omega) rfl
  have hx : (X : K[X]) ^ n + 1 = X ^ n - C (-1) := by simp [sub_neg_eq_add]
  rw [hx, ← nthRoots, hζ2.nthRoots_eq hneg, ← Multiset.coe_range, Multiset.map_coe]
  exact congrArg Multiset.ofList (List.map_congr_left fun k _ => by rw [← pow_mul, ← pow_succ])

/-- In an integral domain `K` with a primitive `(2 * (n - 1))`-th root of unity `ζ` (`2 ≤ n`), the
root multiset of `(X ^ (n - 1) + 1) * (X + 1)` consists of `ζ ^ (2k + 1)` (`k < n - 1`) together
with `ζ ^ (n - 1) = -1` (so `-1` has multiplicity two when `n` is even). -/
theorem roots_X_pow_add_one_mul_X_add_one {K : Type*} [CommRing K] [IsDomain K] {ζ : K} {n : ℕ}
    (hn : 2 ≤ n) (hζ : IsPrimitiveRoot ζ (2 * (n - 1))) :
    (((X : K[X]) ^ (n - 1) + 1) * (X + 1)).roots =
      Multiset.ofList (((List.range (n - 1)).map (fun k => 2 * k + 1) ++ [n - 1]).map (ζ ^ ·)) := by
  have hm : 0 < n - 1 := by omega
  have hp1 : (X : K[X]) ^ (n - 1) + 1 ≠ 0 := by simpa using X_pow_add_C_ne_zero hm (1 : K)
  have hp2 : (X : K[X]) + 1 ≠ 0 := by simpa using X_pow_add_C_ne_zero zero_lt_one (1 : K)
  have hneg : ζ ^ (n - 1) = -1 := (hζ.pow (by omega) (mul_comm 2 (n - 1))).eq_neg_one_of_two_right
  have hx1 : (X + 1 : K[X]).roots = {ζ ^ (n - 1)} := by
    rw [← C_1, roots_X_add_C, hneg]
  rw [roots_mul (mul_ne_zero hp1 hp2), roots_X_pow_add_one hζ, hx1, List.map_append,
    List.map_map, List.map_singleton]
  rfl

/-- For `p ≠ 1` and a domain in which `p` is nonzero, a primitive `p ^ k`-th root of unity is a
root of `∏_{j ∈ s} Φ_{p ^ j}` exactly when `k ∈ s`. -/
theorem isRoot_prod_cyclotomic_pow_iff {R : Type*} [CommRing R] [IsDomain R] (p : ℕ)
    [NeZero (p : R)] {ζ : R} {k : ℕ} (hp : p ≠ 1) (hζ : IsPrimitiveRoot ζ (p ^ k))
    (s : Finset ℕ) : (∏ j ∈ s, cyclotomic (p ^ j) R).IsRoot ζ ↔ k ∈ s := by
  have hp₂ : 2 ≤ p := by
    have : p ≠ 0 := fun h ↦ NeZero.ne (p : R) (by simp [h])
    omega
  have h (j : ℕ) : (cyclotomic (p ^ j) R).IsRoot ζ ↔ IsPrimitiveRoot ζ (p ^ j) :=
    have : NeZero ((p ^ j : ℕ) : R) := ⟨by simpa using pow_ne_zero j (NeZero.ne (p : R))⟩
    isRoot_cyclotomic_iff
  simp_rw [isRoot_prod, h]
  refine ⟨fun ⟨j, hj, hζj⟩ ↦ ?_, fun hk ↦ ⟨k, hk, hζ⟩⟩
  rwa [Nat.pow_right_injective hp₂ (hζ.unique hζj)]

/-- In any commutative ring, a root `ζ` of `Φ_n` satisfies `ζ ^ n = 1`. This is the case `i = n` of
Mathlib's `Polynomial.isRoot_of_unity_of_root_cyclotomic`, and includes `n = 0`. -/
theorem pow_eq_one_of_isRoot_cyclotomic {R : Type*} [CommRing R] {n : ℕ} {ζ : R}
    (hζ : (cyclotomic n R).IsRoot ζ) : ζ ^ n = 1 := by
  simpa [sub_eq_zero] using hζ.dvd (cyclotomic.dvd_X_pow_sub_one n R)

/-- In a commutative `ℚ`-algebra, `ζ ^ a - 1` is a unit for every root `ζ` of the cyclotomic
polynomial `Φ_n` and every `a` that `n` does not divide. -/
theorem isUnit_pow_sub_one_of_isRoot_cyclotomic {R : Type*} [CommRing R] [Algebra ℚ R] {n a : ℕ}
    {ζ : R} (hζ : (cyclotomic n R).IsRoot ζ) (h : ¬n ∣ a) : IsUnit (ζ ^ a - 1) := by
  -- `Φ_n` is coprime over `ℚ` to `X ^ a - 1`, the product of the `Φ_d` for `d ∣ a`.
  have hcop : IsCoprime (cyclotomic n ℚ) (X ^ a - 1) := by
    have ha : a ≠ 0 := by
      rintro rfl
      exact h (dvd_zero n)
    rw [← prod_cyclotomic_eq_X_pow_sub_one (Nat.pos_of_ne_zero ha)]
    exact IsCoprime.prod_right fun d hd ↦ cyclotomic.isCoprime_rat
      fun hnd ↦ h (hnd ▸ Nat.dvd_of_mem_divisors hd)
  obtain ⟨u, v, huv⟩ := hcop
  have h0 : aeval ζ (cyclotomic n ℚ) = 0 := by
    rwa [aeval_def, ← eval_map, map_cyclotomic]
  refine .of_mul_eq_one_right (aeval ζ v) ?_
  simpa [h0] using congrArg (aeval ζ) huv

/-- In any commutative ring, a root `ζ` of `Φ_n` satisfies `ζ ^ n.choose 2 = (-1) ^ (n + 1)`. The
exponent is `0 + 1 + ⋯ + (n - 1)`, so this extends the product formula
`IsPrimitiveRoot.prod_range_pow_eq_neg_one_pow` from primitive roots of unity in a domain. -/
theorem pow_choose_two_eq_neg_one_pow_of_isRoot_cyclotomic {R : Type*} [CommRing R] {n : ℕ} {ζ : R}
    (hζ : (cyclotomic n R).IsRoot ζ) : ζ ^ n.choose 2 = (-1) ^ (n + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- `Φ_0 = 1` has a root only in the zero ring.
    exact (subsingleton_of_zero_eq_one (by simpa using hζ.symm)).elim _ _
  have : NeZero n := ⟨hn⟩
  -- Specialize the product formula for the root of `Φ_n` in the domain `ℤ[X]/(Φ_n)`.
  have h := isPrimitiveRoot_root_adjoinRoot_cyclotomic_int.prod_range_pow_eq_neg_one_pow
    (NeZero.pos n)
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id, ← Nat.choose_two_right] at h
  have hζ' : (cyclotomic n ℤ).eval₂ (Int.castRingHom R) ζ = 0 := by
    rw [eval₂_eq_eval_map, map_cyclotomic, hζ.eq_zero]
  simpa using congrArg (AdjoinRoot.lift (Int.castRingHom R) ζ hζ') h

/-- If `ζ ^ d = 1` and `c ≠ 1`, a root `ζ` of `Φ_{d * c}` makes `c` vanish. -/
theorem natCast_eq_zero_of_isRoot_cyclotomic_mul {R : Type*} [CommRing R] {d c : ℕ} {ζ : R}
    (hζ : (cyclotomic (d * c) R).IsRoot ζ) (hc : c ≠ 1) (hζd : ζ ^ d = 1) : (c : R) = 0 := by
  nontriviality R
  rcases eq_or_ne c 0 with rfl | hc0
  · exact Nat.cast_zero
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hζ
  -- `Φ_{d * c}` divides `(X ^ (d * c) - 1) / (X ^ d - 1) = ∑ i < c, (X ^ d) ^ i`, which is `c`
  -- at `ζ`.
  obtain ⟨g, hg⟩ := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd R
    (Nat.mem_properDivisors.2 ⟨dvd_mul_right d c,
      lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hd0) (by omega)⟩)
  have hgeom : (X ^ d - 1 : R[X]) * ∑ i ∈ Finset.range c, (X ^ d) ^ i = X ^ (d * c) - 1 := by
    rw [mul_geom_sum, ← pow_mul]
  -- Cancel the monic factor `X ^ d - 1` from `hgeom` and `hg`.
  have h : ∑ i ∈ Finset.range c, (X ^ d : R[X]) ^ i = cyclotomic (d * c) R * g := by
    refine sub_eq_zero.1 (((monic_X_pow_sub_C (1 : R) hd0).mul_right_eq_zero_iff).1 ?_)
    rw [C_1, mul_sub, hgeom, hg, mul_assoc, sub_self]
  simpa [eval_finsetSum, hζd, hζ.eq_zero] using congrArg (eval ζ) h

/-- In any commutative ring, a root `ζ` of `Φ_n` is a primitive `m`-th root of unity for a positive
divisor `m` of `n` such that `Φ_n` is a power of `Φ_m`. Mathlib's `Polynomial.isRoot_cyclotomic_iff`
gives `m = n` in a domain in which `n` is nonzero. -/
theorem exists_isPrimitiveRoot_of_isRoot_cyclotomic {R : Type*} [CommRing R] {n : ℕ} {ζ : R}
    (hζ : (cyclotomic n R).IsRoot ζ) :
    ∃ m, 0 < m ∧ m ∣ n ∧ IsPrimitiveRoot ζ m ∧ ∃ e ≠ 0, cyclotomic n R = cyclotomic m R ^ e := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨1, one_pos, one_dvd n, Subsingleton.elim (1 : R) ζ ▸ .one, 1, one_ne_zero,
      Subsingleton.elim _ _⟩
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hζ
  have hζn : ζ ^ n = 1 := pow_eq_one_of_isRoot_cyclotomic hζ
  obtain ⟨c, hc⟩ := orderOf_dvd_of_pow_eq_one hζn
  refine ⟨_, Nat.pos_of_ne_zero fun h ↦ hn (by rw [hc, h, zero_mul]), ⟨c, hc⟩, .orderOf ζ, ?_⟩
  rcases eq_or_ne c 1 with rfl | hc1
  · exact ⟨1, one_ne_zero, by rw [hc, mul_one, pow_one]⟩
  -- Every prime factor of `c` vanishes in `R`, so `c` is a power of the characteristic `p`.
  have hc0 (q : ℕ) (hq : q.Prime) (hqc : q ∣ c) : (q : R) = 0 := by
    obtain ⟨c', rfl⟩ := hqc
    have hn' : orderOf ζ * c' * q = n := by
      rw [hc]
      ring
    refine natCast_eq_zero_of_isRoot_cyclotomic_mul (d := orderOf ζ * c') ?_ hq.ne_one
      (by rw [pow_mul, pow_orderOf_eq_one, one_pow])
    rwa [hn']
  have hp := Nat.minFac_prime hc1
  have := Fact.mk hp
  have : CharP R c.minFac := (CharP.charP_iff_prime_eq_zero hp).2 (hc0 _ hp c.minFac_dvd)
  have hc0' : c ≠ 0 := by
    rintro rfl
    exact hn (by rw [hc, mul_zero])
  obtain ⟨k, hk⟩ : ∃ k, c = c.minFac ^ k := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hc0'
    fun hq hqc ↦ ((Nat.prime_dvd_prime_iff_eq hp hq).1
      ((CharP.cast_eq_zero_iff R _ _).1 (hc0 _ hq hqc))).symm⟩
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h ↦ hc1 (by rw [hk, h, pow_zero])
  rw [hc, hk]
  by_cases hpm : c.minFac ∣ orderOf ζ
  · exact ⟨_, pow_ne_zero _ hp.ne_zero, cyclotomic_mul_prime_pow_eq_pow_of_dvd R hpm k⟩
  · refine ⟨c.minFac ^ k - c.minFac ^ (k - 1),
      Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hk0 one_pos)), ?_⟩
    rw [mul_comm]
    exact cyclotomic_mul_prime_pow_eq R hpm hk0

section Prime

variable {R : Type*} [CommRing R] {p : ℕ} [hp : Fact p.Prime] {z : R}

/-- At a root `z` of the `p ^ (k + 1)`-th cyclotomic polynomial in any commutative ring, `z - 1`
divides `p`, because `Φ_{p ^ (k + 1)}(1) = p`. Mathlib's `IsPrimitiveRoot.sub_one_dvd_natCast` is
the analogue for primitive roots in a domain. -/
theorem sub_one_dvd_natCast_of_isRoot_cyclotomic {k : ℕ}
    (hz : (cyclotomic (p ^ (k + 1)) R).IsRoot z) : z - 1 ∣ (p : R) := by
  have h := sub_dvd_eval_sub z 1 (cyclotomic (p ^ (k + 1)) R)
  rwa [hz.eq_zero, eval_one_cyclotomic_prime_pow, zero_sub, dvd_neg] at h

/-- At a root `z` of the `p ^ (k + 1)`-th cyclotomic polynomial in any commutative ring, `p`
divides `(z - 1) ^ p ^ (k + 1)`: since `z ^ p ^ (k + 1) = 1`, the binomial expansion of
`((z - 1) + 1) ^ p ^ (k + 1)` gives `(z - 1) ^ p ^ (k + 1) ≡ 0` modulo `p`. -/
theorem natCast_dvd_sub_one_pow_of_isRoot_cyclotomic {k : ℕ}
    (hz : (cyclotomic (p ^ (k + 1)) R).IsRoot z) : (p : R) ∣ (z - 1) ^ p ^ (k + 1) := by
  have hzp : z ^ p ^ (k + 1) = 1 :=
    pow_eq_one_of_isRoot_cyclotomic hz
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out (z - 1) 1 (k + 1)
  rw [sub_add_cancel, one_pow, hzp] at hr
  exact ⟨-((z - 1) * r), by linear_combination -hr⟩

/-- **At a root `z` of `Φ_{p ^ (k + 1)}`, `z - 1` is a unit exactly when `p` is**, in any
commutative ring. Mathlib's `IsPrimitiveRoot.isUnit_sub_one_iff_of_prime_pow` is the analogue for
primitive roots in a domain. -/
theorem isUnit_sub_one_iff_of_isRoot_cyclotomic {k : ℕ}
    (hz : (cyclotomic (p ^ (k + 1)) R).IsRoot z) : IsUnit (z - 1) ↔ IsUnit (p : R) :=
  ⟨fun h ↦ isUnit_of_dvd_unit (natCast_dvd_sub_one_pow_of_isRoot_cyclotomic hz) (h.pow _),
    fun h ↦ isUnit_of_dvd_unit (sub_one_dvd_natCast_of_isRoot_cyclotomic hz) h⟩

end Prime

end Polynomial
