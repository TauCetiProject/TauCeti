/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.Algebra.Ring.Parity

/-!
# Membership and products over the `l`-th roots of an element

Let `ζ` be a primitive `l`-th root of unity in an integral domain `R` and let `α ^ l = x`. Then
the `l`-th roots of `x` are the `ζ ^ i α`, `i < l`, each counted once, and products over them
are values of `X ^ l - x`: for `0 < l`,
`∏_{δ ^ l = x} (δ + s) = (-1) ^ l ((-s) ^ l - x)`.

More generally, for `0 < k`, `d = gcd(k, n)`, `k = d k₁` and `n = d n₁`, the `n`-th powers of
the `k`-th roots of `γ` run `d` times through the `k₁`-th roots of `γ ^ n₁`, so
`∏_{β ^ k = γ} (β ^ n + s) = ((-1) ^ k₁ ((-s) ^ k₁ - γ ^ n₁)) ^ d`. These products evaluate
the resultant of two binomials and Swan's discriminant of a trinomial.

## Main results

* `IsPrimitiveRoot.mem_of_pow_eq_pow`: submonoid membership transfers between roots
  when the submonoid contains a suitable primitive root of unity.
* `IsPrimitiveRoot.prod_nthRoots_add`: the product of `δ + s` over the `l`-th roots `δ` of `x`.
* `IsPrimitiveRoot.prod_nthRoots_pow_add`: the product of `β ^ n + s` over the `k`-th roots `β`
  of `γ`.

The product formulas are adapted from B. Braams, `lean-POLY`, file `POLY/Resultant/Trinomial.lean`
(`POLY.Polynomial.prod_nthRoots_add`, `POLY.Polynomial.prod_nthRoots_pow_add`),
<https://github.com/bjbraams/lean-POLY>, where both are stated over an algebraically closed field of
characteristic zero.

## References

* R. G. Swan, *Factorization of polynomials over finite fields*, Pacific J. Math. 12 (1962),
  1099–1106, Lemma 3.
-/

public section

open Finset Polynomial

namespace IsPrimitiveRoot

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A submonoid containing a primitive `m`-th root and one `n`-th root contains every
other such root when `n ∣ m`. -/
theorem mem_of_pow_eq_pow {S : Type*} [SetLike S R] [SubmonoidClass S R] {L : S}
    {m n : ℕ} [NeZero m] {ζ β x : R} (hζ : IsPrimitiveRoot ζ m) (hd : n ∣ m)
    (hz : ζ ∈ L) (hb : β ∈ L) (hx : x ^ n = β ^ n) : x ∈ L := by
  have hxm : x ^ m = β ^ m := by
    obtain ⟨k, rfl⟩ := hd
    rw [pow_mul, pow_mul, hx]
  have h := (mem_nthRoots (NeZero.pos m)).mpr hxm
  rw [hζ.nthRoots_eq rfl, Multiset.mem_map] at h
  obtain ⟨i, -, rfl⟩ := h
  exact mul_mem (pow_mem hz i) hb

/-- If `ζ` is a primitive `l`-th root of unity, `0 < l` and `α ^ l = x`, then the product of
`δ + s` over the `l`-th roots `δ` of `x` is `(-1) ^ l ((-s) ^ l - x)`. -/
theorem prod_nthRoots_add {l : ℕ} {ζ α x : R} (hζ : IsPrimitiveRoot ζ l) (hα : α ^ l = x)
    (hl : 0 < l) (s : R) :
    ((nthRoots l x).map (· + s)).prod = (-1) ^ l * ((-s) ^ l - x) := by
  have hcard : Multiset.card (nthRoots l x) = l := by
    rw [hζ.nthRoots_eq hα, Multiset.card_map, Multiset.card_range]
  have he := congrArg (eval (-s)) (prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (monic_X_pow_sub_C x hl.ne') (by rw [natDegree_X_pow_sub_C, ← nthRoots, hcard]))
  rw [← nthRoots, eval_multiset_prod, Multiset.map_map] at he
  have hneg : (nthRoots l x).map (eval (-s) ∘ fun a ↦ X - C a) =
      ((nthRoots l x).map (· + s)).map Neg.neg := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun _ _ ↦ ?_
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C]
    ring
  rw [hneg, Multiset.prod_map_neg, Multiset.card_map, hcard] at he
  simp only [eval_sub, eval_pow, eval_X, eval_C] at he
  rw [← he, ← mul_assoc, TauCeti.neg_one_pow_mul_neg_one_pow, one_mul]

/-- If `ζ` is a primitive `k`-th root of unity, `0 < k` and `α ^ k = γ`, then with
`d = gcd(k, n)`, the product of `β ^ n + s` over the `k`-th roots `β` of `γ` is
`((-1) ^ (k / d) ((-s) ^ (k / d) - γ ^ (n / d))) ^ d`. -/
theorem prod_nthRoots_pow_add {k : ℕ} {ζ α γ : R} (hζ : IsPrimitiveRoot ζ k) (hα : α ^ k = γ)
    (hk : 0 < k) (n : ℕ) (s : R) :
    ((nthRoots k γ).map fun β ↦ β ^ n + s).prod =
      ((-1) ^ (k / k.gcd n) * ((-s) ^ (k / k.gcd n) - γ ^ (n / k.gcd n))) ^ k.gcd n := by
  have hd : 0 < k.gcd n := Nat.gcd_pos_of_pos_left n hk
  have hω : IsPrimitiveRoot (ζ ^ n) (k / k.gcd n) := hζ.pow_div_gcd n hd.ne'
  have hA : (α ^ n) ^ (k / k.gcd n) = γ ^ (n / k.gcd n) := by
    rw [← hα, ← pow_mul, ← pow_mul, ← Nat.mul_div_assoc _ (Nat.gcd_dvd_left k n),
      ← Nat.mul_div_assoc _ (Nat.gcd_dvd_right k n), mul_comm]
  -- The factors are `l`-periodic in the index, `l = k / gcd(k, n)`, since `(ζ ^ n) ^ l = 1`.
  have hper : Function.Periodic (fun i ↦ (ζ ^ n) ^ i * α ^ n + s) (k / k.gcd n) := fun i ↦ by
    simp only [pow_add, hω.pow_eq_one, mul_one]
  have hk' : k = k / k.gcd n * k.gcd n := (Nat.div_mul_cancel (Nat.gcd_dvd_left k n)).symm
  have hprod := prod_range_mul_eq_pow_of_periodic hper 0 (k.gcd n)
  simp only [zero_add] at hprod
  rw [← hω.prod_nthRoots_add hA (Nat.div_pos (Nat.gcd_le_left n hk) hd), hζ.nthRoots_eq hα,
    hω.nthRoots_eq hA]
  simp only [Multiset.map_map, ← Finset.range_val, Finset.prod_map_val, Function.comp_apply]
  rw [← hprod, ← hk']
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i n]

end IsPrimitiveRoot
