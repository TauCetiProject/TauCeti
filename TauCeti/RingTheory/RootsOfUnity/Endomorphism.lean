/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Monoid endomorphisms on roots of unity

In a domain the `n`-th roots of unity are exactly the powers of a primitive one, so a monoid
endomorphism is pinned down on all of them by its value on a single primitive `n`-th root: if it
raises that root to the `j`-th power, it raises every `n`-th root of unity to the `j`-th power.

If a monoid endomorphism raises an element `z` to the `a`-th power, then its `k`-th iterate raises
each power of `z` to the `a ^ k`-th power. For a primitive `m`-th root of unity `z`, the `k`-th
iterate therefore fixes `z` exactly when `a ^ k ≡ 1 [MOD m]`.

## Main results

* `IsPrimitiveRoot.map_eq_pow`: a monoid endomorphism sending a primitive `n`-th root of
  unity `ζ` to `ζ ^ j` sends every `n`-th root of unity `μ` to `μ ^ j`.
* `iterate_map_pow_eq_pow_pow_mul`: if `f z = z ^ a`, then `f^[k] (z ^ n) = z ^ (a ^ k * n)`.
* `IsPrimitiveRoot.iterate_map_eq_self_iff_modEq`: if `f z = z ^ a` for a primitive `m`-th root of
  unity `z`, then `f^[k]` fixes `z` exactly when `a ^ k ≡ 1 [MOD m]`.
-/

public section

/-- A monoid endomorphism that raises one primitive `n`-th root of unity to the `j`-th power
raises every `n`-th root of unity to the `j`-th power, since the `n`-th roots of unity are exactly
the powers of a primitive one. -/
theorem IsPrimitiveRoot.map_eq_pow {R : Type*} [CommRing R] [IsDomain R] {F : Type*}
    [FunLike F R R] [MonoidHomClass F R R] {n j : ℕ} [NeZero n] {ζ : R}
    (hζ : IsPrimitiveRoot ζ n) (σ : F) (hσ : σ ζ = ζ ^ j) {μ : R} (hμ : μ ^ n = 1) :
    σ μ = μ ^ j := by
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ
  rw [map_pow, hσ, ← pow_mul, ← pow_mul, Nat.mul_comm]

/-- If a monoid endomorphism `f` sends `z` to `z ^ a`, then its `k`-th iterate sends `z ^ n` to
`z ^ (a ^ k * n)`. -/
theorem iterate_map_pow_eq_pow_pow_mul {M F : Type*} [Monoid M] [FunLike F M M]
    [MonoidHomClass F M M] (f : F) {z : M} {a : ℕ} (hz : f z = z ^ a) (k n : ℕ) :
    f^[k] (z ^ n) = z ^ (a ^ k * n) := by
  induction k with
  | zero => simp
  | succ k ih => simp [Function.iterate_succ_apply', ih, hz, ← pow_mul, pow_succ', mul_assoc]

/-- If a monoid endomorphism `f` sends a primitive `m`-th root of unity `z` to `z ^ a`, then its
`k`-th iterate fixes `z` exactly when `a ^ k ≡ 1 [MOD m]`. -/
theorem IsPrimitiveRoot.iterate_map_eq_self_iff_modEq {M F : Type*} [CommMonoid M] [FunLike F M M]
    [MonoidHomClass F M M] (f : F) {z : M} {a m : ℕ} (hm : 0 < m) (hz : IsPrimitiveRoot z m)
    (hfz : f z = z ^ a) (k : ℕ) : f^[k] z = z ↔ a ^ k ≡ 1 [MOD m] := by
  have h := iterate_map_pow_eq_pow_pow_mul f hfz k 1
  rw [pow_one, mul_one] at h
  rw [h, hz.eq_orderOf, ← (hz.isOfFinOrder hm.ne').pow_eq_pow_iff_modEq, pow_one]
