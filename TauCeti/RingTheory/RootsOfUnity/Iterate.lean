/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Iterates of a ring endomorphism on powers of a root of unity

Let `U` be a ring endomorphism of a semiring `R`, and let `U z = z ^ a` for an element `z`
and a natural number `a`. The `k`-th iterate of `U` sends `z ^ n` to `z ^ (a ^ k * n)`.
If `z` is a primitive root of unity of positive order `m` in a commutative semiring, the
iterate fixes `z` exactly when `a ^ k ≡ 1 [MOD m]`.

## Main definitions

This file defines no new objects.

## Main results

* `RingHom.pow_apply_pow_eq_pow_pow_mul`: the `k`-th iterate of `U` on `z ^ n`.
* `RingHom.pow_apply_eq_self_iff_modEq`: the iterate fixes a primitive root `z` exactly
  when `a ^ k ≡ 1 [MOD m]`.

## References

The results use only elementary facts about iterates and primitive roots of unity.
-/

public section

namespace TauCeti

/-- The `k`-th iterate of a ring endomorphism `U` with `U z = z ^ a` sends `z ^ n` to
`z ^ (a ^ k * n)`. -/
theorem _root_.RingHom.pow_apply_pow_eq_pow_pow_mul {R : Type*} [Semiring R] (U : R →+* R)
    (z : R) (a : ℕ) (hz : U z = z ^ a) (k n : ℕ) :
    (U ^ k) (z ^ n) = z ^ (a ^ k * n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' U k, RingHom.coe_mul, Function.comp_apply, ih, map_pow, hz, ← pow_mul,
      pow_succ' a k, mul_assoc]

/-- For a primitive root `z` of positive order `m`, the `k`-th iterate of a ring
endomorphism `U` with `U z = z ^ a` fixes `z` exactly when `a ^ k ≡ 1 [MOD m]`. -/
theorem _root_.RingHom.pow_apply_eq_self_iff_modEq {R : Type*} [CommSemiring R]
    (U : R →+* R) {z : R} {a m : ℕ} (hm : 0 < m) (hz : IsPrimitiveRoot z m)
    (hUz : U z = z ^ a) (k : ℕ) :
    (U ^ k) z = z ↔ Nat.ModEq m (a ^ k) 1 := by
  have h1 := RingHom.pow_apply_pow_eq_pow_pow_mul U z a hUz k 1
  rw [pow_one, mul_one] at h1
  have key : z ^ a ^ k = z ^ 1 ↔ Nat.ModEq m (a ^ k) 1 := by
    rw [(hz.isOfFinOrder hm.ne').pow_eq_pow_iff_modEq, hz.eq_orderOf]
  rw [h1, ← key, pow_one]

end TauCeti

end
