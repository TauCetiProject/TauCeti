/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# A sign identity for primitive roots of unity

If `q²` is a primitive `l`-th root of unity in a domain and `l > 0`, then
`(-1)^(l n) q^(l n (l n - 1)) = (-1)^n` for every `n`, whether `q^l` is `1` or `-1`. The case
`n = 1` is `IsPrimitiveRoot.neg_one_pow_mul_pow_mul_sub_one_eq_neg_one` in
`TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots`.

For `r = l n` the left side is the coefficient `(-1)^r q^(r(r - 1))` of the antipode of the divided
power `E^(r)` in the quantized enveloping algebra of `sl₂`.

## Main results

* `IsPrimitiveRoot.neg_one_pow_mul_pow_mul_sub_one_eq_neg_one_pow`: the identity.
-/

public section

/-- If `q²` is a primitive `l`-th root of unity with `l > 0`, then
`(-1)^(l n) q^(l n (l n - 1)) = (-1)^n`. -/
theorem IsPrimitiveRoot.neg_one_pow_mul_pow_mul_sub_one_eq_neg_one_pow {R : Type*} [CommRing R]
    [IsDomain R] {q : R} {l : ℕ} (hq : IsPrimitiveRoot (q ^ 2) l) (hl : 0 < l) (n : ℕ) :
    (-1) ^ (l * n) * q ^ (l * n * (l * n - 1)) = (-1) ^ n := by
  -- `l n (l n - 1)` and `l (l - 1) n` differ by the multiple `l² n (n - 1)` of `2 l`.
  obtain ⟨t, ht⟩ := Nat.even_mul_pred_self n
  have h : l * n * (l * n - 1) = l * (l - 1) * n + 2 * l * (l * t) := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    obtain _ | n := n
    · obtain rfl : t = 0 := by rw [zero_mul] at ht; omega
      simp
    · have h1 : (l + 1) * (n + 1) - 1 = l * (n + 1) + n := by
        rw [add_mul, one_mul, ← add_assoc, Nat.add_sub_cancel]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, h1] at ht ⊢
      linear_combination (l + 1) ^ 2 * ht
  rw [h, pow_add, pow_mul q (2 * l), pow_mul q 2, hq.pow_eq_one, one_pow, mul_one, pow_mul,
    pow_mul q, ← mul_pow, hq.neg_one_pow_mul_pow_mul_sub_one_eq_neg_one hl]
