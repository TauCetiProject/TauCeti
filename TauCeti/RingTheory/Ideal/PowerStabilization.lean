/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import TauCeti.Algebra.Algebra.Operations
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Finiteness.Nakayama

/-!
# Stabilization and strict decrease of the powers of an ideal

A criterion for the powers of an ideal `I` to become constant: if some `i ∈ I` is such that
`1 + i` annihilates `I ^ n`, then `I ^ (n + 1) = I ^ n`, and hence, by
`Submodule.pow_eq_pow_of_pow_succ_eq_pow`, the powers are constant from `n` on. The ring need not
be commutative.

In the opposite direction, in a commutative ring without zero divisors, the powers of any finitely
generated nonzero proper ideal strictly decrease (`Ideal.FG.pow_right_strictAnti`), by Nakayama's
lemma.

In Wedhorn's proof of Proposition 7.49(2) such an `i` is produced from a finitely generated `I` by
localizing at `1 + I`; that step is not part of this file.

The powers of an ideal of a commutative Artinian ring always stabilize, so some power is idempotent.

## Main results

* `Ideal.pow_succ_eq_pow_of_forall_mul_eq_zero`: an `i ∈ I` whose `1 + i` annihilates `I ^ n`
  gives `I ^ (n + 1) = I ^ n`.
* `Ideal.pow_eq_pow_of_forall_mul_eq_zero`: hence `I ^ k = I ^ n` for all `k ≥ n`.
* `Ideal.FG.pow_right_strictAnti`: in a commutative ring without zero divisors, the powers of a
  finitely generated nonzero proper ideal strictly decrease.
* `Ideal.exists_isIdempotentElem_pow`: in a commutative Artinian ring, some power `I ^ (n + 2)` is
  idempotent.

## References

* [Wedhorn, *Adic Spaces*][wedhorn_adic], proof of Proposition 7.49(2), where this criterion is
  the closing step.
-/

public section

namespace Ideal

variable {R : Type*} [Ring R] {I : Ideal R} {i : R} {n : ℕ}

/-- If some `i ∈ I` is such that `1 + i` annihilates `I ^ n`, then `I ^ (n + 1) = I ^ n`. -/
theorem pow_succ_eq_pow_of_forall_mul_eq_zero (hi : i ∈ I) (h : ∀ x ∈ I ^ n, (1 + i) * x = 0) :
    I ^ (n + 1) = I ^ n := by
  -- For `n ≠ 0`, `x = -(i * x)` lies in `I * I ^ n = I ^ (n + 1)`. At `n = 0` that identity fails
  -- for a left ideal; instead `1 + i` annihilating `1` puts `1 = -i` in `I`.
  refine le_antisymm (Ideal.pow_le_pow_right n.le_succ) fun x hx ↦ ?_
  obtain rfl | hn := eq_or_ne n 0
  · have hone : (1 : R) = -i := eq_neg_of_add_eq_zero_left <| by
      simpa using h 1 (by simp [Submodule.pow_zero, one_eq_top])
    simp [(eq_top_iff_one I).mpr (hone ▸ neg_mem hi), Submodule.pow_one]
  · rw [eq_neg_of_add_eq_zero_left (by rw [← one_add_mul, h x hx] : x + i * x = 0),
      I.pow_succ' hn]
    exact neg_mem (mul_mem_mul hi hx)

/-- If some `i ∈ I` is such that `1 + i` annihilates `I ^ n`, then the powers of `I` are constant
from `n` on. -/
theorem pow_eq_pow_of_forall_mul_eq_zero (hi : i ∈ I) (h : ∀ x ∈ I ^ n, (1 + i) * x = 0) {k : ℕ}
    (hk : n ≤ k) : I ^ k = I ^ n :=
  Submodule.pow_eq_pow_of_pow_succ_eq_pow (pow_succ_eq_pow_of_forall_mul_eq_zero hi h) hk

/-- **Powers of a finitely generated nonzero proper ideal strictly decrease.** In a commutative
ring without zero divisors, if `I` is finitely generated, nonzero, and proper, then `I ^ (n + 1)`
is strictly contained in `I ^ n` for every `n`, so `n ↦ I ^ n` is strictly antitone. -/
theorem FG.pow_right_strictAnti {R : Type*} [CommRing R] [NoZeroDivisors R] {I : Ideal R}
    (hfg : I.FG) (h0 : I ≠ ⊥) (htop : I ≠ ⊤) : StrictAnti (I ^ ·) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ lt_of_le_not_ge (Ideal.pow_le_pow_right n.le_succ) ?_
  intro hle
  rw [pow_succ', ← smul_eq_mul] at hle
  obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I (I ^ n) hfg.pow hle
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (pow_ne_zero n h0)
  have hr0 : r = 0 := (mul_eq_zero.mp (hr x hx)).resolve_right hx0
  exact htop (Ideal.eq_top_of_isUnit_mem _ (by simpa [hr0] using hr1) isUnit_one.neg)

/-- For every ideal `I` of a commutative Artinian ring, some power `I ^ (n + 2)` is idempotent. -/
theorem exists_isIdempotentElem_pow {A : Type*} [CommRing A] [IsArtinianRing A] (I : Ideal A) :
    ∃ n, IsIdempotentElem (I ^ (n + 2)) := by
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes (R := A) (M := A)
    ⟨fun n ↦ OrderDual.toDual (I ^ n), fun _ _ h ↦ Ideal.pow_le_pow_right h⟩
  have hn' (m : ℕ) (hm : n ≤ m) : I ^ n = I ^ m := OrderDual.toDual_inj.1 (hn m hm)
  exact ⟨n, by
    rw [IsIdempotentElem, ← pow_add, ← hn' (n + 2) (by omega), ← hn' _ (by omega)]⟩

end Ideal
