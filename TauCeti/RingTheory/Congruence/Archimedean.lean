/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.RingTheory.Congruence.Basic

import Mathlib.Tactic.Abel

/-! # The archimedean congruence of a semiring

Two elements of a semiring are related by the archimedean congruence when each of them, plus some
element, is a natural number multiple of the other. Addition is idempotent in the quotient, and
the elements related to `0` are those with an additive inverse. So the quotient is trivial exactly
when the semiring is a ring.

## Main definitions

* `RingCon.archimedean A`: the archimedean congruence of the semiring `A`.

## Main results

* `RingCon.archimedean_add_self`: addition in the quotient is idempotent.
* `RingCon.archimedean_zero_right_iff`: an element is related to `0` exactly when it has an
  additive inverse.
-/

public section

namespace RingCon

/-- The archimedean congruence on a semiring, relating two elements when each of them, plus some
element, is a natural number multiple of the other. -/
def archimedean (A : Type*) [Semiring A] : RingCon A where
  r a b := (∃ (n : ℕ) (c : A), a + c = n • b) ∧ ∃ (n : ℕ) (c : A), b + c = n • a
  iseqv := by
    have trans {a b c : A} : (∃ (n : ℕ) (x : A), a + x = n • b) →
        (∃ (n : ℕ) (x : A), b + x = n • c) → ∃ (n : ℕ) (x : A), a + x = n • c := by
      rintro ⟨n, x, hx⟩ ⟨m, y, hy⟩
      exact ⟨n * m, x + n • y, by rw [← add_assoc, hx, ← nsmul_add, hy, mul_nsmul']⟩
    exact ⟨fun a ↦ ⟨⟨1, 0, by simp⟩, ⟨1, 0, by simp⟩⟩, And.symm,
      fun h h' ↦ ⟨trans h.1 h'.1, trans h'.2 h.2⟩⟩
  add' := by
    have add {a b c d : A} : (∃ (n : ℕ) (x : A), a + x = n • b) →
        (∃ (n : ℕ) (x : A), c + x = n • d) → ∃ (n : ℕ) (x : A), a + c + x = n • (b + d) := by
      rintro ⟨n, x, hx⟩ ⟨m, y, hy⟩
      refine ⟨n + m, x + y + (m • b + n • d), ?_⟩
      calc a + c + (x + y + (m • b + n • d))
        _ = (a + x) + (c + y) + (m • b + n • d) := by abel
        _ = (n + m) • (b + d) := by rw [hx, hy]; simp only [nsmul_add, add_nsmul]; abel
    intro _ _ _ _ h h'
    exact ⟨add h.1 h'.1, add h.2 h'.2⟩
  mul' := by
    have mul {a b c d : A} : (∃ (n : ℕ) (x : A), a + x = n • b) →
        (∃ (n : ℕ) (x : A), c + x = n • d) → ∃ (n : ℕ) (x : A), a * c + x = n • (b * d) := by
      rintro ⟨n, x, hx⟩ ⟨m, y, hy⟩
      refine ⟨n * m, a * y + x * (m • d), ?_⟩
      rw [← add_assoc, ← mul_add, hy, ← add_mul, hx, smul_mul_smul_comm]
    intro _ _ _ _ h h'
    exact ⟨mul h.1 h'.1, mul h.2 h'.2⟩

variable {A : Type*} [Semiring A]

/-- The relation defining the archimedean congruence. -/
theorem archimedean_iff {a b : A} :
    archimedean A a b ↔ (∃ (n : ℕ) (c : A), a + c = n • b) ∧ ∃ (n : ℕ) (c : A), b + c = n • a :=
  Iff.rfl

/-- An element is related to `0` by the archimedean congruence exactly when it has an additive
inverse. -/
@[simp]
theorem archimedean_zero_right_iff {a : A} : archimedean A a 0 ↔ IsAddUnit a := by
  refine archimedean_iff.trans ⟨fun ⟨⟨n, c, h⟩, _⟩ ↦ .of_add_eq_zero c (by simpa using h),
    fun h ↦ ⟨?_, 0, 0, by simp⟩⟩
  obtain ⟨c, hc⟩ := h.exists_neg
  exact ⟨0, c, by simpa using hc⟩

/-- Addition in the quotient by the archimedean congruence is idempotent. -/
@[simp]
theorem archimedean_add_self (x : (archimedean A).Quotient) : x + x = x := by
  obtain ⟨a, rfl⟩ := (archimedean A).mk'_surjective x
  rw [← map_add]
  exact (RingCon.eq _).mpr ⟨⟨2, 0, by rw [add_zero, two_nsmul]⟩, ⟨1, a, by rw [one_nsmul]⟩⟩

end RingCon
