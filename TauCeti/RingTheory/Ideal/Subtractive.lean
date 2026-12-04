/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Defs

/-!
# Subtractive ideals

A left ideal `I` of a semiring is `Ideal.IsSubtractive` if `a + b ∈ I` and `b ∈ I`
force `a ∈ I`. Using the semiring ideal API, `Ideal.subtractiveClosure` constructs the
least subtractive ideal containing `I`, as characterized by `Ideal.subtractiveClosure_le_iff`.
-/

public section

namespace Ideal

variable {R : Type*} [Semiring R]

/-- A left ideal `I` is subtractive if `a + b ∈ I` and `b ∈ I` imply `a ∈ I`. -/
def IsSubtractive (I : Ideal R) : Prop :=
  ∀ ⦃a b : R⦄, b ∈ I → a + b ∈ I → a ∈ I

/-- An ideal is subtractive exactly when membership is closed under cancellation of a summand
that already belongs to the ideal. -/
-- Keep `IsSubtractive` folded in the simp normal form, rather than expanding it into a ∀.
theorem isSubtractive_iff (I : Ideal R) :
    I.IsSubtractive ↔ ∀ ⦃a b : R⦄, b ∈ I → a + b ∈ I → a ∈ I := Iff.rfl

/-- The subtractive closure of `I` consists of the elements `a` such that `a + b ∈ I`
for some `b ∈ I`. -/
def subtractiveClosure (I : Ideal R) : Ideal R where
  carrier := {a | ∃ b ∈ I, a + b ∈ I}
  zero_mem' := ⟨0, I.zero_mem, by simpa only [zero_add] using I.zero_mem⟩
  add_mem' := by
    rintro a c ⟨b, hb, hab⟩ ⟨d, hd, hcd⟩
    have hsum : (a + b) + (c + d) ∈ I := I.add_mem hab hcd
    exact ⟨b + d, I.add_mem hb hd, by
      simpa only [add_assoc, add_left_comm, add_comm] using hsum⟩
  smul_mem' := by
    rintro r a ⟨b, hb, hab⟩
    have hmul : r * (a + b) ∈ I := I.mul_mem_left r hab
    exact ⟨r * b, I.mul_mem_left r hb, by simpa only [smul_eq_mul, mul_add] using hmul⟩

/-- Membership in the subtractive closure of `I` is witnessed by an element `b ∈ I`
whose sum with the given element belongs to `I`. -/
@[simp] theorem mem_subtractiveClosure_iff {I : Ideal R} {a : R} :
    a ∈ I.subtractiveClosure ↔ ∃ b ∈ I, a + b ∈ I := Iff.rfl

/-- A left ideal is contained in its subtractive closure. -/
theorem le_subtractiveClosure (I : Ideal R) : I ≤ I.subtractiveClosure := by
  intro a ha
  exact mem_subtractiveClosure_iff.mpr ⟨0, I.zero_mem, by simpa only [add_zero] using ha⟩

/-- The subtractive closure of a left ideal is subtractive. -/
@[simp]
theorem isSubtractive_subtractiveClosure (I : Ideal R) : I.subtractiveClosure.IsSubtractive := by
  refine (isSubtractive_iff _).mpr ?_
  intro a b hb hab
  obtain ⟨c, hc, hbc⟩ := mem_subtractiveClosure_iff.mp hb
  obtain ⟨d, hd, habd⟩ := mem_subtractiveClosure_iff.mp hab
  have hw : b + c + d ∈ I := I.add_mem hbc hd
  have haw : (a + b + d) + c ∈ I := I.add_mem habd hc
  exact mem_subtractiveClosure_iff.mpr ⟨b + c + d, hw, by
    simpa only [add_assoc, add_left_comm, add_comm] using haw⟩

/-- The subtractive closure of `I` is contained in a subtractive left ideal `J`
if and only if `I` is contained in `J`. -/
@[simp] theorem subtractiveClosure_le_iff (I : Ideal R) {J : Ideal R} (hJ : J.IsSubtractive) :
    I.subtractiveClosure ≤ J ↔ I ≤ J := by
  refine ⟨fun h ↦ le_trans I.le_subtractiveClosure h, fun h a ha ↦ ?_⟩
  obtain ⟨b, hb, hab⟩ := mem_subtractiveClosure_iff.mp ha
  exact (isSubtractive_iff J).mp hJ (h hb) (h hab)

end Ideal
