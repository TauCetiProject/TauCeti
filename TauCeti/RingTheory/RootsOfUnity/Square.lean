/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.Tactic.LinearCombination

/-!
# Square roots of unity

In an integral domain `R` with `2 ≠ 0`, the square roots of unity are exactly `1` and `-1`, and
they are distinct. So the cast `ℤˣ → Rˣ` is an isomorphism `ℤˣ ≃* μ₂(R)` sending `-1` to `-1`,
and `-1` is a primitive square root of unity, so that `R` has enough square roots of unity.

This identification lets a symbol with values in `μ₂(R)`, such as a degree-two norm-residue
symbol, be read as a sign in `ℤˣ`, the target of the Hilbert symbol.

## Main definitions

* `TauCeti.intUnitsMulEquivRootsOfUnityTwo R`: the isomorphism `ℤˣ ≃* rootsOfUnity 2 R`.

## Main results

* `TauCeti.coe_intUnitsMulEquivRootsOfUnityTwo_apply`: it is the cast `ℤ → R` on values.
* `TauCeti.instHasEnoughRootsOfUnityTwo`: an integral domain with `2 ≠ 0` has enough square
  roots of unity.
-/

public section

noncomputable section

namespace TauCeti

variable (R : Type*) [CommRing R] [IsDomain R] [NeZero (2 : R)]

/-- The cast `ℤˣ → Rˣ`, which takes values in the square roots of unity. -/
private def intUnitsToRootsOfUnityTwo : ℤˣ →* rootsOfUnity 2 R :=
  (Units.map (Int.castRingHom R).toMonoidHom).codRestrict _ fun s ↦ by
    rw [mem_rootsOfUnity, ← map_pow, Int.units_sq, map_one]

private theorem bijective_intUnitsToRootsOfUnityTwo :
    Function.Bijective (intUnitsToRootsOfUnityTwo R) := by
  have hne : (-1 : R) ≠ 1 := fun h ↦ NeZero.ne (2 : R) (by linear_combination -h)
  refine ⟨fun s t hst ↦ ?_, fun η ↦ ?_⟩
  · have h : ((s : ℤ) : R) = ((t : ℤ) : R) :=
      congrArg (fun η : rootsOfUnity 2 R ↦ ((η : Rˣ) : R)) hst
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
    · rfl
    · exact absurd (by simpa using h.symm) hne
    · exact absurd (by simpa using h) hne
    · rfl
  · have hη : ((η : Rˣ) : R) * ((η : Rˣ) : R) = 1 := by
      rw [← Units.val_mul, ← sq, (mem_rootsOfUnity 2 _).1 η.property, Units.val_one]
    rcases mul_self_eq_one_iff.1 hη with h | h
    · exact ⟨1, Subtype.ext (Units.ext (by simp [intUnitsToRootsOfUnityTwo, h]))⟩
    · exact ⟨-1, Subtype.ext (Units.ext (by simp [intUnitsToRootsOfUnityTwo, h]))⟩

/-- In an integral domain with `2 ≠ 0`, the cast `ℤˣ → Rˣ` is an isomorphism onto the square roots
of unity `μ₂(R) = {1, -1}`. -/
def intUnitsMulEquivRootsOfUnityTwo : ℤˣ ≃* rootsOfUnity 2 R :=
  .ofBijective _ (bijective_intUnitsToRootsOfUnityTwo R)

/-- The isomorphism `ℤˣ ≃* μ₂(R)` is the cast `ℤ → R` on values. -/
@[simp]
theorem coe_intUnitsMulEquivRootsOfUnityTwo_apply (s : ℤˣ) :
    ((intUnitsMulEquivRootsOfUnityTwo R s : Rˣ) : R) = ((s : ℤ) : R) :=
  (rfl)

/-- An integral domain with `2 ≠ 0` has enough square roots of unity: `-1` is a primitive square
root of unity, and the square roots of unity form a cyclic group. -/
instance instHasEnoughRootsOfUnityTwo : HasEnoughRootsOfUnity R 2 where
  prim := ⟨-1, IsPrimitiveRoot.neg_one (ringChar R) fun h ↦ NeZero.ne (2 : R) (by
    simpa [h] using ringChar.Nat.cast_ringChar (R := R))⟩
  cyc := inferInstance

end TauCeti
