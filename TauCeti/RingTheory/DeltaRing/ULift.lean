/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import TauCeti.RingTheory.DeltaRing.Basic

/-!
# The `δ`-structure on a universe lift

A `δ`-ring `A` in one universe gives a `δ`-ring `ULift A` in a larger one, and the canonical
isomorphism between the two is a `δ`-map in both directions.

## Main definitions

* `TauCeti.DeltaRing.instDeltaRingULift`: the `δ`-structure on `ULift A`.

## Main results

* `ULift.down_delta`: `δ` on `ULift A` is computed on the underlying element.
* `TauCeti.DeltaRing.isDeltaMap_algebraMap_uLift`, `TauCeti.DeltaRing.isDeltaMap_uLift_ringEquiv`:
  the canonical maps `A → ULift A` and `ULift A → A` are `δ`-maps.
-/

public section

universe w

namespace TauCeti.DeltaRing

variable {p : ℕ} {A : Type*} [CommRing A] [DeltaRing p A]

/-- The `δ`-structure on the universe lift of a `δ`-ring. -/
instance instDeltaRingULift : DeltaRing p (ULift.{w} A) where
  delta x := ⟨delta p x.down⟩
  delta_zero := ULift.ext delta_zero
  delta_one := ULift.ext delta_one
  delta_add x y := ULift.ext <| (delta_add x.down y.down).trans <|
    congrArg (delta p x.down + delta p y.down + ·)
      (map_addCorrection (ULift.ringEquiv : ULift.{w} A ≃+* A) x y).symm
  delta_mul x y := ULift.ext (delta_mul x.down y.down)

/-- `δ` on `ULift A` is computed on the underlying element. -/
@[simp]
theorem _root_.ULift.down_delta (x : ULift.{w} A) : (delta p x).down = delta p x.down :=
  (rfl)

/-- The canonical map `A → ULift A` is a `δ`-map. -/
theorem isDeltaMap_algebraMap_uLift : IsDeltaMap p (algebraMap A (ULift.{w} A)) :=
  ⟨fun _ ↦ ULift.ext (by simp [ULift.algebraMap_eq])⟩

/-- The canonical map `ULift A → A` is a `δ`-map. -/
theorem isDeltaMap_uLift_ringEquiv :
    IsDeltaMap p ((ULift.ringEquiv : ULift.{w} A ≃+* A) : ULift.{w} A →+* A) :=
  ⟨fun x ↦ x.down_delta⟩

end TauCeti.DeltaRing
