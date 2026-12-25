/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Log.PrelogPrism
public import TauCeti.RingTheory.Prismatic.ULift
import TauCeti.Algebra.Algebra.ULift

/-!
# The universe lift of a prelog prism

A prelog prism `(T, I, P)` gives the prelog prism `(ULift T, I (ULift T), ULift P)`, whose ring and
monoid lie in larger universes. This allows a mapping property that is known for prelog prisms in
large universes to be used for prelog prisms in smaller ones.

## Main definitions

* `TauCeti.PrelogPrism.ulift`: the universe lift of a prelog prism.
* `TauCeti.PrelogPrism.toULift`, `TauCeti.PrelogPrism.ofULift`: the maps of prelog prisms between a
  prelog prism and its universe lift.

## Main results

* `TauCeti.PrelogPrism.ofULift_comp_toULift`, `TauCeti.PrelogPrism.toULift_comp_ofULift`: the two
  maps are inverse to each other. `TauCeti.PrelogPrism.ofULift_comp_toULift_comp` is the first of
  these after a morphism of `δ_log`-rings to the prelog prism.
-/

public section

universe w w'

namespace TauCeti.PrelogPrism

open DeltaRing

variable {p : ℕ} [Fact p.Prime] {T P : Type*} [CommRing T] [DeltaRing p T] [Monoid P] {κ : P →* T}

/-- The universe lift of a prelog prism `(T, I, P)`: the prism `(ULift T, I (ULift T))` with the
prelog structure `ULift P → P → T → ULift T` and the composite `δ_log`. -/
def ulift (S : PrelogPrism p κ) :
    PrelogPrism p (((algebraMap T (ULift.{w} T) : T →+* ULift.{w} T) : T →* ULift.{w} T).comp
      (κ.comp ((MulEquiv.ulift : ULift.{w'} P ≃* P) : ULift.{w'} P →* P))) where
  toDeltaLogStructure :=
    (S.toDeltaLogStructure.comap ((MulEquiv.ulift : ULift.{w'} P ≃* P) : ULift.{w'} P →* P)).map
      (algebraMap T (ULift.{w} T)) isDeltaMap_algebraMap_uLift.map_delta
  toPrism := S.toPrism.ulift

/-- The prism underlying the universe lift of a prelog prism is the universe lift of the underlying
prism. -/
@[simp]
theorem toPrism_ulift (S : PrelogPrism p κ) :
    (ulift.{w, w'} S).toPrism = Prism.ulift.{w} S.toPrism :=
  (rfl)

/-- The `δ_log`-structure of the universe lift of a prelog prism `(T, I, P)` is the base change
along `T → ULift T` of the restriction along `ULift P → P`. -/
@[simp]
theorem toDeltaLogStructure_ulift (S : PrelogPrism p κ) :
    (ulift.{w, w'} S).toDeltaLogStructure =
      (S.toDeltaLogStructure.comap ((MulEquiv.ulift : ULift.{w'} P ≃* P) : ULift.{w'} P →* P)).map
        (algebraMap T (ULift.{w} T)) isDeltaMap_algebraMap_uLift.map_delta :=
  (rfl)

/-- The map of prelog prisms from a prelog prism to its universe lift. -/
def toULift (S : PrelogPrism p κ) : Hom S (ulift.{w, w'} S) where
  toHom := (DeltaLogStructure.toMap _ (algebraMap T (ULift.{w} T))
    isDeltaMap_algebraMap_uLift.map_delta).comp
      (DeltaLogStructure.comapLift (DeltaLogStructure.Hom.id S.toDeltaLogStructure)
        ((MulEquiv.ulift : ULift.{w'} P ≃* P).symm : P →* ULift.{w'} P) (by ext; simp))
  map_ideal_le := by simp

@[simp]
theorem toULift_ringHom (S : PrelogPrism p κ) :
    (toULift.{w, w'} S).ringHom = algebraMap T (ULift.{w} T) :=
  (DeltaLogStructure.Hom.comp_ringHom _ _).trans (by simp)

@[simp]
theorem toULift_monoidHom (S : PrelogPrism p κ) :
    (toULift.{w, w'} S).monoidHom = (MulEquiv.ulift : ULift.{w'} P ≃* P).symm :=
  (DeltaLogStructure.Hom.comp_monoidHom _ _).trans (by simp)

/-- The map of prelog prisms from the universe lift of a prelog prism to the prelog prism. -/
def ofULift (S : PrelogPrism p κ) : Hom (ulift.{w, w'} S) S where
  toHom := DeltaLogStructure.mapLift isDeltaMap_algebraMap_uLift.map_delta
    (S.toDeltaLogStructure.ofComap ((MulEquiv.ulift : ULift.{w'} P ≃* P) : ULift.{w'} P →* P))
    (ULift.ringEquiv : ULift.{w} T ≃+* T) isDeltaMap_uLift_ringEquiv.map_delta (by simp)
  map_ideal_le := by
    rw [DeltaLogStructure.mapLift_ringHom, toPrism_ulift, Prism.ulift_ideal, Ideal.map_map,
      ULift.ringEquiv_comp_algebraMap, Algebra.algebraMap_self, Ideal.map_id]

@[simp]
theorem ofULift_ringHom (S : PrelogPrism p κ) :
    (ofULift.{w, w'} S).ringHom = (ULift.ringEquiv : ULift.{w} T ≃+* T) :=
  DeltaLogStructure.mapLift_ringHom _ _ _ _ _

@[simp]
theorem ofULift_monoidHom (S : PrelogPrism p κ) :
    (ofULift.{w, w'} S).monoidHom = (MulEquiv.ulift : ULift.{w'} P ≃* P) :=
  (DeltaLogStructure.mapLift_monoidHom _ _ _ _ _).trans (DeltaLogStructure.ofComap_monoidHom _ _)

/-- A prelog prism maps to its universe lift and back by the identity. -/
@[simp]
theorem ofULift_comp_toULift (S : PrelogPrism p κ) :
    (ofULift.{w, w'} S).comp (toULift.{w, w'} S) = Hom.id S :=
  Hom.ext (by simp) (by ext; simp)

/-- A morphism of `δ_log`-rings to a prelog prism, composed with the maps to the universe lift and
back, is unchanged. -/
@[simp]
theorem ofULift_comp_toULift_comp {A M : Type*} [CommRing A] [DeltaRing p A] [Monoid M]
    {α : M →* A} {D : DeltaLogStructure p α} (S : PrelogPrism p κ)
    (F : D.Hom S.toDeltaLogStructure) :
    (ofULift.{w, w'} S).toHom.comp ((toULift.{w, w'} S).toHom.comp F) = F := by
  rw [← DeltaLogStructure.Hom.comp_assoc, ← Hom.comp_toHom, ofULift_comp_toULift, Hom.id_toHom,
    DeltaLogStructure.Hom.id_comp]

/-- The universe lift of a prelog prism maps to the prelog prism and back by the identity. -/
@[simp]
theorem toULift_comp_ofULift (S : PrelogPrism p κ) :
    (toULift.{w, w'} S).comp (ofULift.{w, w'} S) = Hom.id (ulift.{w, w'} S) :=
  Hom.ext (by simp) (by ext; simp)

end TauCeti.PrelogPrism
