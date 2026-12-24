/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Pair
import TauCeti.RingTheory.Huber.OpenIdeal

/-!
# Morphisms of power-bounded Huber pairs out of Tate rings

A continuous ring homomorphism `φ : A → B` out of a Tate ring carries power-bounded elements to
power-bounded elements (`TauCeti.Huber.IsPowerBounded.map_of_isTateRing`), so it is a morphism
`(A, A°) → (B, B°)` of the Huber pairs `TauCeti.Huber.Pair.powerBounded`.

## Main definitions

* `TauCeti.Huber.powerBoundedSubringMap`: the restriction `A° →+* B°` of a continuous ring
  homomorphism `A → B` out of a Tate ring, functorial in the homomorphism
  (`TauCeti.Huber.powerBoundedSubringMap_id`, `TauCeti.Huber.powerBoundedSubringMap_comp`).
* `TauCeti.Huber.Pair.powerBoundedHom`: a continuous ring homomorphism out of a Tate ring, as a
  morphism of the Huber pairs of power-bounded elements.
-/

public section

namespace TauCeti.Huber

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  [CommRing B] [TopologicalSpace B]

section

variable [NonarchimedeanAddGroup B] [ContinuousMul B]

/-- The restriction `A° →+* B°` of a continuous ring homomorphism `φ : A → B` out of a Tate ring to
the subrings of power-bounded elements. For isometries of ultrametric fields, which may be trivially
normed, see `RingHom.powerBoundedRestrict`. -/
noncomputable def powerBoundedSubringMap (φ : A →+* B) (hφ : Continuous φ) :
    powerBoundedSubring A →+* powerBoundedSubring B :=
  φ.restrict _ _ fun _ ha ↦ mem_powerBoundedSubring.mpr <|
    (mem_powerBoundedSubring.mp ha).map_of_isTateRing hφ.continuousAt

@[simp]
theorem coe_powerBoundedSubringMap (φ : A →+* B) (hφ : Continuous φ) (a : powerBoundedSubring A) :
    (powerBoundedSubringMap φ hφ a : B) = φ a := (rfl)

@[simp]
theorem powerBoundedSubringMap_id :
    powerBoundedSubringMap (RingHom.id A) continuous_id = RingHom.id (powerBoundedSubring A) :=
  (rfl)

/-- `powerBoundedSubringMap` respects composition. -/
theorem powerBoundedSubringMap_comp {C : Type*} [CommRing C] [TopologicalSpace C]
    [NonarchimedeanAddGroup C] [ContinuousMul C] {B : Type*} [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B] [IsTateRing B] (ψ : B →+* C) (hψ : Continuous ψ) (φ : A →+* B)
    (hφ : Continuous φ) :
    powerBoundedSubringMap (ψ.comp φ) (hψ.comp hφ) =
      (powerBoundedSubringMap ψ hψ).comp (powerBoundedSubringMap φ hφ) := (rfl)

end

namespace Pair

variable [IsTopologicalRing B] [IsHuberRing B]

/-- A continuous ring homomorphism `φ : A → B` out of a Tate ring preserves power-boundedness, so
it is a morphism `(A, A°) → (B, B°)` of the Huber pairs of power-bounded elements. -/
noncomputable def powerBoundedHom (φ : A →+* B) (hφ : Continuous φ) :
    (powerBounded A).Hom (powerBounded B) where
  toRingHom := φ
  continuous_toRingHom := hφ
  map_mem_plus a ha := by
    rw [powerBounded_plus] at ha ⊢
    exact (powerBoundedSubringMap φ hφ ⟨a, ha⟩).property

/-- The underlying ring homomorphism of `powerBoundedHom φ hφ` is `φ`. -/
@[simp]
theorem Hom.toRingHom_powerBoundedHom (φ : A →+* B) (hφ : Continuous φ) :
    (powerBoundedHom φ hφ).toRingHom = φ := (rfl)

end Pair

end TauCeti.Huber
