/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Pair
import TauCeti.RingTheory.Huber.OpenIdeal

/-!
# Morphisms of power-bounded Huber pairs

A continuous ring homomorphism `φ : A → B` out of a Tate ring carries power-bounded elements to
power-bounded elements (`TauCeti.Huber.IsPowerBounded.map_of_isTateRing`), so it is a morphism
`(A, A°) → (B, B°)` of the Huber pairs `TauCeti.Huber.Pair.powerBounded`.

## Main definitions

* `TauCeti.Huber.Pair.toPowerBounded`: the identity on the ring as a morphism
  `(A, A⁺) → (A, A°)`.

* `TauCeti.Huber.Pair.powerBoundedHom`: a continuous ring homomorphism out of a Tate ring, as a
  morphism of the Huber pairs of power-bounded elements.
-/

public section

namespace TauCeti.Huber.Pair

section

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]

/-- The identity on `A` gives a morphism `(A, A⁺) → (A, A°)` because `A⁺ ⊆ A°`. -/
def toPowerBounded (S : Pair A) : S.Hom (powerBounded A) :=
  Hom.ofLE (by rw [powerBounded_plus]; exact S.isRingOfIntegralElements.le_powerBoundedSubring)

/-- The canonical morphism has identity underlying ring map. -/
@[simp]
theorem Hom.toRingHom_toPowerBounded (S : Pair A) :
    S.toPowerBounded.toRingHom = RingHom.id A :=
  Hom.toRingHom_ofLE _

/-- The map to the power-bounded pair is the inclusion for any proof of the plus-ring inequality. -/
theorem toPowerBounded_eq_ofLE (S : Pair A) (h : S.plus ≤ (powerBounded A).plus) :
    S.toPowerBounded = Hom.ofLE h := by
  apply Hom.ext
  rw [Hom.toRingHom_toPowerBounded, Hom.toRingHom_ofLE]

/-- The morphism from the maximal pair to itself is the identity. -/
@[simp]
theorem toPowerBounded_powerBounded :
    (powerBounded A).toPowerBounded = Hom.id (powerBounded A) := by
  apply Hom.ext
  simp

end

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]

/-- A continuous ring homomorphism `φ : A → B` out of a Tate ring preserves power-boundedness, so
it is a morphism `(A, A°) → (B, B°)` of the Huber pairs of power-bounded elements. -/
noncomputable def powerBoundedHom (φ : A →+* B) (hφ : Continuous φ) :
    (powerBounded A).Hom (powerBounded B) where
  toRingHom := φ
  continuous_toRingHom := hφ
  map_mem_plus _ ha := by
    rw [powerBounded_plus] at ha ⊢
    exact mem_powerBoundedSubring.mpr <| (mem_powerBoundedSubring.mp ha).map_of_isTateRing
      hφ.continuousAt

/-- The underlying ring homomorphism of `powerBoundedHom φ hφ` is `φ`. -/
@[simp]
theorem Hom.toRingHom_powerBoundedHom (φ : A →+* B) (hφ : Continuous φ) :
    (powerBoundedHom φ hφ).toRingHom = φ := (rfl)

/-- The canonical morphisms to the power-bounded pairs are natural out of a Tate ring. -/
theorem Hom.toPowerBounded_naturality {S : Pair A} {T : Pair B} (f : Hom S T) :
    T.toPowerBounded.comp f =
      (powerBoundedHom f.toRingHom f.continuous_toRingHom).comp S.toPowerBounded := by
  ext
  simp

end TauCeti.Huber.Pair
