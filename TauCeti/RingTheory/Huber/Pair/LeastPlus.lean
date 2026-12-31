/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Pair

/-!
# Least rings of integral elements

A commutative Huber ring has a least ring of integral elements, given by plus closure
of the empty set. These pairs give the absolute terms of the affinoid comparison
for relative compactification.

* `Pair.leastPlusPair` equips the ring with this plus ring, which lies in the plus
  ring of every pair on the same ring by `Pair.leastPlusPair_le`.
  `Pair.leastPlusPair_plus` identifies the plus ring.
* `Pair.Hom.onLeastPlusPairs` lifts a continuous ring homomorphism to a morphism
  of the least plus pairs. `Pair.Hom.toRingHom_onLeastPlusPairs` recovers the ring map.
  `Pair.Hom.onLeastPlusPairs_id` and `Pair.Hom.onLeastPlusPairs_comp` give the laws.
  `Pair.Hom.ofLE_comp_onLeastPlusPairs` gives compatibility with inclusions.

## References

* Peter Scholze, *Étale cohomology of diamonds*, §18, Propositions 18.6 and 18.7.
* `TauCeti.Huber.map_plusClosure_le` and `TauCeti.Huber.plusClosure_le`.
-/

public section

namespace TauCeti.Huber.Pair

variable {A B C : Type*}
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
  {S : Pair A} {T : Pair B}

/-- The pair with the least ring of integral elements on a commutative Huber ring. -/
noncomputable def leastPlusPair (A : Type*) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsHuberRing A] : Pair A where
  plus := plusClosure ∅
  isRingOfIntegralElements := isRingOfIntegralElements_plusClosure (Set.empty_subset _)

/-- The plus ring is the plus closure of the empty set. -/
@[simp]
theorem leastPlusPair_plus (A : Type*) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsHuberRing A] :
    (leastPlusPair A).plus = plusClosure ∅ := (rfl)

/-- Every ring of integral elements contains the least one. -/
theorem leastPlusPair_le (S : Pair A) : (leastPlusPair A).plus ≤ S.plus := by
  rw [leastPlusPair_plus]
  have := S.isRingOfIntegralElements.isIntegrallyClosedIn
  exact plusClosure_le S.isRingOfIntegralElements.isOpen (Set.empty_subset _)

namespace Hom

/-- A continuous ring homomorphism induces a morphism between the least plus pairs. -/
noncomputable def onLeastPlusPairs (φ : A →+* B) (hφ : Continuous φ) :
    Hom (leastPlusPair A) (leastPlusPair B) where
  toRingHom := φ
  continuous_toRingHom := hφ
  map_mem_plus x hx := by
    rw [leastPlusPair_plus] at hx ⊢
    have h := map_plusClosure_le hφ (∅ : Set A)
    rw [Set.image_empty] at h
    exact h ⟨x, hx, rfl⟩

/-- The induced morphism has the original underlying ring map. -/
@[simp]
theorem toRingHom_onLeastPlusPairs (φ : A →+* B) (hφ : Continuous φ) :
    (onLeastPlusPairs φ hφ).toRingHom = φ := (rfl)

/-- Passing to the least plus rings preserves identity maps. -/
@[simp]
theorem onLeastPlusPairs_id (A : Type*) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsHuberRing A] :
    onLeastPlusPairs (RingHom.id A) continuous_id = Hom.id (leastPlusPair A) := by
  apply Hom.ext
  simp

/-- Passing to the least plus rings preserves composition. -/
theorem onLeastPlusPairs_comp (ψ : B →+* C) (hψ : Continuous ψ)
    (φ : A →+* B) (hφ : Continuous φ) :
    onLeastPlusPairs (ψ.comp φ) (hψ.comp hφ) =
      (onLeastPlusPairs ψ hψ).comp (onLeastPlusPairs φ hφ) := by
  apply Hom.ext
  simp

/-- The maps from the least plus rings commute with any morphism of Huber pairs. -/
@[simp]
theorem ofLE_comp_onLeastPlusPairs (f : Hom S T) :
    (ofLE (leastPlusPair_le T)).comp (onLeastPlusPairs f.toRingHom f.continuous_toRingHom) =
      f.comp (ofLE (leastPlusPair_le S)) := by
  apply Hom.ext
  simp

end Hom
end TauCeti.Huber.Pair
