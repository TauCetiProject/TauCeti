/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Pair.LeastPlus
public import TauCeti.RingTheory.Huber.Pair.RelativePlus
public import TauCeti.RingTheory.Huber.TensorProduct.Pushout

/-!
# The relative plus pushout

For a morphism of commutative Huber pairs the relative plus pair gives the pushout
of the least plus pair of the target and the source over the least plus pair of the
source. This is the ring comparison for relative compactification on affinoids.

* `Pair.Hom.existsUnique_desc_relativePlus` gives unique descent into any Huber pair,
  without completeness or separation assumptions.
* `Pair.Hom.isCompletedPushout_relativePlus` gives the completed pushout when the two
  rings are in the same universe.

## References

* Peter Scholze, *Étale cohomology of diamonds*, §18, Propositions 18.6 and 18.7.
* `TauCeti.Huber.Pair.Hom.relativePlus` and `TauCeti.Huber.IsCompletedPushout.of_existsUnique_desc`.
-/

public section

namespace TauCeti.Huber.Pair.Hom

/-- Compatible maps from the target with its least plus ring and the source into
any Huber pair extend uniquely to the relative plus pair. -/
theorem existsUnique_desc_relativePlus {A B D : Type*}
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
    [CommRing D] [TopologicalSpace D] [IsTopologicalRing D] [IsHuberRing D]
    {S : Pair A} {T : Pair B} (f : Hom S T) (V : Pair D)
    (a : Hom (leastPlusPair B) V) (b : Hom S V)
    (hab : a.comp (onLeastPlusPairs f.toRingHom f.continuous_toRingHom) =
      b.comp (ofLE (leastPlusPair_le S))) :
    ∃! k : Hom f.relativePlus V,
      k.comp (ofLE (leastPlusPair_le f.relativePlus)) = a ∧
      k.comp f.toRelativePlus = b := by
  have he : a.toRingHom.comp f.toRingHom = b.toRingHom := by
    simpa using congrArg Hom.toRingHom hab
  have hplus : f.relativePlus.plus ≤ V.plus.comap a.toRingHom := by
    rw [relativePlus_plus]
    have := V.isRingOfIntegralElements.isIntegrallyClosedIn
    have h := map_plusClosure_le a.continuous_toRingHom (f.toRingHom '' S.plus)
    rw [← Set.image_comp, ← RingHom.coe_comp, he] at h
    exact Subring.map_le_iff_le_comap.mp (h.trans
      (plusClosure_le V.isRingOfIntegralElements.isOpen (Set.image_subset_iff.mpr b.map_mem_plus)))
  refine ⟨⟨a.toRingHom, a.continuous_toRingHom, fun _ hx ↦ hplus hx⟩, ⟨?_, ?_⟩, ?_⟩
  · apply Hom.ext
    rw [toRingHom_comp, toRingHom_ofLE, RingHom.comp_id]
  · apply Hom.ext
    rw [toRingHom_comp, toRingHom_toRelativePlus]
    exact he
  · intro k hk
    apply Hom.ext
    simpa using congrArg Hom.toRingHom hk.1

universe u

/-- For a morphism of Huber pairs in one universe, the relative plus pair gives the
completed pushout along the inclusion of the least plus ring of the source. -/
theorem isCompletedPushout_relativePlus {A B : Type u}
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
    {S : Pair A} {T : Pair B} (f : Hom S T) :
    IsCompletedPushout (onLeastPlusPairs f.toRingHom f.continuous_toRingHom)
      (ofLE (leastPlusPair_le S))
      (ofLE (leastPlusPair_le f.relativePlus)) f.toRelativePlus := by
  apply IsCompletedPushout.of_existsUnique_desc
  · apply Hom.ext
    simp
  intro D _ _ _ _ _ _ _ V a b hab
  exact f.existsUnique_desc_relativePlus V a b hab

end TauCeti.Huber.Pair.Hom
