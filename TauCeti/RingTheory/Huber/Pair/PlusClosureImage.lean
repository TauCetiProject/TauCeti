/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Pair.Reduction
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

/-!
# Plus closure of the image of a ring of integral elements

For a morphism of Huber pairs, the relative compactification uses the plus closure of
the image of the source plus ring.

* `TauCeti.Huber.Pair.Hom.mem_plusClosure_image_iff_of_isAbsolutelyIntegrallyClosed`:
  if the source ring is absolutely integrally closed and the target canonical reduction
  is a domain, this closure is the sum of the image and the topologically nilpotent elements.
* `TauCeti.Huber.Pair.Hom.mem_plusClosure_image_iff_of_isAlgClosed` gives this formula for
  ultrametric normed fields with algebraically closed source.

## References

* P. Scholze, *Étale cohomology of diamonds*, proof of Proposition 18.7, p. 105.
-/

public section

namespace TauCeti.Huber.Pair.Hom

/-- For a morphism of Huber pairs with absolutely integrally closed source ring and domain
as target canonical reduction, an element belongs to the plus closure of the image of the
source plus ring exactly when it differs from an image element by a topologically
nilpotent element. -/
-- This expands membership to an existential statement, so it is not a simp lemma.
theorem mem_plusClosure_image_iff_of_isAbsolutelyIntegrallyClosed
    {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
    [IsAbsolutelyIntegrallyClosed A] [IsDomain (CanonicalReduction B)]
    {S : Pair A} {T : Pair B} (f : Hom S T) {x : B} :
    x ∈ plusClosure (f.toRingHom '' (S.plus : Set A)) ↔
      ∃ a ∈ S.plus, IsTopologicallyNilpotent (x - f.toRingHom a) := by
  -- Keep the reduced map and the corresponding plus ring local to this membership test.
  constructor
  · intro hx
    have := S.isRingOfIntegralElements.isIntegrallyClosedIn
    let e := IsIntegralClosure.equiv S.plus (integralClosure S.plus A) A S.plus
    have : IsAbsolutelyIntegrallyClosed S.plus :=
      IsAbsolutelyIntegrallyClosed.of_surjective e.toRingHom e.surjective
    let g := f.toRingHom.restrict S.plus (powerBoundedSubring B) fun a ha ↦
      T.isRingOfIntegralElements.le_powerBoundedSubring (f.map_mem_plus a ha)
    let r : S.plus →+* CanonicalReduction B :=
      (Ideal.Quotient.mk (topologicallyNilpotentIdeal B)).comp g
    have : IsAbsolutelyIntegrallyClosed r.range :=
      IsAbsolutelyIntegrallyClosed.of_surjective r.rangeRestrict r.rangeRestrict_surjective
    have : FaithfulSMul r.range (CanonicalReduction B) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr r.range.subtype_injective
    let R := (ringOfIntegralElementsOrderIso B).symm
      ⟨r.range, IsAbsolutelyIntegrallyClosed.isIntegrallyClosedIn⟩
    have := R.property.isIntegrallyClosedIn
    have hle : plusClosure (f.toRingHom '' (S.plus : Set A)) ≤ R.val := by
      apply plusClosure_le R.property.isOpen
      rintro _ ⟨a, ha, rfl⟩
      exact (mem_ringOfIntegralElementsOrderIso_symm_iff _).mpr
        ⟨(g ⟨a, ha⟩).property, ⟨⟨a, ha⟩, rfl⟩⟩
    obtain ⟨hb, a, ha⟩ := (mem_ringOfIntegralElementsOrderIso_symm_iff _).mp (hle hx)
    refine ⟨a, a.property, ?_⟩
    have hd : (⟨x, hb⟩ : powerBoundedSubring B) - g a ∈ topologicallyNilpotentIdeal B :=
      Ideal.Quotient.eq.mp ha.symm
    have hn := mem_topologicallyNilpotentIdeal.mp hd
    rw [← Subring.subtype_apply, map_sub] at hn
    simpa only [Subring.subtype_apply, g, RingHom.coe_restrict_apply] using hn
  · rintro ⟨a, ha, h⟩
    simpa only [sub_add_cancel] using (plusClosure (f.toRingHom '' (S.plus : Set A))).add_mem
      (mem_plusClosure_of_isTopologicallyNilpotent _ h) (subset_plusClosure _ ⟨a, ha, rfl⟩)

attribute [local instance] IsHuberRing.of_normedField in
/-- For a morphism of ultrametric normed field pairs with algebraically closed source,
the relative plus ring is the sum of the image of the source plus ring and the
topologically nilpotent elements of the target. -/
-- This expands membership to an existential statement, so it is not a simp lemma.
theorem mem_plusClosure_image_iff_of_isAlgClosed
    {K : Type*} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K]
    {L : Type*} [NormedField L] [IsUltrametricDist L]
    {S : Pair K} {T : Pair L} (f : Hom S T) {x : L} :
    x ∈ plusClosure (f.toRingHom '' (S.plus : Set K)) ↔
      ∃ a ∈ S.plus, IsTopologicallyNilpotent (x - f.toRingHom a) := by
  have : IsDomain (CanonicalReduction L) :=
    MulEquiv.isDomain _ canonicalReductionRingEquivResidueField.toMulEquiv
  exact f.mem_plusClosure_image_iff_of_isAbsolutelyIntegrallyClosed

end TauCeti.Huber.Pair.Hom
