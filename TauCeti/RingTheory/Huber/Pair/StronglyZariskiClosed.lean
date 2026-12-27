/-
Copyright (c) 2026 Han Jiadong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Han Jiadong
-/
module

public import TauCeti.RingTheory.Huber.Pair

/-!
# Strongly Zariski closed morphisms of Huber pairs

A morphism of Huber pairs `f : (A, A⁺) → (B, B⁺)` is strongly Zariski closed if `A → B` is
surjective and `B⁺` is the integral closure of the image of `A⁺`. This is the algebraic condition
behind strongly Zariski closed immersions of affinoid perfectoid spaces. It asks for no
completeness and no openness of the ring map.

`Pair.Hom.IsStronglyZariskiClosed` records the two conditions. The identity and the canonical map
to a quotient pair are strongly Zariski closed, and these morphisms compose. The file
`TauCeti.RingTheory.Huber.QuotientMapping` compares them with quotient mappings, which ask in
addition that the ring map is open.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, Definition 5.7.
-/

public section

namespace TauCeti.Huber.Pair.Hom

variable {A B C : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsHuberRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
  {S : Pair A} {T : Pair B} {U : Pair C}

/-- A morphism of Huber pairs is strongly Zariski closed if its ring map is surjective and the
target plus ring is the integral closure of the image of the source plus ring. -/
structure IsStronglyZariskiClosed (f : Hom S T) : Prop where
  /-- The underlying ring map is surjective. -/
  surjective : Function.Surjective f.toRingHom
  /-- The target plus ring is the integral closure of the image of the source plus ring. -/
  plus_eq : T.plus = (integralClosure (S.plus.map f.toRingHom) B).toSubring

/-- For a strongly Zariski closed morphism, membership in the target plus ring is integrality over
the image of the source plus ring. -/
theorem IsStronglyZariskiClosed.mem_plus_iff {f : Hom S T} (hf : IsStronglyZariskiClosed f)
    {b : B} : b ∈ T.plus ↔ IsIntegral (S.plus.map f.toRingHom) b := by
  rw [hf.plus_eq, Subalgebra.mem_toSubring, mem_integralClosure_iff]

/-- A surjective morphism of Huber pairs is strongly Zariski closed if every element of the target
plus ring is integral over the image of the source plus ring. -/
theorem isStronglyZariskiClosed_iff_surjective_and_isIntegral (f : Hom S T) :
    IsStronglyZariskiClosed f ↔ Function.Surjective f.toRingHom ∧
      ∀ b ∈ T.plus, IsIntegral (S.plus.map f.toRingHom) b :=
  ⟨fun hf ↦ ⟨hf.surjective, fun _ hb ↦ hf.mem_plus_iff.mp hb⟩, fun ⟨hsurj, hint⟩ ↦
    ⟨hsurj, le_antisymm (fun b hb ↦ hint b hb) fun _ hb ↦ f.mem_plus_of_isIntegral hb⟩⟩

/-- Strongly Zariski closed morphisms of Huber pairs compose. -/
theorem IsStronglyZariskiClosed.comp {f : Hom S T} {g : Hom T U}
    (hg : IsStronglyZariskiClosed g) (hf : IsStronglyZariskiClosed f) :
    IsStronglyZariskiClosed (g.comp f) := by
  refine (isStronglyZariskiClosed_iff_surjective_and_isIntegral _).mpr ⟨?_, fun c hc ↦ ?_⟩
  · simpa only [toRingHom_comp, RingHom.coe_comp] using hg.surjective.comp hf.surjective
  · exact isIntegral_plus_map_comp (fun _ hb ↦ hf.mem_plus_iff.mp hb) (hg.mem_plus_iff.mp hc)

/-- The identity of a Huber pair is strongly Zariski closed. -/
@[simp]
theorem isStronglyZariskiClosed_id (S : Pair A) : IsStronglyZariskiClosed (id S) := by
  refine (isStronglyZariskiClosed_iff_surjective_and_isIntegral _).mpr ⟨?_, fun a ha ↦ ?_⟩
  · simpa only [toRingHom_id, RingHom.coe_id] using Function.surjective_id
  · rw [toRingHom_id, Subring.map_id]
    exact isIntegral_algebraMap (R := S.plus) (x := ⟨a, ha⟩)

/-- The canonical map to a quotient Huber pair is strongly Zariski closed, for every ideal. -/
@[simp]
theorem isStronglyZariskiClosed_quotientHom (S : Pair A) (J : Ideal A) :
    IsStronglyZariskiClosed (Pair.quotientHom S J) := by
  constructor
  · rw [toRingHom_quotientHom]
    exact Ideal.Quotient.mk_surjective
  · rw [toRingHom_quotientHom, Pair.quotient_plus]

end TauCeti.Huber.Pair.Hom
