/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import TauCeti.RingTheory.Huber.TensorProduct.Pushout

/-!
# Pushouts in the category of complete Hausdorff Huber pairs

The completed tensor product along two adic maps is a pushout in
`TauCeti.CompleteSeparatedHuberPairCat`. This lets one paste such squares using
`CategoryTheory.IsPushout` and compare them with other pushouts, including those
constructed without a choice of algebra structures.

The comparison with `TauCeti.Huber.IsCompletedPushout` uses the counit of
`TauCeti.HuberPairCat.completionAdjunction`. It applies to arbitrary squares of complete
Hausdorff pairs. More generally, in any completed pushout the universal property determines
the ring of integral elements as the smallest one containing the images of the two plus
rings, even before completion.
For spans of adic maps, the coprojections are adic and their images generate a dense
subring in every pushout.

## References

* R. Huber, *A generalization of formal schemes and rigid analytic varieties*,
  §3, proofs of Proposition 3.7 and Lemma 3.9(i).
* T. Wedhorn, *Adic Spaces*, Remark 7.15(2), for the least ring of integral elements.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti

open Huber HuberPairCat

/-- In a completed pushout the vertex plus ring is the least ring of integral elements
containing the images of the two factor plus rings. No pair needs to be complete or separated. -/
theorem Huber.IsCompletedPushout.plus_eq_plusClosure {A B C D : Type u}
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
    [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
    [CommRing D] [TopologicalSpace D] [IsTopologicalRing D] [IsHuberRing D]
    {S : Pair A} {T : Pair B} {U : Pair C} {W : Pair D}
    {f : S.Hom T} {g : S.Hom U} {i : T.Hom W} {j : U.Hom W}
    (h : IsCompletedPushout f g i j) :
    W.plus = plusClosure (i.toRingHom '' T.plus ∪ j.toRingHom '' U.plus) := by
  let X := i.toRingHom '' T.plus ∪ j.toRingHom '' U.plus
  have hX : X ⊆ W.plus := Set.union_subset
    (Set.image_subset_iff.mpr i.map_mem_plus) (Set.image_subset_iff.mpr j.map_mem_plus)
  -- Shrink the plus ring without changing the underlying topological ring.
  let V : Pair D := ⟨plusClosure X, isRingOfIntegralElements_plusClosure
    (hX.trans W.isRingOfIntegralElements.le_powerBoundedSubring)⟩
  have hle : V.plus ≤ W.plus :=
    i.plusClosure_image_union_le (Set.image_subset_iff.mpr j.map_mem_plus)
  let a : T.Hom V := ⟨_, i.continuous_toRingHom,
    fun b hb ↦ subset_plusClosure X (.inl ⟨b, hb, rfl⟩)⟩
  let b : U.Hom V := ⟨_, j.continuous_toRingHom,
    fun c hc ↦ subset_plusClosure X (.inr ⟨c, hc, rfl⟩)⟩
  have hab : a.comp f = b.comp g := by
    apply Pair.Hom.ext
    simpa only [Pair.Hom.toRingHom_comp, a, b] using congrArg Pair.Hom.toRingHom h.condition
  -- Test against the completion of the smaller pair. Uniqueness fixes the underlying map.
  let _ := IsTopologicalAddGroup.rightUniformSpace D
  let _ : IsUniformAddGroup D := isUniformAddGroup_of_addCommGroup
  let d := h.desc (V.completionHom.comp a) (V.completionHom.comp b)
    (by rw [Pair.Hom.comp_assoc, hab, Pair.Hom.comp_assoc])
  have hle' : V.completion.plus ≤ W.completion.plus := by
    rw [Pair.completion_plus, Pair.completion_plus, completionPlus_def, completionPlus_def]
    exact Subring.topologicalClosure_mono (Set.image_mono hle)
  let k : V.completion.Hom W.completion := ⟨RingHom.id _, continuous_id, fun _ hx ↦ hle' hx⟩
  have hd : k.comp d = W.completionHom := by
    apply h.hom_ext <;> simp only [Pair.Hom.comp_assoc, d, h.desc_comp_left,
      h.desc_comp_right] <;> apply Pair.Hom.ext <;> simp [k, a, b]
  refine le_antisymm (fun x hx ↦ ?_) hle
  have he : d.toRingHom = UniformSpace.Completion.coeRingHom := by
    simpa [k] using congrArg Pair.Hom.toRingHom hd
  have hmem := d.map_mem_plus x hx
  rw [he, Pair.completion_plus, completionPlus_def] at hmem
  exact (UniformSpace.Completion.preimage_closure_image_coe
    (G := V.plus.toAddSubgroup) V.isRingOfIntegralElements.isOpen).subset hmem

variable {A B C D : CompleteSeparatedHuberPairCat.{u}}
  {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}

/-- A square of complete Hausdorff pairs is a pushout precisely when its underlying
square of Huber pairs is a completed pushout. Neither direction requires adic maps. -/
theorem CompleteSeparatedHuberPairCat.isPushout_iff_isCompletedPushout :
    IsPushout f g i j ↔ IsCompletedPushout f.hom.hom g.hom.hom i.hom.hom j.hom.hom := by
  let F := isCompleteSeparated.ι ⋙ completion.{u}
  have : F.IsEquivalence :=
    Functor.isEquivalence_of_iso (asIso completionAdjunction.counit).symm
  rw [isCompletedPushout_iff]
  simp only [ofHom_hom]
  constructor
  · intro h
    exact ⟨isCompleteSeparated.ι.congr_map h.w, (h.map F).isColimit'⟩
  · rintro ⟨w, hc⟩
    have hw : f ≫ i = g ≫ j := isCompleteSeparated.ι.map_injective w
    exact (IsPushout.map_iff F hw).mp ⟨F.map_commSq ⟨hw⟩, hc⟩

/-- The completed tensor product, with the two canonical coprojections, is a pushout
in the category of complete Hausdorff Huber pairs. The test maps can be non-adic. -/
theorem Huber.Pair.completedTensor.isPushout [Algebra A.obj B.obj] [Algebra A.obj C.obj]
    [IsAdicHom (algebraMap A.obj B.obj)] [IsAdicHom (algebraMap A.obj C.obj)]
    (f : A ⟶ B) (g : A ⟶ C) (hf : f.hom.hom.toRingHom = algebraMap A.obj B.obj)
    (hg : g.hom.hom.toRingHom = algebraMap A.obj C.obj) :
    IsPushout f g
      (ObjectProperty.homMk (Y := CompleteSeparatedHuberPairCat.of
        (B.obj.pair.completedTensor A.obj C.obj.pair))
        (ofHom (inl A.obj B.obj.pair C.obj.pair)))
      (ObjectProperty.homMk (ofHom (inr A.obj B.obj.pair C.obj.pair))) := by
  rw [CompleteSeparatedHuberPairCat.isPushout_iff_isCompletedPushout]
  exact isCompletedPushout f.hom.hom g.hom.hom hf hg

/-- Pushouts of spans of adic morphisms exist among complete Hausdorff Huber pairs. -/
theorem CompleteSeparatedHuberPairCat.hasPushout_of_isAdicHom (f : A ⟶ B) (g : A ⟶ C)
    [IsAdicHom f.hom.hom.toRingHom] [IsAdicHom g.hom.hom.toRingHom] :
    HasPushout f g := by
  let := f.hom.hom.toRingHom.toAlgebra
  let := g.hom.hom.toRingHom.toAlgebra
  exact (Pair.completedTensor.isPushout f g (RingHom.algebraMap_toAlgebra _)
    (RingHom.algebraMap_toAlgebra _)).hasPushout

open CompleteSeparatedHuberPairCat

/-- The plus ring of a pushout is generated, as a ring of integral elements, by the
two factor plus rings. This holds even when the span is not adic. -/
theorem _root_.CategoryTheory.IsPushout.plus_eq_plusClosure (h : IsPushout f g i j) :
    D.obj.pair.plus = plusClosure (i.hom.hom.toRingHom '' B.obj.pair.plus ∪
      j.hom.hom.toRingHom '' C.obj.pair.plus) :=
  (isPushout_iff_isCompletedPushout.mp h).plus_eq_plusClosure

section Adic

variable [IsAdicHom f.hom.hom.toRingHom] [IsAdicHom g.hom.hom.toRingHom]

-- Transport both properties of the concrete model along the same comparison isomorphism.
private theorem isAdicHom_inl_and_dense (h : IsPushout f g i j) :
    IsAdicHom i.hom.hom.toRingHom ∧
      Dense (Subring.closure (Set.range i.hom.hom.toRingHom ∪
        Set.range j.hom.hom.toRingHom) : Set D.obj) := by
  obtain ⟨R, _, _, _, _, _, _, _, V, l, r, hp, hl, -, hd⟩ :=
    exists_isCompletedPushout f.hom.hom g.hom.hom
  let a : B ⟶ CompleteSeparatedHuberPairCat.of V := ObjectProperty.homMk (ofHom l)
  let b : C ⟶ CompleteSeparatedHuberPairCat.of V := ObjectProperty.homMk (ofHom r)
  have hs : IsPushout f g a b := by
    rw [isPushout_iff_isCompletedPushout]
    simpa only [a, b, ObjectProperty.homMk_hom, hom_ofHom] using hp
  let e := hs.isoIsPushout B C h
  have hi : a ≫ e.hom = i := hs.inl_isoIsPushout_hom B C h
  have hj : b ≫ e.hom = j := hs.inr_isoIsPushout_hom B C h
  -- Forget the plus rings and then the ring structures to get the underlying homeomorphism.
  have he : IsOpenQuotientMap e.hom.hom.hom.toRingHom :=
    (TopCat.homeoOfIso ((toTopCommRingCat ⋙ forget₂ TopCommRingCat TopCat).mapIso
      (isCompleteSeparated.ι.mapIso e))).isOpenQuotientMap
  rw [← hi, ← hj]
  simp only [ObjectProperty.FullSubcategory.comp_hom, hom_comp, Pair.Hom.toRingHom_comp,
    a, b, ObjectProperty.homMk_hom, hom_ofHom]
  refine ⟨(IsAdicHom.of_isOpenQuotientMap he).comp hl, ?_⟩
  have hd' := he.surjective.denseRange.dense_image he.continuous hd
  simpa only [← Subring.coe_map, RingHom.map_closure, Set.image_union, ← Set.range_comp,
    RingHom.coe_comp] using hd'

/-- The left coprojection of any pushout of two adic morphisms is adic.
Apply this to the flipped square for the right coprojection. -/
theorem _root_.CategoryTheory.IsPushout.isAdicHom_inl (h : IsPushout f g i j) :
    IsAdicHom i.hom.hom.toRingHom :=
  (isAdicHom_inl_and_dense h).1

/-- The images of the two factors generate a dense subring in any pushout of an adic span. -/
theorem _root_.CategoryTheory.IsPushout.dense_closure_range_union (h : IsPushout f g i j) :
    Dense (Subring.closure (Set.range i.hom.hom.toRingHom ∪
      Set.range j.hom.hom.toRingHom) : Set D.obj) :=
  (isAdicHom_inl_and_dense h).2

end Adic

end TauCeti
