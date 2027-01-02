/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.TensorProduct.Pair
public import TauCeti.CategoryTheory.Adjunction.PushoutCocone
public import TauCeti.RingTheory.Huber.Completion.Category

/-!
# Completed pushouts of Huber pairs

A completed pushout represents compatible morphisms into complete Hausdorff Huber pairs.
The outgoing morphisms need only be continuous and preserve integral elements; they need not
be adic. This diagram-level interface lets one use the completed tensor product without
choosing algebra structures on the two factors.

`IsCompletedPushout` says that the completion (`TauCeti.HuberPairCat.completion`, the reflector
onto complete Hausdorff Huber pairs) of the square is a pushout. Through the completion adjunction
this is the universal property above (`IsCompletedPushout.existsUnique_desc`,
`IsCompletedPushout.of_existsUnique_desc`), and `exists_isCompletedPushout` constructs
such a square along any two adic morphisms. The construction uses the existing completed
tensor pair, with adic coprojections and dense algebraic tensors. No uniformisation or
sheafiness assumption is involved. The input rings need not themselves be complete.

## Main definitions and results

* `TauCeti.Huber.IsCompletedPushout`: the completion of the square is a pushout.
  `TauCeti.Huber.IsCompletedPushout.flip` interchanges the two factors.
* `TauCeti.Huber.IsCompletedPushout.existsUnique_desc` and
  `TauCeti.Huber.IsCompletedPushout.of_existsUnique_desc`: the universal property against complete
  Hausdorff Huber pairs, with `desc`, `desc_comp_left`, `desc_comp_right`, `hom_ext` and `of_iso`.
* `TauCeti.Huber.IsCompletedPushout.plus_eq_plusClosure` identifies the vertex plus ring
  as the least ring of integral elements containing both plus-ring images, even before completion.
* `TauCeti.Huber.Pair.completedTensor.isCompletedPushout`,
  `TauCeti.Huber.exists_isCompletedPushout`: the completed tensor pair is a completed pushout.
* For adic spans, `TauCeti.Huber.IsCompletedPushout.isAdicHom_left` and
  `TauCeti.Huber.IsCompletedPushout.isAdicHom_right` give adicness of both coprojections
  when the vertex is complete and Hausdorff, and
  `TauCeti.Huber.IsCompletedPushout.dense_closure_range_union` gives density at any vertex.

## References

* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217
  (1994), §3, proof of Proposition 3.7 and Lemma 3.9(i).
* S. Morel, *Adic spaces*, §II.3.2, Proposition II.3.2.1.
* T. Wedhorn, *Adic Spaces*, Remark 7.15(2), for the least ring of integral elements.
-/

public section

open Topology TensorProduct

namespace TauCeti.Huber

universe u

variable {A B C E : Type u}
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
  [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [IsHuberRing E]
  {S : Pair A} {T : Pair B} {U : Pair C} {W : Pair E}

/-- A commuting square of Huber pairs is a *completed pushout* if its completion is a pushout of
complete Hausdorff Huber pairs: compatible morphisms into any complete Hausdorff Huber pair
factor uniquely through its bottom-right vertex (`IsCompletedPushout.existsUnique_desc`).
Completeness of the vertices is not part of this predicate. -/
def IsCompletedPushout (f : Pair.Hom S T) (g : Pair.Hom S U)
    (i : Pair.Hom T W) (j : Pair.Hom U W) : Prop :=
  open CategoryTheory Limits HuberPairCat in
  ∃ w : ofHom f ≫ ofHom i = ofHom g ≫ ofHom j,
    Nonempty (IsColimit (PushoutCocone.mk (completion.map (ofHom i)) (completion.map (ofHom j))
      (by rw [← Functor.map_comp, w, Functor.map_comp])))

open CategoryTheory Limits HuberPairCat in
/-- **A completed pushout is a pushout after completion**: the square commutes and its image
under the reflector `HuberPairCat.completion` is a pushout of complete Hausdorff Huber pairs. -/
theorem isCompletedPushout_iff {f : Pair.Hom S T} {g : Pair.Hom S U} {i : Pair.Hom T W}
    {j : Pair.Hom U W} :
    IsCompletedPushout f g i j ↔ ∃ w : ofHom f ≫ ofHom i = ofHom g ≫ ofHom j,
      Nonempty (IsColimit (PushoutCocone.mk (f := completion.map (ofHom f))
        (g := completion.map (ofHom g)) (completion.map (ofHom i)) (completion.map (ofHom j))
        (by rw [← Functor.map_comp, w, Functor.map_comp]))) :=
  Iff.rfl

namespace IsCompletedPushout

open CategoryTheory TauCeti.HuberPairCat

variable {f : Pair.Hom S T} {g : Pair.Hom S U} {i : Pair.Hom T W} {j : Pair.Hom U W}

/-- **Building a completed pushout from its universal property**: a commuting square through
which compatible morphisms into every complete Hausdorff Huber pair factor uniquely. -/
theorem of_existsUnique_desc (condition : i.comp f = j.comp g)
    (existsUnique_desc : ∀ (D : Type u) [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
      [IsTopologicalRing D] [IsHuberRing D] [CompleteSpace D] [T2Space D]
      (V : Pair D) (a : Pair.Hom T V) (b : Pair.Hom U V), a.comp f = b.comp g →
        ∃! h : Pair.Hom W V, h.comp i = a ∧ h.comp j = b) :
    IsCompletedPushout f g i j := by
  have w := ofHom_comp_eq_ofHom_comp_iff.mpr condition
  refine ⟨w, (completionAdjunction.nonempty_isColimit_pushoutCocone_map_iff w).mpr
    fun Y a b hab ↦ ?_⟩
  obtain ⟨k, hk, hk'⟩ := existsUnique_desc Y.obj Y.obj.pair a.hom b.hom
    (ofHom_comp_eq_ofHom_comp_iff.mp hab)
  refine ⟨ofHom k, ⟨by rw [← ofHom_comp, hk.1, ofHom_hom], by rw [← ofHom_comp, hk.2, ofHom_hom]⟩,
    fun k' hk'' ↦ ?_⟩
  rw [← ofHom_hom k', ofHom_inj]
  exact hk' k'.hom ⟨ofHom_inj.mp (by rw [ofHom_comp, ofHom_hom, ofHom_hom, hk''.1]),
    ofHom_inj.mp (by rw [ofHom_comp, ofHom_hom, ofHom_hom, hk''.2])⟩

/-- The two composites from the base agree. -/
theorem condition (h : IsCompletedPushout f g i j) : i.comp f = j.comp g :=
  ofHom_comp_eq_ofHom_comp_iff.mp h.1

/-- Interchanging the two factors preserves a completed pushout. -/
theorem flip (h : IsCompletedPushout f g i j) : IsCompletedPushout g f j i := by
  obtain ⟨w, ⟨hc⟩⟩ := h
  exact ⟨w.symm, ⟨Limits.PushoutCocone.flipIsColimit hc⟩⟩

/-- Compatible maps into a complete pair have a unique common extension. -/
theorem existsUnique_desc (h : IsCompletedPushout f g i j) (D : Type u) [CommRing D]
    [UniformSpace D] [IsUniformAddGroup D]
    [IsTopologicalRing D] [IsHuberRing D] [CompleteSpace D] [T2Space D]
    (V : Pair D) (a : Pair.Hom T V) (b : Pair.Hom U V) (hab : a.comp f = b.comp g) :
    ∃! k : Pair.Hom W V, k.comp i = a ∧ k.comp j = b := by
  obtain ⟨w, hc⟩ := h
  obtain ⟨k, hk, hk'⟩ := (completionAdjunction.nonempty_isColimit_pushoutCocone_map_iff w).mp hc
    (CompleteSeparatedHuberPairCat.of V) (ofHom a) (ofHom b)
    (ofHom_comp_eq_ofHom_comp_iff.mpr hab)
  refine ⟨k.hom, ⟨ofHom_inj.mp ?_, ofHom_inj.mp ?_⟩, fun k' hk'' ↦ ofHom_inj.mp ?_⟩
  · rw [ofHom_comp, ofHom_hom, hk.1]
  · rw [ofHom_comp, ofHom_hom, hk.2]
  rw [ofHom_hom]
  exact hk' (ofHom k') ⟨by rw [← ofHom_comp, hk''.1], by rw [← ofHom_comp, hk''.2]⟩

variable (h : IsCompletedPushout f g i j)
  {D : Type u} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
  [IsTopologicalRing D] [IsHuberRing D] [CompleteSpace D] [T2Space D] {V : Pair D}

/-- The common extension of two compatible morphisms into a complete Hausdorff pair. -/
noncomputable def desc (a : Pair.Hom T V) (b : Pair.Hom U V) (hab : a.comp f = b.comp g) :
    Pair.Hom W V :=
  (h.existsUnique_desc D V a b hab).choose

/-- The common extension restricts to the prescribed map on the first factor. -/
@[simp]
theorem desc_comp_left (a : Pair.Hom T V) (b : Pair.Hom U V) (hab : a.comp f = b.comp g) :
    (h.desc a b hab).comp i = a :=
  (h.existsUnique_desc D V a b hab).choose_spec.1.1

/-- The common extension restricts to the prescribed map on the second factor. -/
@[simp]
theorem desc_comp_right (a : Pair.Hom T V) (b : Pair.Hom U V) (hab : a.comp f = b.comp g) :
    (h.desc a b hab).comp j = b :=
  (h.existsUnique_desc D V a b hab).choose_spec.1.2

include h in
omit [CompleteSpace D] in
/-- Morphisms from a completed pushout into a Hausdorff Huber pair are determined by
their restrictions to the two factors. -/
theorem hom_ext {a b : Pair.Hom W V} (hi : a.comp i = b.comp i)
    (hj : a.comp j = b.comp j) : a = b := by
  have hab : ((V.completionHom.comp b).comp i).comp f =
      ((V.completionHom.comp b).comp j).comp g := by
    simp only [Pair.Hom.comp_assoc, h.condition]
  have key : V.completionHom.comp a = V.completionHom.comp b :=
    (h.existsUnique_desc (UniformSpace.Completion D) V.completion _ _ hab).unique
      ⟨by rw [Pair.Hom.comp_assoc, hi, Pair.Hom.comp_assoc],
        by rw [Pair.Hom.comp_assoc, hj, Pair.Hom.comp_assoc]⟩ ⟨rfl, rfl⟩
  exact Pair.Hom.ext_of_completionHom_comp key

include h in
/-- A completed pushout transfers along mutually inverse morphisms of Huber pairs. -/
theorem of_iso {E' : Type u} [CommRing E'] [TopologicalSpace E'] [IsTopologicalRing E']
    [IsHuberRing E'] {W' : Pair E'} (e : Pair.Hom W W') (e' : Pair.Hom W' W)
    (he'e : e'.comp e = Pair.Hom.id W) (hee' : e.comp e' = Pair.Hom.id W') :
    IsCompletedPushout f g (e.comp i) (e.comp j) := by
  refine of_existsUnique_desc (by rw [Pair.Hom.comp_assoc, h.condition, ← Pair.Hom.comp_assoc])
    fun D' _ _ _ _ _ _ _ V' a b hab ↦ ?_
  obtain ⟨h₀, ⟨hh₀l, hh₀r⟩, hh₀uniq⟩ := h.existsUnique_desc D' V' a b hab
  refine ⟨h₀.comp e',
    ⟨by rw [Pair.Hom.comp_assoc, ← Pair.Hom.comp_assoc e' e, he'e, Pair.Hom.id_comp, hh₀l],
      by rw [Pair.Hom.comp_assoc, ← Pair.Hom.comp_assoc e' e, he'e, Pair.Hom.id_comp, hh₀r]⟩,
    fun k ⟨hkl, hkr⟩ ↦ ?_⟩
  have hk : k.comp e = h₀ :=
    hh₀uniq (k.comp e) ⟨by rwa [Pair.Hom.comp_assoc], by rwa [Pair.Hom.comp_assoc]⟩
  calc k = k.comp (e.comp e') := by rw [hee', Pair.Hom.comp_id]
    _ = (k.comp e).comp e' := (Pair.Hom.comp_assoc k e e').symm
    _ = h₀.comp e' := by rw [hk]

include h in
/-- In a completed pushout the vertex plus ring is the least ring of integral elements
containing the images of the two factor plus rings. No pair needs to be complete or separated. -/
theorem plus_eq_plusClosure :
    W.plus = plusClosure (i.toRingHom '' T.plus ∪ j.toRingHom '' U.plus) := by
  let X := i.toRingHom '' T.plus ∪ j.toRingHom '' U.plus
  have hX : X ⊆ W.plus := Set.union_subset
    (Set.image_subset_iff.mpr i.map_mem_plus) (Set.image_subset_iff.mpr j.map_mem_plus)
  -- Shrink the plus ring without changing the underlying topological ring.
  let V : Pair E := ⟨plusClosure X, isRingOfIntegralElements_plusClosure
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
  let _ := IsTopologicalAddGroup.rightUniformSpace E
  let _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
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

end IsCompletedPushout

/-- The existing completed tensor pair is a completed pushout of any compatible base pair.
The target maps in its universal property are not required to be adic. -/
theorem Pair.completedTensor.isCompletedPushout [Algebra A B] [Algebra A C]
    [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A C)]
    (f : Pair.Hom S T) (g : Pair.Hom S U)
    (hf : f.toRingHom = algebraMap A B) (hg : g.toRingHom = algebraMap A C) :
    IsCompletedPushout f g (Pair.completedTensor.inl A T U) (Pair.completedTensor.inr A T U) :=
  .of_existsUnique_desc (Pair.completedTensor.inl_comp hf hg) fun D _ _ _ _ _ _ _ V a b hab ↦ by
    have hab' : a.toRingHom.comp (algebraMap A B) =
        b.toRingHom.comp (algebraMap A C) := by
      simpa [hf, hg] using congrArg Pair.Hom.toRingHom hab
    refine ⟨Pair.completedTensor.lift a b hab', ⟨by simp, by simp⟩, ?_⟩
    rintro χ ⟨hχi, hχj⟩
    exact Pair.completedTensor.hom_ext (by simpa using hχi) (by simpa using hχj)

/-- Adic morphisms of Huber pairs admit a completed pushout with adic coprojections and
dense subring generated by the two factors. Its ring is complete and Hausdorff; neither
completeness of the inputs nor adicness of outgoing maps is required. -/
theorem exists_isCompletedPushout (f : Pair.Hom S T) (g : Pair.Hom S U)
    [IsAdicHom f.toRingHom] [IsAdicHom g.toRingHom] :
    ∃ (E : Type u) (_ : CommRing E) (_ : UniformSpace E) (_ : IsUniformAddGroup E)
      (_ : IsTopologicalRing E) (_ : IsHuberRing E) (_ : CompleteSpace E) (_ : T2Space E)
      (W : Pair E) (i : Pair.Hom T W) (j : Pair.Hom U W),
      IsCompletedPushout f g i j ∧ IsAdicHom i.toRingHom ∧ IsAdicHom j.toRingHom ∧
        Dense (Subring.closure (Set.range i.toRingHom ∪ Set.range j.toRingHom) : Set E) := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  refine ⟨CompletedTensor A B C, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, T.completedTensor A U,
    Pair.completedTensor.inl A T U, Pair.completedTensor.inr A T U,
    Pair.completedTensor.isCompletedPushout f g (RingHom.algebraMap_toAlgebra f.toRingHom)
      (RingHom.algebraMap_toAlgebra g.toRingHom), ?_, ?_, ?_⟩
  · simpa using CompletedTensor.isAdicHom_inl A B C
  · simpa using CompletedTensor.isAdicHom_inr A B C
  apply (CompletedTensor.denseRange_toCompletion A B C).mono
  rintro _ ⟨x, rfl⟩
  have hm := Subring.mem_closure_image_of (CompletedTensor.toCompletion A B C)
    (s := Set.range (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] C) ∪
      Set.range (Algebra.TensorProduct.includeRight : C →ₐ[A] B ⊗[A] C))
    (x := x) (by rw [Algebra.TensorProduct.closure_range_union_range_eq_top]; trivial)
  have hleft : (CompletedTensor.toCompletion A B C) ∘
      (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] C) = CompletedTensor.inl A B C := by
    funext b
    simp
  have hright : (CompletedTensor.toCompletion A B C) ∘
      (Algebra.TensorProduct.includeRight : C →ₐ[A] B ⊗[A] C) = CompletedTensor.inr A B C := by
    funext c
    simp
  simpa only [SetLike.mem_coe, Set.image_union, ← Set.range_comp, hleft, hright,
    Pair.completedTensor.toRingHom_inl, Pair.completedTensor.toRingHom_inr] using hm

namespace IsCompletedPushout

variable {f : Pair.Hom S T} {g : Pair.Hom S U} [IsAdicHom f.toRingHom] [IsAdicHom g.toRingHom]

/-- The left coprojection of a completed pushout of adic maps is adic when the vertex
is complete and Hausdorff. The base and factors need not be complete or separated. -/
theorem isAdicHom_left {D : Type u} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
    [IsTopologicalRing D] [IsHuberRing D] [CompleteSpace D] [T2Space D]
    {V : Pair D} {i : Pair.Hom T V} {j : Pair.Hom U V} (h : IsCompletedPushout f g i j) :
    IsAdicHom i.toRingHom := by
  obtain ⟨R, _, _, _, _, _, _, _, P, l, r, hp, hl, -, -⟩ := exists_isCompletedPushout f g
  let d := hp.desc i j h.condition
  let e := h.desc l r hp.condition
  -- The comparison has a continuous section, so it is adic by cancellation.
  have he : d.comp e = Pair.Hom.id V := by
    apply h.hom_ext <;> simp [d, e, Pair.Hom.comp_assoc]
  have hd : IsAdicHom d.toRingHom := by
    refine IsAdicHom.of_comp (f := e.toRingHom) ?_ e.continuous_toRingHom d.continuous_toRingHom
    rw [← Pair.Hom.toRingHom_comp, he, Pair.Hom.toRingHom_id]
    exact IsAdicHom.id
  simpa only [← Pair.Hom.toRingHom_comp, d, hp.desc_comp_left] using hd.comp hl

/-- The right coprojection of a completed pushout of adic maps is adic when the vertex
is complete and Hausdorff. The base and factors need not be complete or separated. -/
theorem isAdicHom_right {D : Type u} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
    [IsTopologicalRing D] [IsHuberRing D] [CompleteSpace D] [T2Space D]
    {V : Pair D} {i : Pair.Hom T V} {j : Pair.Hom U V} (h : IsCompletedPushout f g i j) :
    IsAdicHom j.toRingHom :=
  h.flip.isAdicHom_left

/-- The factor images generate a dense subring in any completed pushout of adic maps.
No pair needs to be complete or separated. -/
theorem dense_closure_range_union {i : Pair.Hom T W} {j : Pair.Hom U W}
    (h : IsCompletedPushout f g i j) :
    Dense (Subring.closure (Set.range i.toRingHom ∪ Set.range j.toRingHom) : Set E) := by
  obtain ⟨R, _, _, _, _, _, _, _, P, l, r, hp, -, -, hd⟩ := exists_isCompletedPushout f g
  let _ := IsTopologicalAddGroup.rightUniformSpace E
  let _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let d := hp.desc (W.completionHom.comp i) (W.completionHom.comp j)
    (by rw [Pair.Hom.comp_assoc, h.condition, Pair.Hom.comp_assoc])
  -- The completion map factors through the model, so the comparison has dense range.
  have he : d.comp (h.desc l r hp.condition) = W.completionHom := by
    apply h.hom_ext <;> simp [d, Pair.Hom.comp_assoc]
  have hc : IsDenseInducing W.completionHom.toRingHom := by
    rw [Pair.Hom.toRingHom_completionHom]
    exact UniformSpace.Completion.isDenseInducing_coe
  have hr : DenseRange d.toRingHom := by
    apply DenseRange.of_comp (g := (h.desc l r hp.condition).toRingHom)
    rw [← RingHom.coe_comp, ← Pair.Hom.toRingHom_comp, he]
    exact hc.dense
  apply hc.dense_image.mp
  simpa only [← Subring.coe_map, RingHom.map_closure, Set.image_union, ← Set.range_comp,
    ← RingHom.coe_comp, ← Pair.Hom.toRingHom_comp, d, hp.desc_comp_left, hp.desc_comp_right]
    using hr.dense_image d.continuous_toRingHom hd

end IsCompletedPushout

end TauCeti.Huber
