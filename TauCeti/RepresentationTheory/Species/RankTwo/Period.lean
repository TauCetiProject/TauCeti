/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.RankTwo.Survival
import Mathlib.CategoryTheory.Adjunction.Additive
import TauCeti.Algebra.Category.FGModuleCat.Vertex
import TauCeti.CategoryTheory.Comma.Projection
import TauCeti.RepresentationTheory.Species.Regular
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Semilinear return of the arrow in finite type

* `nonempty_iso_rightDualIterate_card` gives a semilinear isomorphism
  `rightDual^[m] M ≅ M` for `m = Nat.card (M.IndecomposableClasses h)`.
* `finite_indecomposable_iff_exists_isRankTwoCertificate_op` characterizes finite
  representation type of `M` by the existence of a rank-two certificate for `M.op`.

## Implementation notes

Start two steps along the right-dual orbit. The last two indecomposables there
recover the original arrow by adjunction. Reflect them together until they occupy
positions zero and one. Their Hom group now recovers the current arrow. Throughout,
precomposition and postcomposition transport the two division-ring actions.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), Proposition 1, p. 233.
Compare S. Oppermann, *Auslander-Reiten Theory of Representation-Directed Artinian
Rings* (2005), Theorem 6.7.
-/

public section

open CategoryTheory Comma Limits ZeroObject FGModuleCat MulOpposite

universe u

namespace TauCeti.Species.Arrow

noncomputable section

variable {M N : Arrow.{u}}

section

variable {C : Type*} [Category* C] [Preadditive C] {X Y : C}

-- Both endpoint identifications are part of the comparison. The additive
-- group alone would lose the twisting of the scalar actions.
private structure Presentation (M : Arrow.{u}) (X Y : C) where
  l : M.leftᵐᵒᵖ ≃+* End X
  r : M.rightᵐᵒᵖ ≃+* End Y
  e : M.carrier ≃+ (X ⟶ Y)
  pre (a : M.left) (x : M.carrier) : e (a • x) = (l (MulOpposite.op a)).asHom ≫ e x
  post (b : M.right) (x : M.carrier) : e (MulOpposite.op b • x) = e x ≫ (r (MulOpposite.op b)).asHom

private def Presentation.compare (p : Presentation M X Y) (q : Presentation N X Y) :
    M.Iso N where
  left := RingEquiv.unop (p.l.trans q.l.symm)
  right := RingEquiv.unop (p.r.trans q.r.symm)
  map := p.e.trans q.e.symm
  map_left a x := by
    apply q.e.injective
    simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply, p.pre, q.pre]
    simp [RingEquiv.unop]
  map_right b x := by
    apply q.e.injective
    simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply, p.post, q.post]
    simp [RingEquiv.unop]

private def Presentation.congr {U V : C} (p : Presentation M X Y) (i : X ≅ U) (j : Y ≅ V) :
    Presentation M U V where
  l := p.l.trans i.endRingEquiv
  r := p.r.trans j.endRingEquiv
  e := p.e.trans (Linear.homCongr ℤ i j).toAddEquiv
  pre a x := by simp [p.pre, Linear.homCongr_apply]
  post b x := by simp [p.post, Linear.homCongr_apply]

end

variable (h : M.FiniteLeft)

private abbrev freeObj : Comma (M.tensorFunctor h) (𝟭 _) :=
  ⟨of M.right M.right, (M.tensorFunctor h).obj (of M.right M.right), 𝟙 _⟩

private def projectivePresentation :
    Presentation M (atSink (M.tensorFunctor h) (of M.left M.left)) (freeObj h) := by
  let F := M.tensorFunctor h
  let X := atSink F (of M.left M.left)
  let Y := freeObj h
  have hz : IsZero X.left := isZero_zero _
  let r := (fst F (𝟭 _)).mapEndRingEquivOfBijective Y
    (fst_map_bijective_of_id F (of M.right M.right) Y)
  let e : (X ⟶ Y) ≃+ (X.right ⟶ Y.right) := AddEquiv.ofBijective (snd F (𝟭 _)).mapAddHom
    (by rw [Functor.coe_mapAddHom]
        exact snd_map_bijective_of_isInitial hz.isInitial (F.map_isZero hz).isInitial)
  -- The additive equivalence projects a comma morphism to its right component.
  have he (f : X ⟶ Y) : e f = f.right := by
    unfold e
    rw [AddEquiv.ofBijective_apply, Functor.mapAddHom_apply, snd_map]
  refine ⟨sinkEnd F, (regularEnd M.right).trans r.symm,
    (tensorRegularHomEquiv h).trans e.symm, ?_, ?_⟩
  · intro a x
    apply e.injective
    rw [AddEquiv.trans_apply, e.apply_symm_apply, tensorRegularHomEquiv_smul]
    rw [AddEquiv.trans_apply, he, Comma.comp_right, sinkEnd_right, ← he, e.apply_symm_apply]
  · intro b x
    let f := (r.symm (regularEnd M.right (MulOpposite.op b))).asHom
    have hl : f.left = (regularEnd M.right (MulOpposite.op b)).asHom := by
      rw [← fst_map]
      exact (fst F (𝟭 _)).map_mapEndRingEquivOfBijective_symm_apply_asHom Y
        (fst_map_bijective_of_id F (of M.right M.right) Y) (regularEnd M.right (MulOpposite.op b))
    -- Both structure maps of this endomorphism square are identities.
    have hr : F.map f.left = f.right :=
      (Category.comp_id _).symm.trans (f.w.trans (Category.id_comp _))
    apply e.injective
    rw [AddEquiv.trans_apply, e.apply_symm_apply, tensorRegularHomEquiv_op_smul]
    rw [AddEquiv.trans_apply, RingEquiv.trans_apply, he, Comma.comp_right,
      ← he, e.apply_symm_apply, ← hr, hl]

section

variable (hr : M.FiniteRight) (hs : M.rightDual.FiniteRight)

private abbrev dualTensor := M.rightDual.tensorFunctor (M.finiteLeft_rightDual_iff.mpr hr)

private abbrev dualReflection :=
  (M.rightDual.tensorAdjunction (M.finiteLeft_rightDual_iff.mpr hr) hs).commaSinkReflection

private abbrev dualSource := sourceObj (dualTensor hr)

private abbrev doubleDualTensor :=
  M.rightDual.rightDual.tensorFunctor (M.rightDual.finiteLeft_rightDual_iff.mpr hs)

private def reflectedEnd :
    M.leftᵐᵒᵖ ≃+* End ((dualReflection hr hs).obj (dualSource hr)) := by
  haveI : Epi (dualSource hr).hom :=
    inferInstanceAs (Epi (0 : (dualTensor hr).obj (of M.left M.left) ⟶ 0))
  let := normalEpiOfEpi (dualSource hr).hom
  refine (sourceEnd (dualTensor hr)).trans
    ((dualReflection hr hs).mapEndRingEquivOfBijective (dualSource hr) ?_)
  exact Adjunction.commaSinkReflection_map_bijective _

private def inclusion :
    ((dualReflection hr hs).obj (dualSource hr)).left ≅ (dualTensor hr).obj (of M.left M.left) :=
  haveI : IsIso (kernel.ι (dualSource hr).hom) :=
    kernel.ι_of_zero ((isZero_sourceObj_right (dualTensor hr)).eq_of_tgt _ _)
  eqToIso (Adjunction.commaSinkReflection_obj_left _ (dualSource hr)) ≪≫
    asIso (kernel.ι (dualSource hr).hom)

private theorem inclusion_natural (a : M.leftᵐᵒᵖ) :
    (reflectedEnd hr hs a).asHom.left ≫ (inclusion hr hs).hom =
      (inclusion hr hs).hom ≫ (dualTensor hr).map (regularEnd M.left a).asHom := by
  simp only [reflectedEnd, RingEquiv.trans_apply, Functor.mapEndRingEquivOfBijective_apply_asHom,
    dualReflection, Adjunction.commaSinkReflection_map_left,
    inclusion, Iso.trans_hom, eqToIso.hom, asIso_hom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, kernel.map, kernel.lift_ι,
    sourceEnd_left (dualTensor hr) a]

private def injectivePresentation :
    Presentation M ((dualReflection hr hs).obj (dualSource hr))
      (sourceObj (doubleDualTensor hs)) := by
  let adj := M.tensorAdjunction h hr
  let i := inclusion hr hs
  let X := (dualReflection hr hs).obj (dualSource hr)
  let Y := sourceObj (doubleDualTensor hs)
  have hz : IsZero Y.right := isZero_sourceObj_right (doubleDualTensor hs)
  let e : (X ⟶ Y) ≃+ (X.left ⟶ Y.left) :=
    AddEquiv.ofBijective (fst _ _).mapAddHom
      (by rw [Functor.coe_mapAddHom]
          exact fst_map_bijective_of_isTerminal hz.isTerminal hz.isTerminal)
  -- The additive equivalence projects a comma morphism to its left component.
  have he (f : X ⟶ Y) : e f = f.left := by
    unfold e
    rw [AddEquiv.ofBijective_apply, Functor.mapAddHom_apply, fst_map]
  let c : ((dualTensor hr).obj (of M.left M.left) ⟶ Y.left) ≃+ (X.left ⟶ Y.left) :=
    (Linear.homCongr ℤ i.symm (CategoryTheory.Iso.refl Y.left)).toAddEquiv
  have hc (f : (dualTensor hr).obj (of M.left M.left) ⟶ Y.left) : c f = i.hom ≫ f := by
    simp [c, Linear.homCongr_apply]
  let d := (tensorRegularHomEquiv h).trans (adj.homAddEquiv _ _).symm
  refine ⟨reflectedEnd hr hs, sourceEnd (doubleDualTensor hs), (d.trans c).trans e.symm, ?_, ?_⟩
  · intro a x
    apply e.injective
    simp only [AddEquiv.trans_apply, e.apply_symm_apply]
    rw [he, Comma.comp_left, ← he, e.apply_symm_apply]
    simp only [hc, d, AddEquiv.trans_apply, tensorRegularHomEquiv_smul,
      Adjunction.homAddEquiv_symm_apply,
      Adjunction.homEquiv_naturality_left_symm]
    rw [← Category.assoc, ← Category.assoc, inclusion_natural hr hs]
  · intro b x
    apply e.injective
    simp only [AddEquiv.trans_apply, e.apply_symm_apply]
    rw [he, Comma.comp_left, ← he, e.apply_symm_apply, sourceEnd_left]
    simp [hc, d, tensorRegularHomEquiv_op_smul,
      Adjunction.homEquiv_naturality_right_symm]

end

variable (hf : Finite (M.IndecomposableClasses h))

private theorem free_index (hP : Indecomposable (freeObj h)) :
    (indecomposableIndexEquiv h hf (toSkeleton ⟨_, hP⟩)).val = 1 := by
  have him := image_sinkReflection_indecomposableVectors
    (M.tensorAdjunction h (finiteRight_of_finite_indecomposable h hf))
    (M.finrank_tensorFunctor_obj h)
  have hv : (freeObj h).dimensionVector = (1, (Module.finrank M.left M.carrier : ℤ)) := by
    apply Prod.ext
    · simp [freeObj]
    · rw [dimensionVector_snd]
      exact congrArg Nat.cast (by
        have hv := M.finrank_tensorFunctor_obj h (of M.right M.right)
        simpa only [Module.finrank_self, mul_one] using hv)
  rw [indecomposableIndexEquiv_toSkeleton, hv,
    branchIndex_sinkReflection ((finite_indecomposableVectors hf).sep _)
      (sink_mem_indecomposableVectors _) him (by simp)]
  simp [TauCeti.DimensionSequence.sinkReflection]

private theorem reflected_source_index (hr : M.FiniteRight)
    (hi : Indecomposable
      ((M.tensorAdjunction h hr).commaSinkReflection.obj (sourceObj (M.tensorFunctor h)))) :
    (indecomposableIndexEquiv _ ((finite_indecomposable_rightDual_iff h hr).mpr hf)
      (toSkeleton ⟨_, hi⟩)).val + 2 = Nat.card (M.IndecomposableClasses h) := by
  have hs := indecomposable_sourceObj (M.tensorFunctor h)
  haveI : Epi (sourceObj (M.tensorFunctor h)).hom :=
    inferInstanceAs (Epi (0 : (M.tensorFunctor h).obj (of M.right M.right) ⟶ 0))
  have hp := (indecomposableIndexEquiv_pos_iff_epi h hf hs).mpr inferInstance
  have hd := reflectionIndexEquiv_add_of_le h hf 1 (toSkeleton ⟨_, hs⟩) hp
  rw [reflectionIndexEquiv_apply, rightDualIterateIndecomposableEquiv_succ_apply h hf 0,
    rightDualIterateIndecomposableEquiv_zero] at hd
  have heq := rightDualIndecomposableEquiv_toSkeleton_of_epi h hr hs
  rw [← heq]
  exact (congrArg Nat.succ hd).trans
    (indecomposableIndexEquiv_add_one_eq_card_of_dimensionVector_eq_source h hf hs
      (dimensionVector_sourceObj (M.tensorFunctor h)))

private def reflectPresentation
    (hd : ∀ i : ℕ, (rightDual^[i] M).FiniteLeft ∧ (rightDual^[i] M).FiniteRight) (k : ℕ)
    {X Y : Comma ((rightDual^[0] M).tensorFunctor (hd 0).1) (𝟭 _)}
    (p : Presentation N X Y)
    (hx : ∀ i < k, Epi ((rightDualReflection hd i).obj X).hom)
    (hy : ∀ i < k, Epi ((rightDualReflection hd i).obj Y).hom) :
    Presentation N ((rightDualReflection hd k).obj X) ((rightDualReflection hd k).obj Y) where
  l := p.l.trans (rightDualReflectionEndEquiv hd k X hx)
  r := p.r.trans (rightDualReflectionEndEquiv hd k Y hy)
  e := p.e.trans (rightDualReflectionHomEquiv hd k X Y hx)
  pre a x := by
    simp only [AddEquiv.trans_apply, p.pre, RingEquiv.trans_apply,
      rightDualReflectionHomEquiv_apply, rightDualReflectionEndEquiv_apply_asHom, Functor.map_comp]
  post b x := by
    simp only [AddEquiv.trans_apply, p.post, RingEquiv.trans_apply,
      rightDualReflectionHomEquiv_apply, rightDualReflectionEndEquiv_apply_asHom, Functor.map_comp]

private theorem compare_consecutive (k : ℕ) {X Y : Comma (M.tensorFunctor h) (𝟭 _)}
    (p : Presentation N X Y) (hx : Indecomposable X) (hy : Indecomposable Y)
    (ix : (indecomposableIndexEquiv h hf (toSkeleton ⟨_, hx⟩)).val = k)
    (iy : (indecomposableIndexEquiv h hf (toSkeleton ⟨_, hy⟩)).val = k + 1) :
    Nonempty ((rightDual^[k] M).Iso N) := by
  have hd := finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf
  have ex := (forall_lt_epi_rightDualReflection_obj_iff h hf hx k).mpr ix.ge
  have ey := (forall_lt_epi_rightDualReflection_obj_iff h hf hy k).mpr
    ((Nat.le_succ k).trans iy.ge)
  obtain ⟨i⟩ := nonempty_iso_atSink_rightDualReflection_obj h hf hx k ix.symm
  have hy' := indecomposable_rightDualReflection_obj hd k hy ey
  have ht := Finite.of_equiv _ (rightDualIterateIndecomposableEquiv h hf k)
  have hp : Indecomposable (freeObj (hd k).1) :=
    indecomposable_of_epi_of_left_regular (F := (rightDual^[k] M).tensorFunctor (hd k).1) (𝟙 _)
  have he : toSkeleton ⟨_, hy'⟩ = (toSkeleton ⟨_, hp⟩ :
      (rightDual^[k] M).IndecomposableClasses (hd k).1) := by
    apply (indecomposableIndexEquiv _ ht).injective
    apply Fin.ext
    rw [free_index _ ht hp, indecomposableIndexEquiv_rightDualReflection_obj h hf hy k ey]
    have hi := reflectionIndexEquiv_add_of_le h hf k (toSkeleton ⟨_, hy⟩)
      ((Nat.le_succ k).trans iy.ge)
    omega
  rw [ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso] at he
  obtain ⟨j⟩ := he
  exact ⟨(projectivePresentation (hd k).1).compare
    ((reflectPresentation hd k p ex ey).congr i j)⟩

/-- **Semilinear periodicity in finite type** (Dowbor–Ringel–Simson, Proposition 1).
After as many right duals as there are indecomposable classes, the arrow returns
up to an additive equivalence compatible with isomorphisms of both vertex rings.
In odd length the two rings exchange places. In infinite type the cardinality
is zero by convention, so the assertion reduces to the identity. -/
theorem nonempty_iso_rightDualIterate_card :
    Nonempty ((rightDual^[Nat.card (M.IndecomposableClasses h)] M).Iso M) := by
  by_cases hz : Nat.card (M.IndecomposableClasses h) = 0
  · rw [hz, Function.iterate_zero_apply]
    exact ⟨Iso.refl M⟩
  have hf := Nat.finite_of_card_ne_zero hz
  have hr := finiteRight_of_finite_indecomposable h hf
  have hf₁ := (finite_indecomposable_rightDual_iff h hr).mpr hf
  have h₁ := M.finiteLeft_rightDual_iff.mpr hr
  have hs := finiteRight_of_finite_indecomposable h₁ hf₁
  have hf₂ := (finite_indecomposable_rightDual_iff h₁ hs).mpr hf₁
  have h₂ := M.rightDual.finiteLeft_rightDual_iff.mpr hs
  haveI : Epi (sourceObj (M.rightDual.tensorFunctor h₁)).hom :=
    inferInstanceAs (Epi (0 : (M.rightDual.tensorFunctor h₁).obj (of M.left M.left) ⟶ 0))
  have hx := (M.rightDual.tensorAdjunction h₁ hs).indecomposable_commaSinkReflection_obj_of_epi
    (indecomposable_sourceObj (M.rightDual.tensorFunctor h₁))
  have hy := indecomposable_sourceObj (M.rightDual.rightDual.tensorFunctor h₂)
  have ix := reflected_source_index h₁ hf₁ hs hx
  have iy := indecomposableIndexEquiv_add_one_eq_card_of_dimensionVector_eq_source h₂ hf₂ hy
    (dimensionVector_sourceObj (M.rightDual.rightDual.tensorFunctor h₂))
  have iy' := iy.trans ((Nat.card_congr (rightDualIndecomposableEquiv h₁ hs)).symm.trans ix.symm)
  rw [Nat.card_congr (rightDualIndecomposableEquiv h hr), ← ix,
    Function.iterate_succ_apply, Function.iterate_succ_apply]
  exact compare_consecutive h₂ hf₂ _ (injectivePresentation h hr hs) hx hy rfl (Nat.succ.inj iy')

/-- The arrow `M` has finite representation type exactly when the opposite arrow
`M.op` admits a rank-two certificate. -/
theorem finite_indecomposable_iff_exists_isRankTwoCertificate_op :
    Finite (M.IndecomposableClasses h) ↔ ∃ l, M.op.IsRankTwoCertificate l := by
  refine ⟨fun ht ↦ ⟨_, (isRankTwoCertificate_op_rightDualLeftDimensions_iff h ht).mpr
    (nonempty_iso_rightDualIterate_card h)⟩, ?_⟩
  rintro ⟨l, c⟩
  exact c.finite_indecomposable

end

end TauCeti.Species.Arrow
