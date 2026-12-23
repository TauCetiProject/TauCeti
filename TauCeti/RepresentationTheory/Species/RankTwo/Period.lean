/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.RankTwo.Survival
import Mathlib.CategoryTheory.Adjunction.Additive
import TauCeti.Algebra.Category.FGModuleCat.Zero
import TauCeti.CategoryTheory.Comma.Projection
import TauCeti.RepresentationTheory.Species.RankTwo.Regular

/-!
# Semilinear return of the arrow in finite type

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
  e := p.e.trans {
    toFun f := i.inv ≫ f ≫ j.hom
    invFun f := i.hom ≫ f ≫ j.inv
    left_inv f := by simp
    right_inv f := by simp
    map_add' f g := by simp }
  pre a x := by simp [p.pre]
  post b x := by simp [p.post]

end

variable (h : M.FiniteLeft)

private abbrev freeObj : Comma (M.tensorFunctor h) (𝟭 _) :=
  ⟨of M.right M.right, (M.tensorFunctor h).obj (of M.right M.right), 𝟙 _⟩

private abbrev sourceObj : Comma (M.tensorFunctor h) (𝟭 _) :=
  ⟨of M.right M.right, 0, 0⟩

private theorem indecomposable_sourceObj : Indecomposable (sourceObj h) :=
  indecomposable_of_epi_of_left_regular (F := M.tensorFunctor h)
    (0 : (M.tensorFunctor h).obj (of M.right M.right) ⟶ 0)

private theorem free_bijective :
    Function.Bijective ((fst (M.tensorFunctor h) (𝟭 _)).map
      (X := freeObj h) (Y := freeObj h)) := by
  have hw (f : freeObj h ⟶ freeObj h) : (M.tensorFunctor h).map f.left = f.right := by
    simpa [freeObj] using f.w
  refine ⟨fun f g he ↦ hom_ext f g he ?_, fun f ↦ ⟨⟨f, (M.tensorFunctor h).map f, ?_⟩, rfl⟩⟩
  · exact (hw f).symm.trans ((congrArg (M.tensorFunctor h).map he).trans (hw g))
  · simp [freeObj]

private def projectivePresentation :
    Presentation M (atSink (M.tensorFunctor h) (of M.left M.left)) (freeObj h) := by
  let F := M.tensorFunctor h
  let X := atSink F (of M.left M.left)
  let Y := freeObj h
  have hz : IsZero X.left := isZero_zero _
  let l := RingEquiv.ofBijective ((snd F (𝟭 _)).mapEndRingHom X)
    ((Functor.mapEndRingHom_bijective_iff ..).mpr
      (snd_map_bijective_of_isInitial hz.isInitial (F.map_isZero hz).isInitial))
  let r := RingEquiv.ofBijective ((fst F (𝟭 _)).mapEndRingHom Y)
    ((Functor.mapEndRingHom_bijective_iff ..).mpr (free_bijective h))
  let e : (X ⟶ Y) ≃+ (X.right ⟶ Y.right) := AddEquiv.ofBijective (snd F (𝟭 _)).mapAddHom
    (snd_map_bijective_of_isInitial hz.isInitial (F.map_isZero hz).isInitial)
  refine ⟨(regularEnd M.left).trans l.symm, (regularEnd M.right).trans r.symm,
    (tensorRegularHomEquiv h).trans e.symm, ?_, ?_⟩
  · intro a x
    apply e.injective
    rw [AddEquiv.trans_apply, e.apply_symm_apply, tensorRegularHomEquiv_smul]
    have hl := congrArg End.asHom (l.apply_symm_apply (regularEnd M.left (MulOpposite.op a)))
    simp only [l, RingEquiv.ofBijective_apply, Functor.mapEndRingHom_apply_asHom,
      snd_map] at hl
    exact (congrArg₂ (fun f g ↦ f ≫ g) hl (e.apply_symm_apply (tensorRegularHomEquiv h x))).symm
  · intro b x
    let f := (r.symm (regularEnd M.right (MulOpposite.op b))).asHom
    have hl : f.left = (regularEnd M.right (MulOpposite.op b)).asHom :=
      by simpa only [r, RingEquiv.ofBijective_apply, Functor.mapEndRingHom_apply_asHom,
        fst_map] using
          congrArg End.asHom (r.apply_symm_apply (regularEnd M.right (MulOpposite.op b)))
    have hr : F.map f.left = f.right := by simpa [Y, freeObj, F] using f.w
    apply e.injective
    rw [AddEquiv.trans_apply, e.apply_symm_apply, tensorRegularHomEquiv_op_smul]
    exact (congrArg₂ (fun g k ↦ g ≫ k) (e.apply_symm_apply (tensorRegularHomEquiv h x))
      (hr.symm.trans (congrArg F.map hl))).symm

private def sourceProjection :
    End (sourceObj h) ≃+* End (of M.right M.right) := by
  have hz : IsZero (sourceObj h).right := isZero_zero _
  refine RingEquiv.ofBijective ((fst (M.tensorFunctor h) (𝟭 _)).mapEndRingHom (sourceObj h)) ?_
  rw [Functor.mapEndRingHom_bijective_iff]
  exact fst_map_bijective_of_isTerminal hz.isTerminal hz.isTerminal

private def sourceEnd : M.rightᵐᵒᵖ ≃+* End (sourceObj h) :=
  (regularEnd M.right).trans (sourceProjection h).symm

private theorem sourceEnd_left (b : M.rightᵐᵒᵖ) :
    (sourceEnd h b).asHom.left = (regularEnd M.right b).asHom := by
  simpa only [sourceEnd, RingEquiv.trans_apply, sourceProjection, RingEquiv.ofBijective_apply,
    Functor.mapEndRingHom_apply_asHom, fst_map] using
      congrArg End.asHom ((sourceProjection h).apply_symm_apply (regularEnd M.right b))

section

variable (hr : M.FiniteRight) (hs : M.rightDual.FiniteRight)

local notation "h₁" => M.finiteLeft_rightDual_iff.mpr hr
local notation "h₂" => M.rightDual.finiteLeft_rightDual_iff.mpr hs
local notation "G" => M.rightDual.tensorFunctor h₁
local notation "T" => Adjunction.commaSinkReflection (M.rightDual.tensorAdjunction h₁ hs)
local notation "A" => sourceObj h₁
local notation "B" => sourceObj h₂

private def reflectedEnd : M.leftᵐᵒᵖ ≃+* End ((T).obj A) := by
  have : Epi (A).hom := inferInstanceAs (Epi (0 : (G).obj (of M.left M.left) ⟶ 0))
  let := normalEpiOfEpi (A).hom
  refine (sourceEnd h₁).trans (RingEquiv.ofBijective ((T).mapEndRingHom A) ?_)
  rw [Functor.mapEndRingHom_bijective_iff]
  exact Adjunction.commaSinkReflection_map_bijective _

private def inclusion : ((T).obj A).left ≅ (G).obj (of M.left M.left) :=
  eqToIso (Adjunction.commaSinkReflection_obj_left _ A) ≪≫
    asIso (kernel.ι (A).hom)

private theorem inclusion_natural (a : M.leftᵐᵒᵖ) :
    (reflectedEnd hr hs a).asHom.left ≫ (inclusion hr hs).hom =
      (inclusion hr hs).hom ≫ (G).map (regularEnd M.left a).asHom := by
  simp only [reflectedEnd, RingEquiv.trans_apply, RingEquiv.ofBijective_apply,
    Functor.mapEndRingHom_apply_asHom, Adjunction.commaSinkReflection_map_left,
    inclusion, Iso.trans_hom, eqToIso.hom, asIso_hom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, kernel.map, kernel.lift_ι,
    sourceEnd_left h₁ a]

private def injectivePresentation : Presentation M ((T).obj A) B := by
  let adj := M.tensorAdjunction h hr
  let i := inclusion hr hs
  have hz : IsZero (B).right := isZero_zero _
  let e : ((T).obj A ⟶ B) ≃+ (((T).obj A).left ⟶ (B).left) :=
    AddEquiv.ofBijective (fst _ _).mapAddHom
      (fst_map_bijective_of_isTerminal hz.isTerminal hz.isTerminal)
  let c : ((G).obj (of M.left M.left) ⟶ (B).left) ≃+ (((T).obj A).left ⟶ (B).left) :=
    { toFun f := i.hom ≫ f
      invFun f := i.inv ≫ f
      left_inv f := by simp
      right_inv f := by simp
      map_add' f g := by simp }
  let d := (tensorRegularHomEquiv h).trans (adj.homAddEquiv _ _).symm
  refine ⟨reflectedEnd hr hs, sourceEnd h₂, (d.trans c).trans e.symm, ?_, ?_⟩
  · intro a x
    apply e.injective
    -- Projection turns composition of squares into composition on the left.
    change e (e.symm (c (d (a • x)))) =
      (reflectedEnd hr hs (MulOpposite.op a)).asHom.left ≫ e (e.symm (c (d x)))
    rw [e.apply_symm_apply, e.apply_symm_apply]
    simp only [AddEquiv.trans_apply, tensorRegularHomEquiv_smul, Adjunction.homAddEquiv_symm_apply,
      Adjunction.homEquiv_naturality_left_symm, AddEquiv.coe_mk, Equiv.coe_fn_mk, c, d]
    rw [← Category.assoc, ← Category.assoc, inclusion_natural hr hs]
  · intro b x
    apply e.injective
    -- The right action is composition on the codomain after transposition.
    change e (e.symm (c (d (MulOpposite.op b • x)))) =
      e (e.symm (c (d x))) ≫ (sourceEnd h₂ (MulOpposite.op b)).asHom.left
    rw [e.apply_symm_apply, e.apply_symm_apply, sourceEnd_left]
    simp [c, d, tensorRegularHomEquiv_op_smul, Adjunction.homEquiv_naturality_right_symm]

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
    (hi : Indecomposable ((M.tensorAdjunction h hr).commaSinkReflection.obj (sourceObj h))) :
    (indecomposableIndexEquiv _ ((finite_indecomposable_rightDual_iff h hr).mpr hf)
      (toSkeleton ⟨_, hi⟩)).val + 2 = Nat.card (M.IndecomposableClasses h) := by
  have hs := indecomposable_sourceObj h
  have he : Epi (sourceObj h).hom :=
    inferInstanceAs (Epi (0 : (M.tensorFunctor h).obj (of M.right M.right) ⟶ 0))
  have hp := (indecomposableIndexEquiv_pos_iff_epi h hf hs).mpr he
  have hd := reflectionIndexEquiv_add_of_le h hf 1 (toSkeleton ⟨_, hs⟩) hp
  rw [reflectionIndexEquiv_apply, rightDualIterateIndecomposableEquiv_succ_apply h hf 0,
    rightDualIterateIndecomposableEquiv_zero] at hd
  have heq := rightDualIndecomposableEquiv_toSkeleton_of_epi h hr hs
  rw [← heq]
  exact (congrArg Nat.succ hd).trans
    (indecomposableIndexEquiv_add_one_eq_card_of_dimensionVector_eq_source h hf hs
      (by simp [sourceObj, Prod.ext_iff]))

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

local notation "hd" => finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf

private theorem compare_consecutive (k : ℕ) {X Y : Comma (M.tensorFunctor h) (𝟭 _)}
    (p : Presentation N X Y) (hx : Indecomposable X) (hy : Indecomposable Y)
    (ix : (indecomposableIndexEquiv h hf (toSkeleton ⟨_, hx⟩)).val = k)
    (iy : (indecomposableIndexEquiv h hf (toSkeleton ⟨_, hy⟩)).val = k + 1) :
    Nonempty ((rightDual^[k] M).Iso N) := by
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
  have he : Epi (sourceObj h₁).hom := inferInstanceAs
    (Epi (0 : (M.rightDual.tensorFunctor h₁).obj (of M.left M.left) ⟶ 0))
  have hx := (M.rightDual.tensorAdjunction h₁ hs).indecomposable_commaSinkReflection_obj_of_epi
    (indecomposable_sourceObj h₁)
  have hy := indecomposable_sourceObj h₂
  have ix := reflected_source_index h₁ hf₁ hs hx
  have iy := indecomposableIndexEquiv_add_one_eq_card_of_dimensionVector_eq_source h₂ hf₂ hy
    (by simp [sourceObj, Prod.ext_iff])
  have iy' := iy.trans ((Nat.card_congr (rightDualIndecomposableEquiv h₁ hs)).symm.trans ix.symm)
  rw [Nat.card_congr (rightDualIndecomposableEquiv h hr), ← ix,
    Function.iterate_succ_apply, Function.iterate_succ_apply]
  exact compare_consecutive h₂ hf₂ _ (injectivePresentation h hr hs) hx hy rfl (Nat.succ.inj iy')

/-- The rank-two criterion in the left-module convention. The canonical
certificate uses the opposite arrow and counts all indecomposable classes. -/
theorem finite_indecomposable_iff_exists_isRankTwoCertificate_op :
    Finite (M.IndecomposableClasses h) ↔ ∃ l, M.op.IsRankTwoCertificate l := by
  refine ⟨fun ht ↦ ⟨_, (isRankTwoCertificate_op_rightDualLeftDimensions_iff h ht).mpr
    (nonempty_iso_rightDualIterate_card h)⟩, ?_⟩
  rintro ⟨l, c⟩
  exact c.finite_indecomposable

end

end TauCeti.Species.Arrow
