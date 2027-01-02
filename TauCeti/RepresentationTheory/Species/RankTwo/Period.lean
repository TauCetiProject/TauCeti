/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.RankTwo.Survival
import Mathlib.CategoryTheory.Adjunction.Additive
import TauCeti.Algebra.Category.FGModuleCat.Vertex
import TauCeti.CategoryTheory.Functor.MapBijective
import TauCeti.RepresentationTheory.Species.Regular
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Semilinear return of the arrow in finite type

* `nonempty_iso_rightDualIterate_card` gives a semilinear isomorphism
  `rightDual^[m] M ≅ M` for `m = Nat.card (M.IndecomposableClasses h)`.
* `isRankTwoCertificate_op_of_isDimensionSequence` recovers the semilinear return
  from a finite prefix of left ranks forming a dimension sequence.
* `isRankTwoCertificate_op_iff_of_isFiniteLength` tests certificates for the opposite
  of an arrow of finite length over a common central ring by alternating its ranks.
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

private def projectivePresentation :
    Presentation M (atSink (M.tensorFunctor h) (of M.left M.left))
      (freeObj (M.tensorFunctor h)) := by
  let F := M.tensorFunctor h
  let X := atSink F (of M.left M.left)
  let Y := freeObj F
  have hz : IsZero X.left := isZero_zero _
  let e := (snd F (𝟭 _)).mapAddEquivOfBijective (X := X) (Y := Y)
    (snd_map_bijective_of_isInitial hz.isInitial (F.map_isZero hz).isInitial)
  have he (f : X ⟶ Y) : e f = f.right := by
    simp only [e, Functor.mapAddEquivOfBijective_apply, snd_map]
  let c := (Linear.homCongr ℤ (CategoryTheory.Iso.refl X.right)
    (eqToIso (freeObj_right F)).symm).toAddEquiv
  have hc (f : X.right ⟶ F.obj (of M.right M.right)) :
      c f = f ≫ eqToHom (freeObj_right F).symm := by
    simp [c, Linear.homCongr_apply]
  let t := ((tensorRegularHomEquiv h).trans c).trans e.symm
  have ht (x : M.carrier) : (t x).right = c (tensorRegularHomEquiv h x) :=
    (he _).symm.trans (e.apply_symm_apply _)
  refine ⟨sinkEnd F, freeEnd F, t, ?_, ?_⟩
  · intro a x
    apply e.injective
    rw [he, he, ht, Comma.comp_right, sinkEnd_right, ht]
    simp [hc, tensorRegularHomEquiv_smul]
  · intro b x
    apply e.injective
    rw [he, he, ht, Comma.comp_right, freeEnd_right, ht]
    simp [hc, F, tensorRegularHomEquiv_op_smul]

section

variable (hr : M.FiniteRight) (hs : M.rightDual.FiniteRight)

private abbrev dualTensor := M.rightDual.tensorFunctor (M.finiteLeft_rightDual_iff.mpr hr)

private abbrev dualReflection :=
  (M.rightDual.tensorAdjunction (M.finiteLeft_rightDual_iff.mpr hr) hs).commaSinkReflection

private abbrev dualSource := regularAtSource (dualTensor hr)

private abbrev doubleDualTensor :=
  M.rightDual.rightDual.tensorFunctor (M.rightDual.finiteLeft_rightDual_iff.mpr hs)

private def reflectedEnd :
    M.leftᵐᵒᵖ ≃+* End ((dualReflection hr hs).obj (dualSource hr)) := by
  let := normalEpiOfEpi (dualSource hr).hom
  refine (sourceEnd (dualTensor hr)).trans
    ((dualReflection hr hs).mapEndRingEquivOfBijective (dualSource hr) ?_)
  exact Adjunction.commaSinkReflection_map_bijective _

private def inclusion :
    ((dualReflection hr hs).obj (dualSource hr)).left ≅ (dualTensor hr).obj (of M.left M.left) :=
  haveI : IsIso (kernel.ι (dualSource hr).hom) :=
    kernel.ι_of_zero ((isZero_regularAtSource_right (dualTensor hr)).eq_of_tgt _ _)
  eqToIso (Adjunction.commaSinkReflection_obj_left _ (dualSource hr)) ≪≫
    asIso (kernel.ι (dualSource hr).hom) ≪≫
      (dualTensor hr).mapIso (eqToIso (regularAtSource_left (dualTensor hr)))

private theorem inclusion_natural (a : M.leftᵐᵒᵖ) :
    (reflectedEnd hr hs a).asHom.left ≫ (inclusion hr hs).hom =
      (inclusion hr hs).hom ≫ (dualTensor hr).map (regularEnd M.left a).asHom := by
  simp only [reflectedEnd, RingEquiv.trans_apply, Functor.mapEndRingEquivOfBijective_apply_asHom,
    dualReflection, Adjunction.commaSinkReflection_map_left,
    inclusion, Iso.trans_hom, eqToIso.hom, asIso_hom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, kernel.map, kernel.lift_ι_assoc,
    sourceEnd_left (dualTensor hr) a, Functor.mapIso_hom, Functor.map_comp, eqToHom_map,
    eqToHom_trans, Category.comp_id]

private def injectivePresentation :
    Presentation M ((dualReflection hr hs).obj (dualSource hr))
      (regularAtSource (doubleDualTensor hs)) := by
  let adj := M.tensorAdjunction h hr
  let i := inclusion hr hs
  let X := (dualReflection hr hs).obj (dualSource hr)
  let Y := regularAtSource (doubleDualTensor hs)
  have hz : IsZero Y.right := isZero_regularAtSource_right (doubleDualTensor hs)
  let e := (fst _ _).mapAddEquivOfBijective (X := X) (Y := Y)
    (fst_map_bijective_of_isTerminal hz.isTerminal hz.isTerminal)
  have he (f : X ⟶ Y) : e f = f.left := by
    simp only [e, Functor.mapAddEquivOfBijective_apply, fst_map]
  let j := eqToIso (regularAtSource_left (doubleDualTensor hs))
  let c : ((dualTensor hr).obj (of M.left M.left) ⟶ of M.right M.right) ≃+ (X.left ⟶ Y.left) :=
    (Linear.homCongr ℤ i.symm j.symm).toAddEquiv
  have hc (f : (dualTensor hr).obj (of M.left M.left) ⟶ of M.right M.right) :
      c f = i.hom ≫ f ≫ eqToHom (regularAtSource_left (doubleDualTensor hs)).symm := by
    simp [c, j, Linear.homCongr_apply]
  let d := (tensorRegularHomEquiv h).trans (adj.homAddEquiv _ _).symm
  refine ⟨reflectedEnd hr hs, sourceEnd (doubleDualTensor hs), (d.trans c).trans e.symm, ?_, ?_⟩
  · intro a x
    apply e.injective
    simp only [AddEquiv.trans_apply, e.apply_symm_apply]
    rw [he, Comma.comp_left, ← he, e.apply_symm_apply]
    simp only [hc, d, AddEquiv.trans_apply, tensorRegularHomEquiv_smul,
      Adjunction.homAddEquiv_symm_apply,
      Adjunction.homEquiv_naturality_left_symm]
    rw [← Category.assoc (reflectedEnd hr hs (MulOpposite.op a)).asHom.left,
      inclusion_natural hr hs]
    simp only [Category.assoc, i, dualTensor]
  · intro b x
    apply e.injective
    simp only [AddEquiv.trans_apply, e.apply_symm_apply]
    rw [he, Comma.comp_left, ← he, e.apply_symm_apply, sourceEnd_left]
    simp [hc, d, tensorRegularHomEquiv_op_smul,
      Adjunction.homEquiv_naturality_right_symm]

end

variable (hf : Finite (M.IndecomposableClasses h))

private theorem free_index (hP : Indecomposable (freeObj (M.tensorFunctor h))) :
    (indecomposableIndexEquiv h hf (toSkeleton ⟨_, hP⟩)).val = 1 := by
  have him := image_sinkReflection_indecomposableVectors
    (M.tensorAdjunction h (finiteRight_of_finite_indecomposable h hf))
    (M.finrank_tensorFunctor_obj h)
  rw [indecomposableIndexEquiv_toSkeleton, dimensionVector_freeObj,
    M.finrank_tensorFunctor_obj h, Module.finrank_self, mul_one,
    branchIndex_sinkReflection ((finite_indecomposableVectors hf).sep _)
      (sink_mem_indecomposableVectors _) him (by simp)]
  simp [TauCeti.DimensionSequence.sinkReflection]

private theorem reflected_source_index (hr : M.FiniteRight)
    (hi : Indecomposable
      ((M.tensorAdjunction h hr).commaSinkReflection.obj (regularAtSource (M.tensorFunctor h)))) :
    (indecomposableIndexEquiv _ ((finite_indecomposable_rightDual_iff h hr).mpr hf)
      (toSkeleton ⟨_, hi⟩)).val + 2 = Nat.card (M.IndecomposableClasses h) := by
  have hs := indecomposable_regularAtSource (M.tensorFunctor h)
  have hp := (indecomposableIndexEquiv_pos_iff_epi h hf hs).mpr inferInstance
  have hd := reflectionIndexEquiv_add_of_le h hf 1 (toSkeleton ⟨_, hs⟩) hp
  rw [reflectionIndexEquiv_apply, rightDualIterateIndecomposableEquiv_succ_apply h hf 0,
    rightDualIterateIndecomposableEquiv_zero] at hd
  have heq := rightDualIndecomposableEquiv_toSkeleton_of_epi h hr hs
  rw [← heq]
  exact (congrArg Nat.succ hd).trans
    (indecomposableIndexEquiv_add_one_eq_card_of_dimensionVector_eq_source h hf hs
      (dimensionVector_regularAtSource (M.tensorFunctor h)))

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
  have hp := indecomposable_freeObj ((rightDual^[k] M).tensorFunctor (hd k).1)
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
  have hx := (M.rightDual.tensorAdjunction h₁ hs).indecomposable_commaSinkReflection_obj_of_epi
    (indecomposable_regularAtSource (M.rightDual.tensorFunctor h₁))
  have hy := indecomposable_regularAtSource (M.rightDual.rightDual.tensorFunctor h₂)
  have ix := reflected_source_index h₁ hf₁ hs hx
  have iy := indecomposableIndexEquiv_add_one_eq_card_of_dimensionVector_eq_source h₂ hf₂ hy
    (dimensionVector_regularAtSource (M.rightDual.rightDual.tensorFunctor h₂))
  have iy' := iy.trans ((Nat.card_congr (rightDualIndecomposableEquiv h₁ hs)).symm.trans ix.symm)
  rw [Nat.card_congr (rightDualIndecomposableEquiv h hr), ← ix,
    Function.iterate_succ_apply, Function.iterate_succ_apply]
  exact compare_consecutive h₂ hf₂ _ (injectivePresentation h hr hs) hx hy rfl (Nat.succ.inj iy')

/-- A dimension sequence of finite left ranks along the right-dual orbit gives the
full certificate on the opposite arrow. The sequence length counts indecomposables,
so semilinear periodicity follows without a separate return isomorphism as input. -/
theorem isRankTwoCertificate_op_of_isDimensionSequence {l : List ℕ}
    (hl : DimensionSequence.IsDimensionSequence l)
    (hd : ∀ (i : ℕ) (hi : i < l.length), (rightDual^[i] M).FiniteLeft ∧
      l[i] = Module.finrank (rightDual^[i] M).left (rightDual^[i] M).carrier) :
    M.op.IsRankTwoCertificate l := by
  have hc := (isReflectionSequence_tensorFunctor hl.length_pos hd).card_indecomposable hl
  have hM : M.FiniteLeft := by
    simpa only [Function.iterate_zero_apply] using (hd 0 hl.length_pos).1
  have he := nonempty_iso_rightDualIterate_card hM
  rw [hc] at he
  exact (isRankTwoCertificate_op_iff M l).mpr ⟨hl, he, hd⟩

/-- For an arrow of finite length over a common central ring, a certificate for its
opposite is exactly a dimension sequence alternating the left and right ranks of the
original arrow, starting with the left rank. -/
theorem isRankTwoCertificate_op_iff_of_isFiniteLength (M : Arrow.{u}) (k : Type*) [CommRing k]
    [Algebra k M.left] [Algebra k M.right] [Module k M.carrier]
    [IsScalarTower k M.left M.carrier] [IsScalarTower k M.rightᵐᵒᵖ M.carrier]
    (hf : IsFiniteLength k M.carrier) (l : List ℕ) :
    M.op.IsRankTwoCertificate l ↔ DimensionSequence.IsDimensionSequence l ∧
      ∀ (n : ℕ) (hn : n < l.length),
        l[n] = if Even n then Module.finrank M.left M.carrier
          else Module.finrank M.rightᵐᵒᵖ M.carrier := by
  have ranks := M.finiteLeft_and_finrank_rightDualIterate k hf
  constructor
  · intro hc
    obtain ⟨hl, _, hd⟩ := (isRankTwoCertificate_op_iff M l).mp hc
    exact ⟨hl, fun n hn ↦ (hd n hn).2.trans (ranks n).2⟩
  · rintro ⟨hl, hd⟩
    exact isRankTwoCertificate_op_of_isDimensionSequence hl fun n hn ↦
      ⟨(ranks n).1, (hd n hn).trans (ranks n).2.symm⟩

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
