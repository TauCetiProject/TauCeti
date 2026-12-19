/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Induction.Idempotent

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.DividedPower.Basic

/-!
# Cyclotomic divided-power induction

The functor `Fᵢ^(m)` tensors with `R^Λ(β + mαᵢ)e(β,i^(m))`, then raises degrees by
`dᵢ choose(m,2)`. Its tensors therefore have degree `|b| + |x| + dᵢ choose(m,2)`.
The scalar map lands in the divided-power corner inside the fixed-content algebra,
so the output has precisely content `β + mαᵢ`.

In a common carrier universe at least as large as the universes of the vertex type and
coefficient ring, Frobenius reciprocity relates this functor to normalized divided-power
restriction
`Eᵢ^(m)`. The right adjoint is `Eᵢ^(m)` followed by the shift
`-dᵢ (m (1 - ⟨hᵢ,Λ - β⟩) + 2 choose(m,2))`. In particular the two normalized functors
are not asserted to be adjoint without this correction.

The construction uses `IsIdempotentElem.gradedInductionFunctor` and its adjunction
`IsIdempotentElem.gradedInductionAdjunction` for the degree-zero divided-power corner.

These constructions work over any commutative ring, for homogeneous parameters.
They do not require projectivity of the cyclotomic induction bimodule.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §6, for the cyclotomic single-strand normalization.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the nilHecke divided-power idempotent and projective normalization.
  With the project's idempotent and grading convention, the projective normalization raises
  degrees by `dᵢ choose(m,2)`.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open GradedModuleCat

universe u₁ u₂ v

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (β : I →₀ ℕ) (i : I) (m : ℕ)

/-- Ungraded cyclotomic divided-power induction, tensoring with the divided-power block ideal. -/
abbrev dividedPowerInductionFunctor :
    ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner ⥤
    ModuleCat.{max u₁ u₂ v} (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
      (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ) (β + Finsupp.single i m)).Corner :=
  IsIdempotentElem.Induction.functor
    (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m)
    (RingHomClass.toRingHom (contentDividedPowerInductionMap P Λ β i m))

/-- At the final divided-power idempotent, induction agrees with divided-power induction. -/
theorem idempotentInductionFunctor_dividedPowerIdempotent (i : I) (r : ℕ) :
    idempotentInductionFunctor.{u₁, u₂, v} P Λ β (Finsupp.single i r)
        (QuiverHeckeAlgebra.isIdempotentElem_dividedPowerIdempotent P
          (Finsupp.single i r).degree i) =
      dividedPowerInductionFunctor P Λ β i r := by
  apply IsIdempotentElem.Induction.functor_congr
  exact val_idempotentInductionMap_dividedPowerIdempotent P Λ β i r

variable [Fact P.IsHomogeneous]

/-- **Cyclotomic divided-power induction `Fᵢ^(m)`**: tensor with
`R^Λ(β + mαᵢ)e(β,i^(m))` and shift by `dᵢ choose(m,2)`. -/
abbrev gradedDividedPowerInductionFunctor :
    GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β) ⥤
      GradedModuleCat.{max u₁ u₂ v} (contentGradedPiece P Λ
        (n := β.degree + (Finsupp.single i m).degree) (β + Finsupp.single i m)) :=
  (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m).gradedInductionFunctor
    (contentDividedPowerConcatIdempotent_mem_contentGradedPiece P Λ β i m)
    (contentDividedPowerInductionMap P Λ β i m)
    (fun _ _ hx ↦ contentDividedPowerInductionMap_mem_grading P Λ β i m hx) ⋙
    shiftFunctor ((A.symmetrizer i : ℤ) * m.choose 2)

/-- A homogeneous tensor in `Fᵢ^(m)M` has its total degree raised by `dᵢ choose(m,2)`. -/
theorem tmul_mem_gradedDividedPowerInductionFunctor_obj_piece
    (M : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β))
    {p q : ℤ}
    {b : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
      (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ) (β + Finsupp.single i m)).Corner}
    {x : M} (hb : b ∈ contentGradedPiece P Λ (β + Finsupp.single i m) p)
    (hx : x ∈ M.grading.piece q) :
    (IsIdempotentElem.Induction.tmul
      (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m)
      (RingHomClass.toRingHom (contentDividedPowerInductionMap P Λ β i m)) b x :
        (gradedDividedPowerInductionFunctor P Λ β i m).obj M) ∈
      ((gradedDividedPowerInductionFunctor P Λ β i m).obj M).grading.piece
        (p + q + (A.symmetrizer i : ℤ) * m.choose 2) := by
  have ht := IsIdempotentElem.tmul_mem_gradedInductionObj_piece
    (𝒜 := contentGradedPiece P Λ (n := β.degree) β)
    (ℬ := contentGradedPiece P Λ (n := β.degree + (Finsupp.single i m).degree)
      (β + Finsupp.single i m))
    (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m)
    (contentDividedPowerConcatIdempotent_mem_contentGradedPiece P Λ β i m)
    (contentDividedPowerInductionMap P Λ β i m)
    (fun _ _ hx ↦ contentDividedPowerInductionMap_mem_grading P Λ β i m hx) M hb hx
  -- Rewrite the functor's object before inspecting the shifted grading.
  dsimp only [gradedDividedPowerInductionFunctor, Functor.comp_obj,
    IsIdempotentElem.gradedInductionFunctor]
  exact (mem_shiftObj_piece_iff _ _ _ _).2 (by
    simpa only [add_sub_cancel_right] using ht)

/-- Forgetting degrees, normalized divided-power induction is ungraded divided-power induction.
The normalization changes only the grading. -/
def gradedDividedPowerInductionFunctorCompToModuleCatIso :
    gradedDividedPowerInductionFunctor P Λ β i m ⋙ toModuleCat.{max u₁ u₂ v} ≅
      toModuleCat.{v} ⋙ dividedPowerInductionFunctor P Λ β i m :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

/-- The forward forgetful comparison preserves the underlying induced module. -/
@[simp]
theorem gradedDividedPowerInductionFunctorCompToModuleCatIso_hom_app_hom
    (M : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β)) :
    ((gradedDividedPowerInductionFunctorCompToModuleCatIso P Λ β i m).hom.app M).hom =
      LinearMap.id := (rfl)

/-- The inverse forgetful comparison preserves the underlying induced module. -/
@[simp]
theorem gradedDividedPowerInductionFunctorCompToModuleCatIso_inv_app_hom
    (M : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β)) :
    ((gradedDividedPowerInductionFunctorCompToModuleCatIso P Λ β i m).inv.app M).hom =
      LinearMap.id := (rfl)

/-! ### Frobenius reciprocity with normalized restriction -/

/-- The corner restriction along the divided-power induction map is normalized
`Eᵢ^(m)` with its restriction shift removed. The comparison preserves ambient vectors. -/
def gradedDividedPowerRestrictionShiftIso :
    (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m).gradedCornerFunctor
      (contentDividedPowerConcatIdempotent_mem_contentGradedPiece P Λ β i m) ⋙
      restrictScalars (contentDividedPowerInductionMap P Λ β i m)
        (fun _ _ hx ↦ contentDividedPowerInductionMap_mem_grading P Λ β i m hx) ≅
    gradedDividedPowerRestriction.{v} P Λ β i m ⋙
      shiftFunctor (-((A.symmetrizer i : ℤ) *
        (m * (1 - A.corootPairing Λ β i) + m.choose 2))) :=
  NatIso.ofComponents (fun M ↦ isoMk
    (M := (restrictScalars (contentDividedPowerInductionMap P Λ β i m)
      (fun _ _ hx ↦ contentDividedPowerInductionMap_mem_grading P Λ β i m hx)).obj
      ((isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m).gradedCornerObj
        (contentDividedPowerConcatIdempotent_mem_contentGradedPiece P Λ β i m) M))
    (N := ((gradedDividedPowerRestriction P Λ β i m).obj M).shiftObj
      (-((A.symmetrizer i : ℤ) * (m * (1 - A.corootPairing Λ β i) + m.choose 2))))
    (gradedDividedPowerRestrictionLinearEquiv P Λ β i m M) fun p x ↦ by
      rw [mem_shiftObj_piece_iff, mem_gradedDividedPowerRestriction_obj_piece_iff,
        gradedDividedPowerRestrictionInclusion_gradedDividedPowerRestrictionLinearEquiv]
      simp only [sub_neg_eq_add, add_sub_cancel_right]
      exact IsIdempotentElem.mem_gradedCornerObj_piece_iff
        (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m)
        (contentDividedPowerConcatIdempotent_mem_contentGradedPiece P Λ β i m) M) fun {X Y} f ↦ by
        ext x
        apply gradedDividedPowerRestriction_ext P Λ β i m Y
        simp only [GradedModuleCat.hom_comp, LinearMap.comp_apply, Functor.comp_map,
          hom_shiftFunctor_map]
        calc
          _ = _ :=
            gradedDividedPowerRestrictionInclusion_gradedDividedPowerRestrictionLinearEquiv
            P Λ β i m Y _
          _ = _ := congrArg Subtype.val
            (restrictScalars_map_hom_apply (contentDividedPowerInductionMap P Λ β i m)
              (fun _ _ hx ↦ contentDividedPowerInductionMap_mem_grading P Λ β i m hx) _ x)
          _ = f.hom x.val := IsIdempotentElem.coe_gradedCornerFunctor_map_hom_apply
            (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m)
            (contentDividedPowerConcatIdempotent_mem_contentGradedPiece P Λ β i m)
            f x
          _ = _ := congrArg f.hom
            (gradedDividedPowerRestrictionInclusion_gradedDividedPowerRestrictionLinearEquiv
          P Λ β i m X x).symm
          _ = _ := (gradedDividedPowerRestrictionInclusion_map P Λ β i m X f _).symm

omit [Fact P.IsHomogeneous] in
/-- The forward corner comparison is the existing divided-power linear equivalence. -/
@[simp]
theorem gradedDividedPowerRestrictionShiftIso_hom_app_hom
    (M : GradedModuleCat.{v} (contentGradedPiece P Λ
      (n := β.degree + (Finsupp.single i m).degree) (β + Finsupp.single i m))) :
    ((gradedDividedPowerRestrictionShiftIso P Λ β i m).hom.app M).hom =
      (gradedDividedPowerRestrictionLinearEquiv P Λ β i m M).toLinearMap := (rfl)

omit [Fact P.IsHomogeneous] in
/-- The inverse corner comparison is the inverse divided-power linear equivalence. -/
@[simp]
theorem gradedDividedPowerRestrictionShiftIso_inv_app_hom
    (M : GradedModuleCat.{v} (contentGradedPiece P Λ
      (n := β.degree + (Finsupp.single i m).degree) (β + Finsupp.single i m))) :
    ((gradedDividedPowerRestrictionShiftIso P Λ β i m).inv.app M).hom =
      (gradedDividedPowerRestrictionLinearEquiv P Λ β i m M).symm.toLinearMap := (rfl)

private def dividedPowerRightAdjointIso :
    (shiftFunctor (-((A.symmetrizer i : ℤ) * m.choose 2)) ⋙
      (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m).gradedCornerFunctor
        (contentDividedPowerConcatIdempotent_mem_contentGradedPiece P Λ β i m)) ⋙
      restrictScalars (contentDividedPowerInductionMap P Λ β i m)
        (fun _ _ hx ↦ contentDividedPowerInductionMap_mem_grading P Λ β i m hx) ≅
    gradedDividedPowerRestriction.{v} P Λ β i m ⋙
      shiftFunctor (-((A.symmetrizer i : ℤ) *
        (m * (1 - A.corootPairing Λ β i) + 2 * m.choose 2))) :=
  Functor.isoWhiskerRight
    ((isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m).gradedCornerShiftIso
      (contentDividedPowerConcatIdempotent_mem_contentGradedPiece P Λ β i m)
      (-((A.symmetrizer i : ℤ) * m.choose 2))) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (by
      exact restrictScalarsShiftIso
        (k := k)
        (A := (isIdempotentElem_mkAlgHom_contentIdempotent
          (P := P) (n := β.degree) (Λ := Λ) β).Corner)
        (B := (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m).Corner)
        (𝒜 := contentGradedPiece P Λ β)
        (ℬ := (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m).grading
          (contentGradedPiece P Λ (β + Finsupp.single i m)))
        (contentDividedPowerInductionMap P Λ β i m)
        (fun _ _ hx ↦ by
          exact contentDividedPowerInductionMap_mem_grading P Λ β i m hx) _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (gradedDividedPowerRestrictionShiftIso P Λ β i m) _ ≪≫
    Functor.associator _ _ _ ≪≫
    -- The final transport only identifies the sum of the two normalization shifts.
    Functor.isoWhiskerLeft _ (shiftFunctorAddIso _ _ _ ≪≫
      eqToIso (congrArg (shiftFunctor (𝒜 := contentGradedPiece P Λ β))
        (show -((A.symmetrizer i : ℤ) *
            (m * (1 - A.corootPairing Λ β i) + m.choose 2)) +
            -((A.symmetrizer i : ℤ) * m.choose 2) =
          -((A.symmetrizer i : ℤ) *
            (m * (1 - A.corootPairing Λ β i) + 2 * m.choose 2)) by ring)))

omit [Fact P.IsHomogeneous] in
private theorem dividedPowerRightAdjointIso_hom_app_hom
    (M : GradedModuleCat.{v} (contentGradedPiece P Λ
      (n := β.degree + (Finsupp.single i m).degree) (β + Finsupp.single i m))) :
    ((dividedPowerRightAdjointIso P Λ β i m).hom.app M).hom =
      (gradedDividedPowerRestrictionLinearEquiv P Λ β i m M).toLinearMap := by
  simp only [Functor.comp_obj, shiftFunctor_obj, dividedPowerRightAdjointIso,
    Functor.isoWhiskerLeft_trans, Iso.trans_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Iso.symm_hom, eqToIso.hom, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, eqToHom_app, Category.id_comp, GradedModuleCat.hom_comp,
    hom_shiftFunctorAddIso_hom_app, LinearMap.comp_id, hom_shiftFunctor_map,
    gradedDividedPowerRestrictionShiftIso_hom_app_hom, restrictScalarsShiftIso_hom_app_hom]
  erw [hom_eqToHom_shiftObj (contentGradedPiece P Λ β)
    ((gradedDividedPowerRestriction P Λ β i m).obj M) (by ring)]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply]
  erw [restrictScalars_map_hom_apply (contentDividedPowerInductionMap P Λ β i m)
    (fun _ _ hx ↦ contentDividedPowerInductionMap_mem_grading P Λ β i m hx)]
  -- The corner-shift component and the remaining linear maps are identities.
  simp only [IsIdempotentElem.gradedCornerShiftIso_hom_app_hom]
  rfl

omit [Fact P.IsHomogeneous] in
private theorem dividedPowerRightAdjointIso_inv_app_hom
    (M : GradedModuleCat.{v} (contentGradedPiece P Λ
      (n := β.degree + (Finsupp.single i m).degree) (β + Finsupp.single i m))) :
    ((dividedPowerRightAdjointIso P Λ β i m).inv.app M).hom =
      (gradedDividedPowerRestrictionLinearEquiv P Λ β i m M).symm.toLinearMap := by
  simp only [Functor.comp_obj, shiftFunctor_obj, dividedPowerRightAdjointIso,
    Functor.isoWhiskerLeft_trans, Iso.trans_inv, Functor.isoWhiskerLeft_inv, eqToIso.inv,
    Category.assoc, Functor.isoWhiskerRight_inv, Iso.symm_inv, NatTrans.comp_app,
    Functor.whiskerLeft_app, eqToHom_app, Functor.associator_inv_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.id_comp, GradedModuleCat.hom_comp,
    restrictScalarsShiftIso_inv_app_hom, hom_shiftFunctor_map,
    gradedDividedPowerRestrictionShiftIso_inv_app_hom, hom_shiftFunctorAddIso_inv_app,
    LinearMap.comp_id]
  erw [hom_eqToHom_shiftObj (contentGradedPiece P Λ β)
    ((gradedDividedPowerRestriction P Λ β i m).obj M) (by ring)]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply]
  erw [restrictScalars_map_hom_apply (contentDividedPowerInductionMap P Λ β i m)
    (fun _ _ hx ↦ contentDividedPowerInductionMap_mem_grading P Λ β i m hx)]
  -- The corner-shift component and the remaining linear maps are identities.
  simp only [IsIdempotentElem.gradedCornerShiftIso_inv_app_hom]
  rfl

/-- **Normalized divided-power Frobenius reciprocity**, in a common carrier universe at least
as large as those of the vertex type and coefficient ring. The right adjoint of `Fᵢ^(m)` is
`Eᵢ^(m)` shifted by `-dᵢ (m (1 - ⟨hᵢ,Λ - β⟩) + m(m-1))`. -/
def gradedDividedPowerInductionAdjunction :
    gradedDividedPowerInductionFunctor.{u₁, u₂, max u₁ u₂ v} P Λ β i m ⊣
      gradedDividedPowerRestriction P Λ β i m ⋙
        shiftFunctor (-((A.symmetrizer i : ℤ) *
          (m * (1 - A.corootPairing Λ β i) + 2 * m.choose 2))) :=
  ((IsIdempotentElem.gradedInductionAdjunction
    (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m)
    (contentDividedPowerConcatIdempotent_mem_contentGradedPiece P Λ β i m)
    (contentDividedPowerInductionMap P Λ β i m)
    (fun _ _ hx ↦ contentDividedPowerInductionMap_mem_grading P Λ β i m hx)).comp
      (shiftFunctorAdjunction _ ((A.symmetrizer i : ℤ) * m.choose 2))).ofNatIsoRight
        ((Functor.associator _ _ _).symm ≪≫ dividedPowerRightAdjointIso P Λ β i m)

section Evaluation

variable {P Λ β i m}
  {N : GradedModuleCat.{max u₁ u₂ v} (contentGradedPiece P Λ (n := β.degree) β)}
  {M : GradedModuleCat.{max u₁ u₂ v} (contentGradedPiece P Λ
    (n := β.degree + (Finsupp.single i m).degree) (β + Finsupp.single i m))}

/-- Normalized Frobenius reciprocity sends a map out of induction to evaluation on
`e ⊗ x`, read in the ambient module through the restriction inclusion. -/
theorem gradedDividedPowerRestrictionInclusion_gradedDividedPowerInductionAdjunction_homEquiv_apply
    (f : (gradedDividedPowerInductionFunctor P Λ β i m).obj N ⟶ M) (x : N) :
    gradedDividedPowerRestrictionInclusion P Λ β i m M
        (((gradedDividedPowerInductionAdjunction P Λ β i m).homEquiv N M f).hom x) =
      f.hom (IsIdempotentElem.Induction.tmul
        (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m)
        (RingHomClass.toRingHom (contentDividedPowerInductionMap P Λ β i m)) 1 x) := by
  rw [gradedDividedPowerInductionAdjunction, Adjunction.homEquiv_ofNatIsoRight_apply,
    GradedModuleCat.hom_comp, LinearMap.comp_apply]
  dsimp only [Functor.comp_obj]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_inv_app,
    Category.id_comp, dividedPowerRightAdjointIso_hom_app_hom]
  -- The remaining component is `isoMk` of the unchanged-vector comparison.
  change gradedDividedPowerRestrictionInclusion P Λ β i m M
    (gradedDividedPowerRestrictionLinearEquiv P Λ β i m M _) = _
  refine (gradedDividedPowerRestrictionInclusion_gradedDividedPowerRestrictionLinearEquiv
    P Λ β i m M _).trans ?_
  rw [Adjunction.comp_homEquiv, Equiv.trans_apply,
    IsIdempotentElem.coe_gradedInductionAdjunction_homEquiv_apply,
    hom_shiftFunctorAdjunction_homEquiv_apply]

/-- The inverse normalized Frobenius reciprocity map sends `be ⊗ x` to `b • g x`,
using the restriction inclusion to read `g x` in the ambient module. -/
theorem gradedDividedPowerInductionAdjunction_homEquiv_symm_apply_tmul
    (g : N ⟶ (gradedDividedPowerRestriction P Λ β i m ⋙
      shiftFunctor (-((A.symmetrizer i : ℤ) *
        (m * (1 - A.corootPairing Λ β i) + 2 * m.choose 2)))).obj M)
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
      (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ) (β + Finsupp.single i m)).Corner)
    (x : N) :
    (((gradedDividedPowerInductionAdjunction P Λ β i m).homEquiv N M).symm g).hom
        (IsIdempotentElem.Induction.tmul
          (isIdempotentElem_contentDividedPowerConcatIdempotent P Λ β i m)
          (RingHomClass.toRingHom (contentDividedPowerInductionMap P Λ β i m)) b x) =
      b • gradedDividedPowerRestrictionInclusion P Λ β i m M (g.hom x) := by
  rw [gradedDividedPowerInductionAdjunction, Adjunction.homEquiv_ofNatIsoRight_symm_apply,
    Adjunction.comp_homEquiv, Equiv.symm_trans_apply,
    hom_shiftFunctorAdjunction_homEquiv_symm_apply,
    IsIdempotentElem.gradedInductionAdjunction_homEquiv_symm_apply_tmul]
  dsimp only [Functor.comp_obj]
  simp only [GradedModuleCat.hom_comp, Iso.trans_inv, Iso.symm_inv,
    NatTrans.comp_app, Functor.associator_hom_app, Category.comp_id,
    dividedPowerRightAdjointIso_inv_app_hom]
  congr 1
  -- `isoMk` uses the inverse linear equivalence on its inverse component.
  exact coe_gradedDividedPowerRestrictionLinearEquiv_symm_apply P Λ β i m M (g.hom x)

end Evaluation

/-- In a common carrier universe at least as large as those of the vertex type and coefficient
ring, divided-power induction is a left adjoint, hence is right exact. -/
instance : (gradedDividedPowerInductionFunctor.{u₁, u₂, max u₁ u₂ v} P Λ β i m).IsLeftAdjoint :=
  ⟨_, ⟨gradedDividedPowerInductionAdjunction P Λ β i m⟩⟩

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
