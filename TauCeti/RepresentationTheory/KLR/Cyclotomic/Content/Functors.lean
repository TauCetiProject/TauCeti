/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.RootForm
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Grading
public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Corner
public import TauCeti.Algebra.Category.GradedModuleCat.RestrictScalars
public import TauCeti.RingTheory.Morita.Corner.Exact
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Cyclotomic restriction of modules

The ungraded restriction functor from `R^Λ(β + ν)`-modules to `R^Λ(β)`-modules
first takes the piece `e(β,ν)M`, then uses the initial-block scalar action. The
final block is forgotten. For `ν = αᵢ`, this is the unshifted cyclotomic functor
`Eᵢ`. It is exact over every commutative coefficient ring, for all parameters.
Projectivity of the induction bimodule is not needed for exactness of restriction.

Fixed-content algebras are corners of the strand-count algebra. Modules over the
total-content corner are inflated along its central compression map before taking
the block piece. Thus modules supported on other contents never enter the construction.

The same construction on graded modules, for the grading of the cyclotomic quotient, is
`gradedRestriction`: the idempotent `e(β,ν)` has degree zero, so `e(β,ν)M` is a graded
submodule, with degree-`p` piece `e(β,ν)Mₚ`. Forgetting the grading gives `restriction`, and
graded restriction is exact. The graded functor `Eᵢ`, `gradedColorRestriction`, is graded
restriction by one strand of colour `i` followed by the shift `⟨dᵢ(1 - ⟨hᵢ, Λ - β⟩)⟩`, where
`⟨hᵢ, Λ - β⟩ = Λᵢ - ∑ⱼ aᵢⱼ βⱼ` (`TauCeti.SymmetrizableDatum.corootPairing`). This is the
normalization of Kang–Kashiwara §6, chosen so that on Grothendieck groups the classes of `Eᵢ`
and of cyclotomic induction `Fᵢ` satisfy the commutation relation of the quantum group.

## Main definitions

* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.restriction`: ungraded restriction to the initial
  content block.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedRestriction`: graded restriction.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedColorRestriction`: the graded functor `Eᵢ`.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedRestrictionShiftIso`: graded restriction
  commutes with grading shifts.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.contentCastFunctor` and
  `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.contentCastEquivalence`: transport of graded modules
  between fixed-content quotients whose strand counts and contents agree propositionally.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedRestrictionCompToModuleCatIso` and
  `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedColorRestrictionCompToModuleCatIso`:
  forgetting the grading recovers ungraded restriction.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedCornerFunctorCompRestrictScalarsIso`: graded
  restriction is the graded corner functor at `e(β,ν)` followed by restriction of scalars along
  the induction map, the graded form of `cornerFunctorCompRestrictScalarsIso`.

## Main results

* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedRestriction_map_exact` and
  `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.gradedColorRestriction_map_exact`: graded
  restriction and `Eᵢ` are exact, over every commutative coefficient ring and for all parameters.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.1, for cyclotomic induction and restriction, and §6,
  for the shift of `Eᵢ`.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

universe v

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)
  (β ν : I →₀ ℕ)

/-- Restrict a fixed-content cyclotomic module to its initial content block, forgetting
the action of the final block. In particular, `ν = Finsupp.single i 1` gives unshifted
cyclotomic restriction by the colour `i`. -/
def restriction :
    ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner ⥤
    ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner :=
  ModuleCat.restrictScalars
      ((isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + ν))).toRingHom ⋙
    (isIdempotentElem_concatIdempotent P Λ β.degree ν.degree β ν).cornerFunctor ⋙
      ModuleCat.restrictScalars (contentInitialBlockMap P Λ β.degree ν.degree β ν).toRingHom

variable (M : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
  (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner)

/-- The additive inclusion of the restricted module into the original module. -/
def restrictionInclusion : (restriction P Λ β ν).obj M →+ M where
  toFun x := x.val
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The inclusion of the block piece is injective. -/
theorem restrictionInclusion_injective : Function.Injective (restrictionInclusion P Λ β ν M) :=
  Subtype.val_injective

/-- Elements of the restricted module are determined by their inclusion. -/
@[ext]
theorem restriction_ext {x y : (restriction P Λ β ν).obj M}
    (h : restrictionInclusion P Λ β ν M x = restrictionInclusion P Λ β ν M y) : x = y :=
  restrictionInclusion_injective P Λ β ν M h

/-- Construct an element of restriction from a vector fixed by the block idempotent. -/
def restrictionMk (x : M)
    (hx : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
      (concatIdempotent P Λ β.degree ν.degree β ν) • x = x) :
    (restriction P Λ β ν).obj M := by
  -- Restricting scalars preserves the carrier; the corner carrier is the idempotent image
  -- in the module inflated along compression. Its membership condition is being fixed.
  exact ⟨x, (IsIdempotentElem.mem_smul_top_iff_smul_eq_self
    (isIdempotentElem_concatIdempotent P Λ β.degree ν.degree β ν)
    (S := ℤ)).mpr hx⟩

/-- Including a constructed element recovers the original vector. -/
@[simp]
theorem restrictionInclusion_restrictionMk (x : M) (hx) :
    restrictionInclusion P Λ β ν M (restrictionMk P Λ β ν M x hx) = x := by
  rfl

/-- The inclusion of a restricted vector is fixed by the block idempotent. -/
@[simp]
theorem concatIdempotent_smul_restrictionInclusion (y : (restriction P Λ β ν).obj M) :
    (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
      (concatIdempotent P Λ β.degree ν.degree β ν) •
        restrictionInclusion P Λ β ν M y = restrictionInclusion P Λ β ν M y := by
  -- The scalar restrictions preserve carriers and the corner membership property.
  exact (IsIdempotentElem.mem_smul_top_iff_smul_eq_self
    (isIdempotentElem_concatIdempotent P Λ β.degree ν.degree β ν)
    (S := ℤ)).mp y.property

/-- The restricted module is exactly the fixed part of the block idempotent.
The compression regards that idempotent as an element of the total-content algebra. -/
@[simp]
theorem exists_restrictionInclusion_eq_iff (x : M) :
    (∃ y, restrictionInclusion P Λ β ν M y = x) ↔
      (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
        (concatIdempotent P Λ β.degree ν.degree β ν) • x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact concatIdempotent_smul_restrictionInclusion P Λ β ν M y
  · intro hx
    exact ⟨restrictionMk P Λ β ν M x hx, restrictionInclusion_restrictionMk P Λ β ν M x hx⟩

/-- Initial-block scalars act through the existing corner map and total-content compression. -/
@[simp]
theorem restrictionInclusion_smul
    (a : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner)
    (x : (restriction P Λ β ν).obj M) :
    restrictionInclusion P Λ β ν M (a • x) =
      (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
        (contentInitialBlockMap P Λ β.degree ν.degree β ν a).val •
          restrictionInclusion P Λ β ν M x := by
  -- Both restrictScalars actions are defined by applying their ring maps; corner smul
  -- applies the underlying corner element, and inclusion takes the subtype value.
  rfl

/-- Restriction acts on a homomorphism by restricting the same underlying additive map. -/
@[simp]
theorem restrictionInclusion_map
    {N : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).Corner}
    (f : M ⟶ N) (x : (restriction P Λ β ν).obj M) :
    restrictionInclusion P Λ β ν N ((restriction P Λ β ν).map f x) =
      f (restrictionInclusion P Λ β ν M x) := by
  -- Both scalar restrictions preserve underlying maps; only the corner map restricts
  -- the carrier, so its coercion lemma applies definitionally.
  exact IsIdempotentElem.coe_cornerFunctor_map_hom_apply
    (isIdempotentElem_concatIdempotent P Λ β.degree ν.degree β ν) _ x

/-- Restriction is the block piece at `e(β,ν)` of the total-content corner, restricted along the
initial-block map into that nested corner. This is the generic commutation of corners with
restriction of scalars, `IsIdempotentElem.cornerFunctorRestrictScalarsIso`, at the
total-content compression. -/
noncomputable def cornerFunctorCompRestrictScalarsIso :
    (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν).cornerFunctor.{v} ⋙
      ModuleCat.restrictScalars
        (RingHomClass.toRingHom (contentInductionMap P Λ β.degree ν.degree β ν)) ≅
        restriction P Λ β ν :=
  Functor.isoWhiskerLeft _ (ModuleCat.restrictScalarsComp'
      (contentInitialBlockMap P Λ β.degree ν.degree β ν).toRingHom
      ((isIdempotentElem_concatIdempotent P Λ β.degree ν.degree β ν).cornerMap
        (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
        ((isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
          (isMulCentral_mkAlgHom_contentIdempotent (β + ν))).toRingHom.toNonUnitalRingHom
        (contentConcatIdempotent_def P Λ β.degree ν.degree β ν).symm) _
      (RingHom.ext fun x ↦ Subtype.ext
        ((val_contentInductionMap_apply P Λ β.degree ν.degree β ν x).trans
          (IsIdempotentElem.val_cornerMap
            (isIdempotentElem_concatIdempotent P Λ β.degree ν.degree β ν)
            (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
            ((isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
              (isMulCentral_mkAlgHom_contentIdempotent (β + ν))).toRingHom.toNonUnitalRingHom
            (contentConcatIdempotent_def P Λ β.degree ν.degree β ν).symm
            (contentInitialBlockMap P Λ β.degree ν.degree β ν x)).symm))) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (IsIdempotentElem.cornerFunctorRestrictScalarsIso _ _ _ _) _ ≪≫
    Functor.associator _ _ _

variable {M} in
/-- The comparison `cornerFunctorCompRestrictScalarsIso` keeps underlying vectors. Not `@[simp]`:
the types in its left-hand side mention composite functors, which `simp` unfolds. -/
theorem restrictionInclusion_cornerFunctorCompRestrictScalarsIso_hom_app_apply
    (x : ((isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν).cornerFunctor ⋙
      ModuleCat.restrictScalars
        (RingHomClass.toRingHom (contentInductionMap P Λ β.degree ν.degree β ν))).obj M) :
    restrictionInclusion P Λ β ν M ((cornerFunctorCompRestrictScalarsIso P Λ β ν).hom.app M x) =
      x.val :=
  -- The scalar-restriction comparisons and associators are identities on underlying vectors.
  IsIdempotentElem.coe_cornerFunctorRestrictScalarsIso_hom_app_apply
    (isIdempotentElem_concatIdempotent P Λ β.degree ν.degree β ν)
    (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
    ((isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + ν))).toRingHom
    (contentConcatIdempotent_def P Λ β.degree ν.degree β ν).symm M x

variable {M} in
/-- The inverse of `cornerFunctorCompRestrictScalarsIso` keeps underlying vectors. Not `@[simp]`,
for the same reason. -/
theorem coe_cornerFunctorCompRestrictScalarsIso_inv_app_apply
    (x : (restriction P Λ β ν).obj M) :
    ((cornerFunctorCompRestrictScalarsIso P Λ β ν).inv.app M x).val =
      restrictionInclusion P Λ β ν M x :=
  IsIdempotentElem.coe_cornerFunctorRestrictScalarsIso_inv_app_apply
    (isIdempotentElem_concatIdempotent P Λ β.degree ν.degree β ν)
    (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
    ((isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + ν))).toRingHom
    (contentConcatIdempotent_def P Λ β.degree ν.degree β ν).symm M x

/-- Restriction is additive on morphisms. -/
instance : (restriction P Λ β ν).Additive := by
  unfold restriction
  infer_instance

/-- Cyclotomic restriction is left exact over an arbitrary commutative coefficient ring. -/
instance : Limits.PreservesFiniteLimits (restriction P Λ β ν) := by
  unfold restriction
  infer_instance

/-- Cyclotomic restriction is right exact over an arbitrary commutative coefficient ring. -/
instance : Limits.PreservesFiniteColimits (restriction P Λ β ν) := by
  unfold restriction
  infer_instance

/-! ### Graded restriction -/

section Graded

open GradedModuleCat
open scoped Pointwise

/-- The graded counterpart of `restriction`: restrict a graded fixed-content cyclotomic module to
its initial content block, keeping the grading. Its degree-`p` piece is `e(β,ν)Mₚ`. The grading of
the cyclotomic quotient is used for all parameters; it is a grading of the algebra when
the parameters are homogeneous. -/
def gradedRestriction :
    GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν)) ⥤
      GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β) :=
  restrictScalars
      ((isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + ν)))
      (fun _ _ ha ↦ compressAlgHom_mkAlgHom_contentIdempotent_mem_contentGradedPiece P Λ _ ha) ⋙
    (isIdempotentElem_concatIdempotent P Λ β.degree ν.degree β ν).gradedCornerFunctor
      (concatIdempotent_mem_gradedPiece P Λ β ν) ⋙
    restrictScalars (contentInitialBlockMap P Λ β.degree ν.degree β ν)
      (fun _ _ ha ↦ (IsIdempotentElem.mem_grading_iff _ _ _ _).2
        ((mem_concatGradedPiece_iff P Λ β ν _ _).1
          (contentInitialBlockMap_mem_concatGradedPiece P Λ (m := ν.degree) β ν ha)))

variable (M : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν)))

/-- The additive inclusion of the graded restriction of `M` into `M`. -/
def gradedRestrictionInclusion : (gradedRestriction P Λ β ν).obj M →+ M where
  toFun x := x.val
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The inclusion of the graded restriction is injective. -/
theorem gradedRestrictionInclusion_injective :
    Function.Injective (gradedRestrictionInclusion P Λ β ν M) :=
  Subtype.val_injective

/-- Elements of the graded restriction are determined by their inclusion. -/
@[ext]
theorem gradedRestriction_ext {x y : (gradedRestriction P Λ β ν).obj M}
    (h : gradedRestrictionInclusion P Λ β ν M x = gradedRestrictionInclusion P Λ β ν M y) :
    x = y :=
  gradedRestrictionInclusion_injective P Λ β ν M h

/-- The homogeneous elements of degree `p` of the graded restriction are the vectors of `e(β,ν)M`
of degree `p` in `M`. -/
@[simp]
theorem mem_gradedRestriction_obj_piece_iff {p : ℤ} (x : (gradedRestriction P Λ β ν).obj M) :
    x ∈ ((gradedRestriction P Λ β ν).obj M).grading.piece p ↔
      gradedRestrictionInclusion P Λ β ν M x ∈ M.grading.piece p :=
  IsIdempotentElem.mem_gradedCornerObj_piece_iff
    (isIdempotentElem_concatIdempotent P Λ β.degree ν.degree β ν)
    (concatIdempotent_mem_gradedPiece P Λ β ν) _

/-- Construct an element of the graded restriction from a vector fixed by the block
idempotent. -/
def gradedRestrictionMk (x : M)
    (hx : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
      (concatIdempotent P Λ β.degree ν.degree β ν) • x = x) :
    (gradedRestriction P Λ β ν).obj M :=
  -- The carrier is the idempotent image in the module inflated along compression; its
  -- membership condition is being fixed.
  ⟨x, (isIdempotentElem_concatIdempotent P Λ β.degree ν.degree β ν).mem_smul_top_iff_smul_eq_self.2
    hx⟩

/-- Including a constructed element recovers the original vector. -/
@[simp]
theorem gradedRestrictionInclusion_gradedRestrictionMk (x : M) (hx) :
    gradedRestrictionInclusion P Λ β ν M (gradedRestrictionMk P Λ β ν M x hx) = x :=
  (rfl)

/-- The inclusion of a vector of the graded restriction is fixed by the block idempotent. -/
@[simp]
theorem concatIdempotent_smul_gradedRestrictionInclusion (y : (gradedRestriction P Λ β ν).obj M) :
    (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
      (concatIdempotent P Λ β.degree ν.degree β ν) •
        gradedRestrictionInclusion P Λ β ν M y = gradedRestrictionInclusion P Λ β ν M y :=
  (isIdempotentElem_concatIdempotent P Λ β.degree ν.degree β ν).smul_eq_self_of_mem_smul_top
    y.property

/-- The graded restriction is exactly the fixed part of the block idempotent. -/
@[simp]
theorem exists_gradedRestrictionInclusion_eq_iff (x : M) :
    (∃ y, gradedRestrictionInclusion P Λ β ν M y = x) ↔
      (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
        (concatIdempotent P Λ β.degree ν.degree β ν) • x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact concatIdempotent_smul_gradedRestrictionInclusion P Λ β ν M y
  · intro hx
    exact ⟨gradedRestrictionMk P Λ β ν M x hx,
      gradedRestrictionInclusion_gradedRestrictionMk P Λ β ν M x hx⟩

/-- Initial-block scalars act on the graded restriction through the corner map and the
total-content compression. -/
@[simp]
theorem gradedRestrictionInclusion_smul
    (a : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner)
    (x : (gradedRestriction P Λ β ν).obj M) :
    gradedRestrictionInclusion P Λ β ν M (a • x) =
      (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := β.degree + ν.degree) (Λ := Λ) (β + ν)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
        (contentInitialBlockMap P Λ β.degree ν.degree β ν a).val •
          gradedRestrictionInclusion P Λ β ν M x := by
  -- Both restrictScalars actions apply their algebra maps; corner smul applies the
  -- underlying corner element, and inclusion takes the subtype value.
  rfl

/-- Graded restriction acts on a morphism by restricting the same underlying map. -/
@[simp]
theorem gradedRestrictionInclusion_map {N : GradedModuleCat.{v}
      (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν))}
    (f : M ⟶ N) (x : (gradedRestriction P Λ β ν).obj M) :
    gradedRestrictionInclusion P Λ β ν N (((gradedRestriction P Λ β ν).map f).hom x) =
      f.hom (gradedRestrictionInclusion P Λ β ν M x) :=
  (rfl)

/-- Forgetting the grading, the graded restriction of `M` is the ungraded restriction of `M`. -/
def gradedRestrictionObjLinearEquiv :
    (gradedRestriction P Λ β ν).obj M ≃ₗ[(isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner]
      (restriction P Λ β ν).obj (toModuleCat.obj M) where
  toFun x := restrictionMk P Λ β ν _ x.val
    ((isIdempotentElem_concatIdempotent P Λ β.degree ν.degree β ν).smul_eq_self_of_mem_smul_top
      x.property)
  invFun y := ⟨restrictionInclusion P Λ β ν _ y,
    (isIdempotentElem_concatIdempotent P Λ β.degree ν.degree β ν).mem_smul_top_iff_smul_eq_self.2
      (concatIdempotent_smul_restrictionInclusion P Λ β ν _ y)⟩
  -- Scalar restriction preserves carriers and defines smul through the same algebra maps
  -- in the graded and ungraded functors. Both corners act through the ambient element.
  -- The maps preserve subtype values, so the inverse laws reduce by proof irrelevance.
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The comparison with ungraded restriction does not change the underlying vector. -/
@[simp]
theorem restrictionInclusion_gradedRestrictionObjLinearEquiv
    (x : (gradedRestriction P Λ β ν).obj M) :
    restrictionInclusion P Λ β ν _ (gradedRestrictionObjLinearEquiv P Λ β ν M x) =
      gradedRestrictionInclusion P Λ β ν M x :=
  (rfl)

/-- The inverse comparison with ungraded restriction does not change the underlying vector. -/
@[simp]
theorem gradedRestrictionInclusion_gradedRestrictionObjLinearEquiv_symm
    (y : (restriction P Λ β ν).obj (toModuleCat.obj M)) :
    gradedRestrictionInclusion P Λ β ν M ((gradedRestrictionObjLinearEquiv P Λ β ν M).symm y) =
      restrictionInclusion P Λ β ν _ y :=
  (rfl)

/-- The graded restriction of `M` is the fixed part `e(β,ν) • ⊤` of `M` inflated along the
total-content compression, without changing underlying vectors. This lets constructions on
idempotent images, such as `TauCeti.smulTopPiLinearEquiv`, be applied to graded restriction
outside this module. -/
def gradedRestrictionObjAddEquivSmulTop :
    (gradedRestriction P Λ β ν).obj M ≃+ ↥(concatIdempotent P Λ β.degree ν.degree β ν •
      (⊤ : Submodule k ((restrictScalars
        ((isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
          (isMulCentral_mkAlgHom_contentIdempotent (β + ν)))
        (fun _ _ ha ↦ compressAlgHom_mkAlgHom_contentIdempotent_mem_contentGradedPiece
          P Λ _ ha)).obj M))) :=
  -- The carrier of graded restriction is this idempotent image.
  AddEquiv.refl _

/-- The comparison with the idempotent image does not change the underlying vector. -/
@[simp]
theorem coe_gradedRestrictionObjAddEquivSmulTop_apply (x : (gradedRestriction P Λ β ν).obj M) :
    Subtype.val (gradedRestrictionObjAddEquivSmulTop P Λ β ν M x) =
      gradedRestrictionInclusion P Λ β ν M x :=
  (rfl)

/-- The inverse comparison with the idempotent image does not change the underlying vector. -/
@[simp]
theorem gradedRestrictionInclusion_gradedRestrictionObjAddEquivSmulTop_symm_apply
    (y : ↥(concatIdempotent P Λ β.degree ν.degree β ν •
      (⊤ : Submodule k ((restrictScalars
        ((isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
          (isMulCentral_mkAlgHom_contentIdempotent (β + ν)))
        (fun _ _ ha ↦ compressAlgHom_mkAlgHom_contentIdempotent_mem_contentGradedPiece
          P Λ _ ha)).obj M)))) :
    gradedRestrictionInclusion P Λ β ν M ((gradedRestrictionObjAddEquivSmulTop P Λ β ν M).symm y) =
      Subtype.val y :=
  (rfl)

/-- Graded restriction followed by forgetting the grading is ungraded restriction. -/
def gradedRestrictionCompToModuleCatIso :
    gradedRestriction P Λ β ν ⋙ toModuleCat.{v} ≅ toModuleCat.{v} ⋙ restriction P Λ β ν :=
  NatIso.ofComponents (fun M ↦ (gradedRestrictionObjLinearEquiv P Λ β ν M).toModuleIso)
    fun {X _} f ↦ by
      ext x
      apply restriction_ext
      exact (restrictionInclusion_map P Λ β ν (toModuleCat.obj X) (toModuleCat.map f)
        (gradedRestrictionObjLinearEquiv P Λ β ν X x)).symm

/-- The components of the comparison are the linear equivalences
`gradedRestrictionObjLinearEquiv`. -/
@[simp]
theorem gradedRestrictionCompToModuleCatIso_hom_app :
    (gradedRestrictionCompToModuleCatIso P Λ β ν).hom.app M =
      (gradedRestrictionObjLinearEquiv P Λ β ν M).toModuleIso.hom :=
  NatIso.ofComponents_hom_app _ _ M

/-- The inverse components of the comparison are the inverse linear equivalences. -/
@[simp]
theorem gradedRestrictionCompToModuleCatIso_inv_app :
    (gradedRestrictionCompToModuleCatIso P Λ β ν).inv.app M =
      (gradedRestrictionObjLinearEquiv P Λ β ν M).toModuleIso.inv :=
  NatIso.ofComponents_inv_app _ _ M

/-- The graded block piece at `e(β,ν)` of the total-content corner, restricted along the
induction map, has the same vectors as graded restriction. -/
private def gradedCornerRestrictionLinearEquiv :
    ((isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν).gradedCornerFunctor
        (contentConcatIdempotent_mem_contentGradedPiece P Λ β ν) ⋙
      restrictScalars (contentInductionMap P Λ β.degree ν.degree β ν)
        (fun _ _ hx ↦ contentInductionMap_mem_grading P Λ β ν hx)).obj M ≃ₗ[
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := β.degree) (Λ := Λ) β).Corner]
      (gradedRestriction P Λ β ν).obj M := by
  let g := (IsIdempotentElem.gradedCornerRestrictScalarsLinearEquiv
      (isIdempotentElem_concatIdempotent P Λ β.degree ν.degree β ν)
      (concatIdempotent_mem_gradedPiece P Λ β ν)
      (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
      ((isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + ν)))
      (fun _ _ ha ↦ compressAlgHom_mkAlgHom_contentIdempotent_mem_contentGradedPiece P Λ _ ha)
      (contentConcatIdempotent_def P Λ β.degree ν.degree β ν).symm M).symm
  refine
    { toFun := fun x ↦ g x
      invFun := fun y ↦ g.symm y
      map_add' := fun x y ↦ g.map_add x y
      left_inv := fun x ↦ g.symm_apply_apply x
      right_inv := fun y ↦ g.apply_symm_apply y
      map_smul' := fun a x ↦ ?_ }
  apply gradedRestriction_ext P Λ β ν M
  have hg (z) : (g z).val = z.val :=
    IsIdempotentElem.coe_gradedCornerRestrictScalarsLinearEquiv_symm_apply _ _ _ _ _ _ _ z
  let c := (isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
    (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
    (contentInitialBlockMap P Λ β.degree ν.degree β ν a).val
  exact (hg (a • x)).trans <|
    (IsIdempotentElem.Corner.coe_smul (M := M) _ _ _).trans <|
      (congrArg (fun d ↦ @SMul.smul _ M _ d x.val)
        (val_contentInductionMap_apply P Λ β.degree ν.degree β ν a)).trans <|
          ((gradedRestrictionInclusion_smul P Λ β ν M a _).trans
            (congrArg (fun z : M ↦ c • z) (hg x))).symm

variable {M} in
private theorem gradedRestrictionInclusion_gradedCornerRestrictionLinearEquiv
    (x : ((isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν).gradedCornerFunctor
        (contentConcatIdempotent_mem_contentGradedPiece P Λ β ν) ⋙
      restrictScalars (contentInductionMap P Λ β.degree ν.degree β ν)
        (fun _ _ hx ↦ contentInductionMap_mem_grading P Λ β ν hx)).obj M) :
    gradedRestrictionInclusion P Λ β ν M (gradedCornerRestrictionLinearEquiv P Λ β ν M x) =
      Subtype.val x :=
  IsIdempotentElem.coe_gradedCornerRestrictScalarsLinearEquiv_symm_apply
      (isIdempotentElem_concatIdempotent P Λ β.degree ν.degree β ν)
      (concatIdempotent_mem_gradedPiece P Λ β ν)
      (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
      ((isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + ν)))
      (fun _ _ ha ↦ compressAlgHom_mkAlgHom_contentIdempotent_mem_contentGradedPiece P Λ _ ha)
      (contentConcatIdempotent_def P Λ β.degree ν.degree β ν).symm M x

variable {M} in
private theorem coe_gradedCornerRestrictionLinearEquiv_symm_apply
    (y : (gradedRestriction P Λ β ν).obj M) :
    Subtype.val ((gradedCornerRestrictionLinearEquiv P Λ β ν M).symm y) =
      gradedRestrictionInclusion P Λ β ν M y :=
  IsIdempotentElem.coe_gradedCornerRestrictScalarsLinearEquiv_apply
      (isIdempotentElem_concatIdempotent P Λ β.degree ν.degree β ν)
      (concatIdempotent_mem_gradedPiece P Λ β ν)
      (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
      ((isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + ν)))
      (fun _ _ ha ↦ compressAlgHom_mkAlgHom_contentIdempotent_mem_contentGradedPiece P Λ _ ha)
      (contentConcatIdempotent_def P Λ β.degree ν.degree β ν).symm M y

/-- Graded restriction is the graded block piece at `e(β,ν)` of the total-content corner,
restricted along the induction map into that nested corner. This is the graded form of
`cornerFunctorCompRestrictScalarsIso`. -/
def gradedCornerFunctorCompRestrictScalarsIso :
    (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν).gradedCornerFunctor.{v}
        (contentConcatIdempotent_mem_contentGradedPiece P Λ β ν) ⋙
      restrictScalars (contentInductionMap P Λ β.degree ν.degree β ν)
        (fun _ _ hx ↦ contentInductionMap_mem_grading P Λ β ν hx) ≅
      gradedRestriction P Λ β ν :=
  NatIso.ofComponents
    (fun M ↦ isoMk (gradedCornerRestrictionLinearEquiv P Λ β ν M) fun _ x ↦ by
      rw [mem_gradedRestriction_obj_piece_iff,
        gradedRestrictionInclusion_gradedCornerRestrictionLinearEquiv]
      exact IsIdempotentElem.mem_gradedCornerObj_piece_iff
        (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
        (contentConcatIdempotent_mem_contentGradedPiece P Λ β ν) M)
    fun _ ↦ GradedModuleCat.hom_ext (LinearMap.ext fun _ ↦ gradedRestriction_ext P Λ β ν _ (by
      simp only [GradedModuleCat.hom_comp, LinearMap.comp_apply, isoMk_hom_hom,
        LinearEquiv.coe_toLinearMap, gradedRestrictionInclusion_map,
        gradedRestrictionInclusion_gradedCornerRestrictionLinearEquiv, Functor.comp_map]
      -- Restriction of scalars keeps the underlying map (`restrictScalars_map_hom_apply`), but its
      -- argument type is stated through the composite functor, so `simp` cannot rewrite with it.
      exact IsIdempotentElem.coe_gradedCornerFunctor_map_hom_apply _
        (contentConcatIdempotent_mem_contentGradedPiece P Λ β ν) _ _))

variable {M} in
/-- The comparison `gradedCornerFunctorCompRestrictScalarsIso` keeps underlying vectors. Not
`@[simp]`: the types in its left-hand side mention composite functors, which `simp` unfolds. -/
theorem gradedRestrictionInclusion_gradedCornerFunctorCompRestrictScalarsIso_hom_app_apply
    (x : ((isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν).gradedCornerFunctor
        (contentConcatIdempotent_mem_contentGradedPiece P Λ β ν) ⋙
      restrictScalars (contentInductionMap P Λ β.degree ν.degree β ν)
        (fun _ _ hx ↦ contentInductionMap_mem_grading P Λ β ν hx)).obj M) :
    gradedRestrictionInclusion P Λ β ν M
        (((gradedCornerFunctorCompRestrictScalarsIso P Λ β ν).hom.app M).hom x) =
      Subtype.val x :=
  -- The component is `isoMk` of `gradedCornerRestrictionLinearEquiv`.
  gradedRestrictionInclusion_gradedCornerRestrictionLinearEquiv P Λ β ν x

variable {M} in
/-- The inverse of `gradedCornerFunctorCompRestrictScalarsIso` keeps underlying vectors. Not
`@[simp]`, for the same reason. -/
theorem coe_gradedCornerFunctorCompRestrictScalarsIso_inv_app_apply
    (x : (gradedRestriction P Λ β ν).obj M) :
    Subtype.val (((gradedCornerFunctorCompRestrictScalarsIso P Λ β ν).inv.app M).hom x) =
      gradedRestrictionInclusion P Λ β ν M x :=
  -- The component is `isoMk` of `gradedCornerRestrictionLinearEquiv`.
  coe_gradedCornerRestrictionLinearEquiv_symm_apply P Λ β ν x

instance : (gradedRestriction.{v} P Λ β ν).Additive := by
  unfold gradedRestriction
  infer_instance

/-- Graded restriction preserves finiteness over `k`. -/
instance [Module.Finite k M] :
    Module.Finite k ((gradedRestriction.{v} P Λ β ν).obj M) := by
  unfold gradedRestriction
  dsimp only [Functor.comp_obj]
  infer_instance

/-- Graded restriction preserves exact sequences over every commutative coefficient ring. -/
theorem gradedRestriction_map_exact {S : ShortComplex (GradedModuleCat.{v}
    (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν)))} (hS : S.Exact) :
    (S.map (gradedRestriction P Λ β ν)).Exact :=
  map_exact_of_compToModuleCatIso (gradedRestrictionCompToModuleCatIso P Λ β ν) hS

/-- Graded restriction is left exact. -/
instance : Limits.PreservesFiniteLimits (gradedRestriction.{v} P Λ β ν) :=
  (preservesFiniteLimitsAndColimits_of_compToModuleCatIso
    (gradedRestrictionCompToModuleCatIso P Λ β ν)).1

/-- Graded restriction is right exact. -/
instance : Limits.PreservesFiniteColimits (gradedRestriction.{v} P Λ β ν) :=
  (preservesFiniteLimitsAndColimits_of_compToModuleCatIso
    (gradedRestrictionCompToModuleCatIso P Λ β ν)).2

section Shift

variable (s : ℤ)

/-- The comparison of the graded restrictions of `X⟨s⟩` and `X` through ungraded restriction does
not change underlying vectors. -/
private theorem gradedRestrictionInclusion_shiftLinearEquiv_apply
    (X : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν)))
    (x : (gradedRestriction P Λ β ν).obj (X.shiftObj s)) :
    gradedRestrictionInclusion P Λ β ν X
        (((gradedRestrictionObjLinearEquiv P Λ β ν (X.shiftObj s)).trans
          (gradedRestrictionObjLinearEquiv P Λ β ν X).symm) x) =
      gradedRestrictionInclusion P Λ β ν (X.shiftObj s) x :=
  -- `rw` cannot rewrite here: `X` and `X.shiftObj s` agree only after unfolding the shift.
  (congrArg _ (LinearEquiv.trans_apply x)).trans
    ((gradedRestrictionInclusion_gradedRestrictionObjLinearEquiv_symm P Λ β ν X _).trans
      (restrictionInclusion_gradedRestrictionObjLinearEquiv P Λ β ν (X.shiftObj s) x))

/-- Graded restriction commutes with grading shifts. The components are the comparisons with
ungraded restriction, which does not see the grading. -/
def gradedRestrictionShiftIso :
    shiftFunctor s ⋙ gradedRestriction.{v} P Λ β ν ≅
      gradedRestriction.{v} P Λ β ν ⋙ shiftFunctor s :=
  NatIso.ofComponents (fun X ↦ isoMk ((gradedRestrictionObjLinearEquiv P Λ β ν (X.shiftObj s)).trans
      (gradedRestrictionObjLinearEquiv P Λ β ν X).symm) fun _ _ ↦ by
        simp [gradedRestrictionInclusion_shiftLinearEquiv_apply]) fun _ ↦ by
    ext
    apply gradedRestriction_ext
    simp [gradedRestrictionInclusion_shiftLinearEquiv_apply]

/-- The components of `gradedRestrictionShiftIso` do not change underlying vectors. Not `@[simp]`:
the types in its left-hand side mention composite functors, which `simp` unfolds. -/
theorem gradedRestrictionInclusion_gradedRestrictionShiftIso_hom_app
    (X : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν)))
    (x : (gradedRestriction P Λ β ν).obj (X.shiftObj s)) :
    gradedRestrictionInclusion P Λ β ν X (((gradedRestrictionShiftIso P Λ β ν s).hom.app X).hom x) =
      gradedRestrictionInclusion P Λ β ν (X.shiftObj s) x := by
  simp only [gradedRestrictionShiftIso, NatIso.ofComponents_hom_app, isoMk_hom_hom]
  exact gradedRestrictionInclusion_shiftLinearEquiv_apply P Λ β ν s X x

/-- The inverse components of `gradedRestrictionShiftIso` do not change underlying vectors. Not
`@[simp]`, for the same reason. -/
theorem gradedRestrictionInclusion_gradedRestrictionShiftIso_inv_app
    (X : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree + ν.degree) (β + ν)))
    (y : (gradedRestriction P Λ β ν).obj X) :
    gradedRestrictionInclusion P Λ β ν (X.shiftObj s)
        (((gradedRestrictionShiftIso P Λ β ν s).inv.app X).hom y) =
      gradedRestrictionInclusion P Λ β ν X y := by
  simp only [gradedRestrictionShiftIso, NatIso.ofComponents_inv_app, isoMk_inv_hom]
  -- `rw` cannot rewrite here: `X` and `X.shiftObj s` agree only after unfolding the shift.
  exact (congrArg _ ((LinearEquiv.symm_trans_apply y).trans
      (congrArg _ (DFunLike.congr_fun (LinearEquiv.symm_symm _) y)))).trans
    ((gradedRestrictionInclusion_gradedRestrictionObjLinearEquiv_symm P Λ β ν
      (X.shiftObj s) _).trans (restrictionInclusion_gradedRestrictionObjLinearEquiv P Λ β ν X y))

end Shift

/-! ### The graded functor `Eᵢ` -/

variable (i : I)

/-- **The graded cyclotomic functor `Eᵢ`**, from graded `R^Λ(β + αᵢ)`-modules to graded
`R^Λ(β)`-modules: graded restriction `M ↦ e(β,i)M` followed by the shift
`⟨dᵢ(1 - ⟨hᵢ, Λ - β⟩)⟩`. On classes it multiplies restriction by `qᵢ^(1 - ⟨hᵢ, Λ - β⟩)`; this is
the normalization of Kang–Kashiwara §6. -/
@[expose]
def gradedColorRestriction :
    GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree + (Finsupp.single i 1).degree)
      (β + Finsupp.single i 1)) ⥤ GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree) β) :=
  gradedRestriction P Λ β (Finsupp.single i 1) ⋙
    shiftFunctor (A.symmetrizer i * (1 - A.corootPairing Λ β i))

/-- `Eᵢ` is graded restriction followed by the shift `⟨dᵢ(1 - ⟨hᵢ, Λ - β⟩)⟩`. -/
theorem gradedColorRestriction_def :
    gradedColorRestriction.{v} P Λ β i = gradedRestriction P Λ β (Finsupp.single i 1) ⋙
      shiftFunctor (A.symmetrizer i * (1 - A.corootPairing Λ β i)) :=
  (rfl)

/-- `Eᵢ M` is the graded restriction `e(β,i)M`, shifted by `dᵢ(1 - ⟨hᵢ, Λ - β⟩)`. -/
theorem gradedColorRestriction_obj
    (M : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree + (Finsupp.single i 1).degree)
      (β + Finsupp.single i 1))) :
    (gradedColorRestriction P Λ β i).obj M =
      ((gradedRestriction P Λ β (Finsupp.single i 1)).obj M).shiftObj
        (A.symmetrizer i * (1 - A.corootPairing Λ β i)) :=
  (rfl)

/-- Forgetting the grading, `Eᵢ` is the ungraded restriction by the colour `i`: the shift does
not change underlying modules. -/
def gradedColorRestrictionCompToModuleCatIso :
    gradedColorRestriction P Λ β i ⋙ toModuleCat.{v} ≅
      toModuleCat.{v} ⋙ restriction P Λ β (Finsupp.single i 1) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (shiftFunctorCompToModuleCatIso _) ≪≫
      gradedRestrictionCompToModuleCatIso P Λ β (Finsupp.single i 1)

/-- The degree-`p` piece of `Eᵢ M` is the idempotent piece of `M` in the shifted degree. -/
@[simp]
theorem mem_gradedColorRestriction_obj_piece_iff
    (M : GradedModuleCat.{v} (contentGradedPiece P Λ
      (n := β.degree + (Finsupp.single i 1).degree) (β + Finsupp.single i 1)))
    {p : ℤ} (x : (gradedColorRestriction P Λ β i).obj M) :
    x ∈ ((gradedColorRestriction P Λ β i).obj M).grading.piece p ↔
      gradedRestrictionInclusion P Λ β (Finsupp.single i 1) M x ∈
        M.grading.piece (p - A.symmetrizer i * (1 - A.corootPairing Λ β i)) := by
  exact (mem_shiftObj_piece_iff _ _ _ _).trans
    (mem_gradedRestriction_obj_piece_iff P Λ β (Finsupp.single i 1) M x)

/-- The comparison for `Eᵢ` first forgets the shift, then compares graded and ungraded
restriction. -/
@[simp]
theorem gradedColorRestrictionCompToModuleCatIso_hom_app
    (M : GradedModuleCat.{v} (contentGradedPiece P Λ
      (n := β.degree + (Finsupp.single i 1).degree) (β + Finsupp.single i 1))) :
    (gradedColorRestrictionCompToModuleCatIso P Λ β i).hom.app M =
      (shiftFunctorCompToModuleCatIso
        (A.symmetrizer i * (1 - A.corootPairing Λ β i))).hom.app
          ((gradedRestriction P Λ β (Finsupp.single i 1)).obj M) ≫
        (gradedRestrictionObjLinearEquiv P Λ β (Finsupp.single i 1) M).toModuleIso.hom := by
  -- The associator and shift comparison are identities on underlying vectors.
  ext x
  rfl

/-- The inverse comparison for `Eᵢ` compares the restrictions, then restores the shift. -/
@[simp]
theorem gradedColorRestrictionCompToModuleCatIso_inv_app
    (M : GradedModuleCat.{v} (contentGradedPiece P Λ
      (n := β.degree + (Finsupp.single i 1).degree) (β + Finsupp.single i 1))) :
    (gradedColorRestrictionCompToModuleCatIso P Λ β i).inv.app M =
      (gradedRestrictionObjLinearEquiv P Λ β (Finsupp.single i 1) M).toModuleIso.inv ≫
        (shiftFunctorCompToModuleCatIso
          (A.symmetrizer i * (1 - A.corootPairing Λ β i))).inv.app
            ((gradedRestriction P Λ β (Finsupp.single i 1)).obj M) := by
  -- The inverse associator and shift comparison are identities on underlying vectors.
  ext x
  rfl

instance : (gradedColorRestriction.{v} P Λ β i).Additive := by
  unfold gradedColorRestriction
  infer_instance

/-- `Eᵢ` preserves finiteness over `k`. -/
instance
    (M : GradedModuleCat.{v} (contentGradedPiece P Λ (n := β.degree + (Finsupp.single i 1).degree)
      (β + Finsupp.single i 1))) [Module.Finite k M] :
    Module.Finite k ((gradedColorRestriction.{v} P Λ β i).obj M) :=
  inferInstanceAs (Module.Finite k
    (((gradedRestriction P Λ β (Finsupp.single i 1)).obj M).shiftObj _))

/-- `Eᵢ` preserves exact sequences over every commutative coefficient ring. -/
theorem gradedColorRestriction_map_exact {S : ShortComplex (GradedModuleCat.{v}
    (contentGradedPiece P Λ (n := β.degree + (Finsupp.single i 1).degree)
      (β + Finsupp.single i 1)))} (hS : S.Exact) :
    (S.map (gradedColorRestriction P Λ β i)).Exact :=
  map_exact_of_compToModuleCatIso (gradedColorRestrictionCompToModuleCatIso P Λ β i) hS

/-- `Eᵢ` is left exact. -/
instance : Limits.PreservesFiniteLimits (gradedColorRestriction.{v} P Λ β i) :=
  (preservesFiniteLimitsAndColimits_of_compToModuleCatIso
    (gradedColorRestrictionCompToModuleCatIso P Λ β i)).1

/-- `Eᵢ` is right exact. -/
instance : Limits.PreservesFiniteColimits (gradedColorRestriction.{v} P Λ β i) :=
  (preservesFiniteLimitsAndColimits_of_compToModuleCatIso
    (gradedColorRestrictionCompToModuleCatIso P Λ β i)).2

end Graded

section ContentCast

open GradedModuleCat

variable {n m : ℕ} (h : n = m) {γ γ' : I →₀ ℕ} (hγ : γ = γ')

/-- Transport of graded modules between fixed-content cyclotomic quotients with equal strand
counts and equal contents: restriction of scalars along `contentCastAlgEquiv`. -/
def contentCastFunctor :
    GradedModuleCat.{v} (contentGradedPiece P Λ (n := n) γ) ⥤
      GradedModuleCat.{v} (contentGradedPiece P Λ (n := m) γ') :=
  restrictScalars (contentCastAlgEquiv P Λ h.symm hγ.symm).toAlgHom
    (map_mem_of_algEquiv fun _ x ↦
      contentCastAlgEquiv_mem_contentGradedPiece_iff P Λ h.symm hγ.symm x)

/-- `contentCastFunctor` is restriction of scalars along `contentCastAlgEquiv`. -/
theorem contentCastFunctor_def :
    contentCastFunctor.{v} P Λ h hγ =
      restrictScalars (contentCastAlgEquiv P Λ h.symm hγ.symm).toAlgHom
        (map_mem_of_algEquiv fun _ x ↦
          contentCastAlgEquiv_mem_contentGradedPiece_iff P Λ h.symm hγ.symm x) :=
  (rfl)

/-- The transport of graded modules is an equivalence, with inverse the transport back. -/
def contentCastEquivalence :
    GradedModuleCat.{v} (contentGradedPiece P Λ (n := n) γ) ≌
      GradedModuleCat.{v} (contentGradedPiece P Λ (n := m) γ') :=
  restrictScalarsEquivalenceOfAlgEquiv (contentCastAlgEquiv P Λ h.symm hγ.symm)
    fun _ x ↦ contentCastAlgEquiv_mem_contentGradedPiece_iff P Λ h.symm hγ.symm x

/-- The functor of `contentCastEquivalence` is `contentCastFunctor`. -/
@[simp]
theorem contentCastEquivalence_functor :
    (contentCastEquivalence.{v} P Λ h hγ).functor = contentCastFunctor P Λ h hγ :=
  restrictScalarsEquivalenceOfAlgEquiv_functor _ _

/-- The inverse of `contentCastEquivalence` is the transport back. -/
@[simp]
theorem contentCastEquivalence_inverse :
    (contentCastEquivalence.{v} P Λ h hγ).inverse = contentCastFunctor P Λ h.symm hγ.symm := by
  rw [contentCastEquivalence, restrictScalarsEquivalenceOfAlgEquiv_inverse, contentCastFunctor_def]
  congr 1
  rw [contentCastAlgEquiv_symm]

instance : (contentCastFunctor.{v} P Λ h hγ).IsEquivalence := by
  rw [← contentCastEquivalence_functor]
  infer_instance

instance : (contentCastFunctor.{v} P Λ h hγ).Additive := by
  rw [contentCastFunctor_def]
  infer_instance

variable (M : GradedModuleCat.{v} (contentGradedPiece P Λ (n := n) γ))

/-- The transported module has the same underlying vectors. -/
def contentCastObjAddEquiv : (contentCastFunctor P Λ h hγ).obj M ≃+ M :=
  -- Restriction of scalars does not change the underlying additive group.
  AddEquiv.refl _

/-- In the transported module, `a` acts as its transport `contentCastAlgEquiv a`. -/
@[simp]
theorem contentCastObjAddEquiv_smul
    (a : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := m) (Λ := Λ) γ').Corner)
    (x : (contentCastFunctor P Λ h hγ).obj M) :
    contentCastObjAddEquiv P Λ h hγ M (a • x) =
      contentCastAlgEquiv P Λ h.symm hγ.symm a • contentCastObjAddEquiv P Λ h hγ M x :=
  -- Restriction of scalars acts through the algebra map.
  (rfl)

/-- The transported module has the same grading. -/
@[simp]
theorem mem_contentCastFunctor_obj_piece_iff {p : ℤ} (x : (contentCastFunctor P Λ h hγ).obj M) :
    x ∈ ((contentCastFunctor P Λ h hγ).obj M).grading.piece p ↔
      contentCastObjAddEquiv P Λ h hγ M x ∈ M.grading.piece p :=
  -- Restriction of scalars keeps the grading.
  Iff.rfl

/-- The transport of a morphism is the same map on underlying vectors. -/
@[simp]
theorem contentCastObjAddEquiv_map {N : GradedModuleCat.{v} (contentGradedPiece P Λ (n := n) γ)}
    (f : M ⟶ N) (x : (contentCastFunctor P Λ h hγ).obj M) :
    contentCastObjAddEquiv P Λ h hγ N (((contentCastFunctor P Λ h hγ).map f).hom x) =
      f.hom (contentCastObjAddEquiv P Λ h hγ M x) :=
  -- Restriction of scalars does not change underlying maps.
  (rfl)

variable {h hγ M} in
/-- Transport along reflexivity is naturally isomorphic to the identity, keeping vectors. -/
def contentCastFunctorReflIso :
    contentCastFunctor.{v} P Λ (rfl : n = n) (rfl : γ = γ) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun M ↦ isoMk
    { toFun := contentCastObjAddEquiv P Λ rfl rfl M
      invFun := (contentCastObjAddEquiv P Λ rfl rfl M).symm
      map_add' := (contentCastObjAddEquiv P Λ rfl rfl M).map_add
      map_smul' := fun a x ↦ by
        rw [contentCastObjAddEquiv_smul, contentCastAlgEquiv_refl]
        rfl
      left_inv := (contentCastObjAddEquiv P Λ rfl rfl M).left_inv
      right_inv := (contentCastObjAddEquiv P Λ rfl rfl M).right_inv }
    fun _ _ ↦ Iff.rfl) fun _ ↦ rfl

/-- The identity comparison keeps the underlying vectors through `contentCastObjAddEquiv`.
Not `@[simp]`: simplification unfolds the identity functor in the component type. -/
theorem contentCastFunctorReflIso_hom_app
    (M : GradedModuleCat.{v} (contentGradedPiece P Λ (n := n) γ))
    (x : (contentCastFunctor P Λ rfl rfl).obj M) :
    ((contentCastFunctorReflIso P Λ).hom.app M).hom x =
      contentCastObjAddEquiv P Λ rfl rfl M x :=
  (rfl)

/-- The inverse identity comparison also keeps the underlying vectors. Not `@[simp]`:
simplification unfolds the identity functor in the component type. -/
theorem contentCastObjAddEquiv_contentCastFunctorReflIso_inv_app
    (M : GradedModuleCat.{v} (contentGradedPiece P Λ (n := n) γ)) (x : M) :
    contentCastObjAddEquiv P Λ rfl rfl M
      (((contentCastFunctorReflIso P Λ).inv.app M).hom x) = x :=
  (rfl)

variable {M} in
/-- Successive transports are naturally isomorphic to transport along the composite equalities,
keeping the underlying vectors. -/
def contentCastFunctorCompIso {l : ℕ} (h' : m = l) {γ'' : I →₀ ℕ} (hγ' : γ' = γ'') :
    contentCastFunctor.{v} P Λ h hγ ⋙ contentCastFunctor P Λ h' hγ' ≅
      contentCastFunctor P Λ (h.trans h') (hγ.trans hγ') :=
  NatIso.ofComponents (fun M ↦ isoMk
    { toFun x := (contentCastObjAddEquiv P Λ (h.trans h') (hγ.trans hγ') M).symm
        (contentCastObjAddEquiv P Λ h hγ M
          (contentCastObjAddEquiv P Λ h' hγ' ((contentCastFunctor P Λ h hγ).obj M) x))
      invFun x := (contentCastObjAddEquiv P Λ h' hγ'
          ((contentCastFunctor P Λ h hγ).obj M)).symm
        ((contentCastObjAddEquiv P Λ h hγ M).symm
          (contentCastObjAddEquiv P Λ (h.trans h') (hγ.trans hγ') M x))
      map_add' := fun _ _ ↦ by simp only [map_add]
      map_smul' := fun a x ↦ by
        apply (contentCastObjAddEquiv P Λ (h.trans h') (hγ.trans hγ') M).injective
        rw [AddEquiv.apply_symm_apply, contentCastObjAddEquiv_smul,
          contentCastObjAddEquiv_smul, contentCastObjAddEquiv_smul,
          AddEquiv.apply_symm_apply, ← AlgEquiv.trans_apply, contentCastAlgEquiv_trans]
        rfl
      left_inv := fun _ ↦ by simp only [AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]
      right_inv := fun _ ↦ by simp only [AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply] }
    fun _ _ ↦ Iff.rfl) fun _ ↦ rfl

/-- The composition comparison keeps vectors through the underlying additive equivalences. -/
theorem contentCastObjAddEquiv_contentCastFunctorCompIso_hom_app {l : ℕ} (h' : m = l)
    {γ'' : I →₀ ℕ} (hγ' : γ' = γ'')
    (x : (contentCastFunctor P Λ h' hγ').obj ((contentCastFunctor P Λ h hγ).obj M)) :
    contentCastObjAddEquiv P Λ (h.trans h') (hγ.trans hγ') M
        (((contentCastFunctorCompIso P Λ h hγ h' hγ').hom.app M).hom x) =
      contentCastObjAddEquiv P Λ h hγ M
        (contentCastObjAddEquiv P Λ h' hγ' ((contentCastFunctor P Λ h hγ).obj M) x) :=
  (rfl)

/-- The inverse composition comparison keeps vectors through the additive equivalences. -/
theorem contentCastObjAddEquiv_contentCastFunctorCompIso_inv_app {l : ℕ} (h' : m = l)
    {γ'' : I →₀ ℕ} (hγ' : γ' = γ'')
    (x : (contentCastFunctor P Λ (h.trans h') (hγ.trans hγ')).obj M) :
    contentCastObjAddEquiv P Λ h hγ M
        (contentCastObjAddEquiv P Λ h' hγ' ((contentCastFunctor P Λ h hγ).obj M)
          (((contentCastFunctorCompIso P Λ h hγ h' hγ').inv.app M).hom x)) =
      contentCastObjAddEquiv P Λ (h.trans h') (hγ.trans hγ') M x :=
  (rfl)

/-- The transport commutes with grading shifts: `restrictScalarsShiftIso` for
`contentCastFunctor`. -/
def contentCastShiftIso (s : ℤ) :
    shiftFunctor s ⋙ contentCastFunctor.{v} P Λ h hγ ≅
      contentCastFunctor.{v} P Λ h hγ ⋙ shiftFunctor s :=
  restrictScalarsShiftIso _ _ s

/-- The components of `contentCastShiftIso` do not change underlying vectors. Not `@[simp]`: the
types in its left-hand side mention composite functors, which `simp` unfolds. -/
theorem contentCastObjAddEquiv_contentCastShiftIso_hom_app (s : ℤ)
    (x : (contentCastFunctor P Λ h hγ).obj (M.shiftObj s)) :
    contentCastObjAddEquiv P Λ h hγ M (((contentCastShiftIso P Λ h hγ s).hom.app M).hom x) =
      contentCastObjAddEquiv P Λ h hγ (M.shiftObj s) x := by
  rw [contentCastShiftIso, restrictScalarsShiftIso_hom_app_hom]
  -- The component is `LinearMap.id` and `contentCastObjAddEquiv` is `AddEquiv.refl`, but on the
  -- vectors of `M` and of `M.shiftObj s`, which agree only after unfolding the shift; so neither
  -- `LinearMap.id_apply` nor a refl lemma rewrites here; `rfl` checks the definitional equality.
  rfl

/-- The inverse components of `contentCastShiftIso` do not change underlying vectors. Not
`@[simp]`, for the same reason. -/
theorem contentCastObjAddEquiv_contentCastShiftIso_inv_app (s : ℤ)
    (x : (contentCastFunctor P Λ h hγ).obj M) :
    contentCastObjAddEquiv P Λ h hγ (M.shiftObj s)
        (((contentCastShiftIso P Λ h hγ s).inv.app M).hom x) =
      contentCastObjAddEquiv P Λ h hγ M x := by
  rw [contentCastShiftIso, restrictScalarsShiftIso_inv_app_hom]
  -- The component is `LinearMap.id` and `contentCastObjAddEquiv` is `AddEquiv.refl`, but on the
  -- vectors of `M` and of `M.shiftObj s`, which agree only after unfolding the shift; so neither
  -- `LinearMap.id_apply` nor a refl lemma rewrites here; `rfl` checks the definitional equality.
  rfl

end ContentCast

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
