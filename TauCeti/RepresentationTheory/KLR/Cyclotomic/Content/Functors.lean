/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Concatenation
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

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.1, for cyclotomic induction and restriction.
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
  let M' := (ModuleCat.restrictScalars
    ((isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + ν))).toRingHom).obj M
  have h := IsIdempotentElem.mem_smul_top_iff_smul_eq_self
    (isIdempotentElem_concatIdempotent P Λ β.degree ν.degree β ν)
    (S := ℤ) (M := M') (x := x)
  -- The scalar restrictions preserve carriers, so a restricted element is definitionally
  -- a vector in the idempotent image of M', with the same underlying value.
  constructor
  · rintro ⟨z, rfl⟩
    exact h.mp z.property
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

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
