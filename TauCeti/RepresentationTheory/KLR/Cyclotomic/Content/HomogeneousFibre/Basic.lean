/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Tower
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.BaseChange.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.HomogeneousFibre.Basic

/-!
# Homogeneous fibres of fixed-content cyclotomic algebras

For each content `ν`, reducing the universal filtered cyclotomic block modulo the positive
coefficient ideal gives the universal homogeneous block of the same content. The kernel is
exactly that ideal times the block itself. Thus homogeneous specialization commutes with
selecting a content, without flatness or projectivity hypotheses.

The equivalence is linear over homogeneous coefficients. Its formula on representatives
identifies the comparison with ambient coefficient reduction, so it can be used as the fibre
identification in scalar-extension comparisons for individual cyclotomic blocks. This
construction follows the ambient `CyclotomicQuiverHeckeAlgebra.homogeneousFiberEquiv`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §3 and §4, for cyclotomic algebras over graded bases.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

variable {I : Type*} [Fintype I] [DecidableEq I] (A : SymmetrizableDatum I)
  (n : ℕ) (Λ : I → ℕ) (ν : I →₀ ℕ)

private local instance reductionAlgebra :
    Algebra (FilteredCoefficients A) (HomogeneousCoefficients A) :=
  (HomogeneousCoefficients.project A).toAlgebra

private local instance reducedCornerModule :
    Module (FilteredCoefficients A)
      (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := Parameters.universalHomogeneous A) (n := n) (Λ := Λ) ν).Corner :=
  Module.compHom _ (HomogeneousCoefficients.project A)

private local instance reducedCornerTower :
    IsScalarTower (FilteredCoefficients A) (HomogeneousCoefficients A)
      (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := Parameters.universalHomogeneous A) (n := n) (Λ := Λ) ν).Corner := by
  simpa only [reductionAlgebra, RingHom.algebraMap_toAlgebra] using
    IsScalarTower.of_compHom (FilteredCoefficients A) (HomogeneousCoefficients A)
      (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := Parameters.universalHomogeneous A) (n := n) (Λ := Λ) ν).Corner

private local instance homogeneousCornerTower :
    IsScalarTower (HomogeneousCoefficients A) (FilteredCoefficients A)
      (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := Parameters.universalHomogeneous A) (n := n) (Λ := Λ) ν).Corner :=
  IsScalarTower.of_algebraMap_rightInverse (R := FilteredCoefficients A)
    (S := HomogeneousCoefficients A) (M := (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := Parameters.universalHomogeneous A) (n := n) (Λ := Λ) ν).Corner) fun b => by
      rw [HomogeneousCoefficients.algebraMap_eq_embed, RingHom.algebraMap_toAlgebra,
        HomogeneousCoefficients.project_embed]

/-- The homogeneous fibre of the universal cyclotomic block of content `ν`, as a module
over homogeneous coefficients. The quotient uses the positive ideal times this block. -/
def contentHomogeneousFiberEquiv :
    ((isIdempotentElem_mkAlgHom_contentIdempotent
        (P := Parameters.universalFiltered A) (n := n) (Λ := Λ) ν).Corner ⧸
      (HomogeneousCoefficients.positiveIdeal A • ⊤ : Submodule (FilteredCoefficients A)
        (isIdempotentElem_mkAlgHom_contentIdempotent
          (P := Parameters.universalFiltered A) (n := n) (Λ := Λ) ν).Corner))
      ≃ₗ[HomogeneousCoefficients A]
        (isIdempotentElem_mkAlgHom_contentIdempotent
          (P := Parameters.universalHomogeneous A) (n := n) (Λ := Λ) ν).Corner :=
  (Submodule.quotEquivOfEq _ _ (by
      rw [reductionAlgebra, RingHom.algebraMap_toAlgebra, HomogeneousCoefficients.ker_project]) ≪≫ₗ
    contentQuotientKerEquiv (Parameters.map_universalFiltered_project A)
      (HomogeneousCoefficients.project_surjective A) ν).restrictScalars (HomogeneousCoefficients A)

/-- On a block representative, the homogeneous fibre comparison reduces its coefficients. -/
@[simp]
theorem val_contentHomogeneousFiberEquiv_mk
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := Parameters.universalFiltered A) (n := n) (Λ := Λ) ν).Corner) :
    (contentHomogeneousFiberEquiv A n Λ ν (Submodule.Quotient.mk x)).val =
      map (HomogeneousCoefficients.project A)
        (Parameters.map_universalFiltered_project A) x.val := by
  simp only [contentHomogeneousFiberEquiv, LinearEquiv.restrictScalars_apply,
    LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  exact val_contentQuotientKerEquiv_mk (Parameters.map_universalFiltered_project A)
    (HomogeneousCoefficients.project_surjective A) ν x

local notation "𝔅" => FilteredCoefficients A
local notation "H" => HomogeneousCoefficients A
local notation "M" =>
  IsIdempotentElem.Corner (isIdempotentElem_mkAlgHom_contentIdempotent
    (P := Parameters.universalFiltered A) (n := n) (Λ := Λ) ν)
local notation "N" =>
  IsIdempotentElem.Corner (isIdempotentElem_mkAlgHom_contentIdempotent
    (P := Parameters.universalHomogeneous A) (n := n) (Λ := Λ) ν)
local notation "L" => (HomogeneousCoefficients.positiveIdeal A • (⊤ : Submodule 𝔅 M))

/-- Homogeneous coefficient reduction on a fixed-content block, as a linear map over the
homogeneous coefficient ring. -/
def contentHomogeneousReduction : M →ₗ[H] N :=
  (contentHomogeneousFiberEquiv A n Λ ν).toLinearMap.comp ((L).mkQ.restrictScalars H)

/-- Reduction is the quotient map followed by the homogeneous fibre equivalence. -/
theorem contentHomogeneousReduction_apply (x : M) :
    contentHomogeneousReduction A n Λ ν x =
      contentHomogeneousFiberEquiv A n Λ ν (Submodule.Quotient.mk x) :=
  (rfl)

/-- Reduction acts by specializing the coefficients of the ambient cyclotomic element. -/
@[simp]
theorem val_contentHomogeneousReduction (x : M) :
    (contentHomogeneousReduction A n Λ ν x).val =
      map (HomogeneousCoefficients.project A)
        (Parameters.map_universalFiltered_project A) x.val :=
  (congrArg Subtype.val (contentHomogeneousReduction_apply A n Λ ν x)).trans
    (val_contentHomogeneousFiberEquiv_mk A n Λ ν x)

/-- Homogeneous coefficient reduction maps the filtered block of content `ν` onto the
homogeneous block of the same content. -/
theorem contentHomogeneousReduction_surjective :
    Function.Surjective (contentHomogeneousReduction A n Λ ν) :=
  (contentHomogeneousFiberEquiv A n Λ ν).surjective.comp (L).mkQ_surjective

/-- The kernel of reduction is exactly the positive coefficient ideal times the block. -/
@[simp]
theorem ker_contentHomogeneousReduction :
    LinearMap.ker (contentHomogeneousReduction A n Λ ν) = (L).restrictScalars H := by
  rw [contentHomogeneousReduction, LinearEquiv.ker_comp, LinearMap.ker_restrictScalars,
    Submodule.ker_mkQ]

/-- The inverse fibre comparison sends the compressed reduction of an ambient element
to the class of its compression in the original block. -/
@[simp]
theorem contentHomogeneousFiberEquiv_symm_compress_map
    (z : CyclotomicQuiverHeckeAlgebra (Parameters.universalFiltered A) n Λ) :
    (contentHomogeneousFiberEquiv A n Λ ν).symm
        ((isIdempotentElem_mkAlgHom_contentIdempotent ν).compress
          (map (HomogeneousCoefficients.project A)
            (Parameters.map_universalFiltered_project A) z)) =
      Submodule.Quotient.mk ((isIdempotentElem_mkAlgHom_contentIdempotent ν).compress z) := by
  rw [LinearEquiv.symm_apply_eq]
  simp only [contentHomogeneousFiberEquiv, LinearEquiv.restrictScalars_apply,
    LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  exact (LinearEquiv.symm_apply_eq _).mp
    (contentQuotientKerEquiv_symm_compress_map (Parameters.map_universalFiltered_project A)
      (HomogeneousCoefficients.project_surjective A) ν z)

/-- Homogeneous reduction kills exactly the positive coefficient ideal times the chosen
cyclotomic block. -/
-- The ambient kernel theorem is already a simp rule for this left-hand side.
theorem map_project_val_eq_zero_iff
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := Parameters.universalFiltered A) (n := n) (Λ := Λ) ν).Corner) :
    map (HomogeneousCoefficients.project A) (Parameters.map_universalFiltered_project A) x.val = 0 ↔
      x ∈ (HomogeneousCoefficients.positiveIdeal A • ⊤ : Submodule (FilteredCoefficients A)
        (isIdempotentElem_mkAlgHom_contentIdempotent
          (P := Parameters.universalFiltered A) (n := n) (Λ := Λ) ν).Corner) := by
  simpa only [reductionAlgebra, RingHom.algebraMap_toAlgebra,
    HomogeneousCoefficients.ker_project] using
    map_val_eq_zero_iff (HomogeneousCoefficients.project A)
      (Parameters.map_universalFiltered_project A)
      (HomogeneousCoefficients.project_surjective A) ν x

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
