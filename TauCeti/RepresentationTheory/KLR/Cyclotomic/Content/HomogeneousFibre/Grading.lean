/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.CoefficientGrading
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.HomogeneousFibre.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.HomogeneousFibre.Grading
import TauCeti.Algebra.Module.GradedModule.HomogeneousPart
import Mathlib.Algebra.Module.Projective

/-!
# Graded homogeneous reduction of cyclotomic content blocks

Reduction of the coefficients in a universal filtered cyclotomic block induces a degree-zero
linear surjection onto the universal homogeneous block. The kernel is the positive coefficient
ideal times the filtered block, so reduction identifies the quotient grading with the usual
homogeneous cyclotomic grading.

If the homogeneous block is projective over the homogeneous coefficient ring, reduction has a
degree-zero linear section. Such a section induces a map from the scalar extension of the
homogeneous block back to the filtered block.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §§3–4, for cyclotomic algebras over graded bases.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

variable {I : Type*} [Fintype I] [DecidableEq I] (A : SymmetrizableDatum I)
  (n : ℕ) (Λ : I → ℕ) (ν : I →₀ ℕ)

local notation "𝔅" => FilteredCoefficients A
local notation "H" => HomogeneousCoefficients A
local notation "M" =>
  IsIdempotentElem.Corner (isIdempotentElem_mkAlgHom_contentIdempotent
    (P := Parameters.universalFiltered A) (n := n) (Λ := Λ) ν)
local notation "N" =>
  IsIdempotentElem.Corner (isIdempotentElem_mkAlgHom_contentIdempotent
    (P := Parameters.universalHomogeneous A) (n := n) (Λ := Λ) ν)
local notation "F" =>
  contentTotalGradedPiece (Parameters.universalFiltered A)
    (FilteredCoefficients.integerGradedPiece A) Λ (n := n) ν
local notation "G" => contentGradedPiece (Parameters.universalHomogeneous A) Λ (n := n) ν
local notation "L" => (HomogeneousCoefficients.positiveIdeal A • (⊤ : Submodule 𝔅 M))

/-- The total grading of the filtered block, viewed over the degree-zero coefficient ring. -/
def contentHomogeneousCoefficientsGrading : InternalGrading H M ℤ where
  piece d :=
    { (F d).toAddSubmonoid with
      smul_mem' := fun c x hx => by
        have hc : algebraMap H 𝔅 c ∈ FilteredCoefficients.integerGradedPiece A 0 := by
          rw [HomogeneousCoefficients.algebraMap_eq_embed,
            FilteredCoefficients.integerGradedPiece, ← Int.ofNat_zero, Graded.extendByZero_natCast]
          exact FilteredCoefficients.embed_mem_gradedPiece_zero A c
        have h := SetLike.GradedSMul.smul_mem (A := FilteredCoefficients.integerGradedPiece A)
          (B := F) hc hx
        rwa [vadd_eq_add, zero_add, IsScalarTower.algebraMap_smul 𝔅 c x] at h }
  isInternal := by
    let : Fact ((Parameters.universalFiltered A).IsHomogeneousOver
        (FilteredCoefficients.integerGradedPiece A)) :=
      ⟨Parameters.isHomogeneousOver_universalFiltered A⟩
    exact isInternal_contentTotalGradedPiece _ _ _ ν

/-- Over homogeneous coefficients the graded pieces have the same elements as the total
graded pieces over filtered coefficients. -/
@[simp]
theorem mem_contentHomogeneousCoefficientsGrading_piece (d : ℤ) (x : M) :
    x ∈ (contentHomogeneousCoefficientsGrading A n Λ ν).piece d ↔ x ∈ F d :=
  Iff.rfl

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

/-- The reduction map identifies the positive-ideal quotient with the homogeneous block. -/
theorem contentHomogeneousReduction_surjective :
    Function.Surjective (contentHomogeneousReduction A n Λ ν) :=
  (contentHomogeneousFiberEquiv A n Λ ν).surjective.comp (L).mkQ_surjective

/-- The kernel of reduction is exactly the positive coefficient ideal times the block. -/
@[simp]
theorem ker_contentHomogeneousReduction :
    LinearMap.ker (contentHomogeneousReduction A n Λ ν) = (L).restrictScalars H := by
  rw [contentHomogeneousReduction, LinearEquiv.ker_comp, LinearMap.ker_restrictScalars,
    Submodule.ker_mkQ]

/-- Reduction is homogeneous of degree zero for the total grading on the source and the
ordinary homogeneous grading on the target. -/
theorem isHomogeneous_contentHomogeneousReduction :
    LinearMap.IsHomogeneous (contentHomogeneousReduction A n Λ ν)
      (contentHomogeneousCoefficientsGrading A n Λ ν).piece G 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro d x hx
  rw [add_zero, mem_contentGradedPiece_iff, val_contentHomogeneousReduction]
  simpa only [homogeneousReductionGradedRingHom_toRingHom] using
    (homogeneousReductionGradedRingHom A n Λ).map_mem
      ((mem_contentTotalGradedPiece_iff _ _ _ _ _ _).mp
        ((mem_contentHomogeneousCoefficientsGrading_piece A n Λ ν d x).mp hx))

/-- The homogeneous fibre equivalence identifies each quotient degree with the corresponding
degree of the homogeneous block. -/
theorem contentHomogeneousFiberEquiv_mem_contentGradedPiece_iff (d : ℤ) (z : M ⧸ L) :
    contentHomogeneousFiberEquiv A n Λ ν z ∈ G d ↔
      ∃ x ∈ F d, Submodule.Quotient.mk x = z := by
  constructor
  · intro hz
    obtain ⟨y, hy, hmap⟩ := exists_mem_totalGradedPiece_map_project_eq A n Λ
      ((mem_contentGradedPiece_iff _ _ _ _ _).mp hz)
    refine ⟨_, compress_mem_contentTotalGradedPiece _ _ _ ν hy, ?_⟩
    rw [← contentHomogeneousFiberEquiv_symm_compress_map, hmap,
      IsIdempotentElem.compress_val, LinearEquiv.symm_apply_apply]
  · rintro ⟨x, hx, rfl⟩
    have h := (isHomogeneous_contentHomogeneousReduction A n Λ ν).map_mem
      ((mem_contentHomogeneousCoefficientsGrading_piece A n Λ ν d x).mpr hx)
    simpa only [add_zero, contentHomogeneousReduction_apply] using h

/-- If the homogeneous block is projective over the homogeneous coefficient ring, reduction
admits a coefficient-linear section preserving every degree. -/
theorem exists_homogeneous_section_contentHomogeneousReduction [Module.Projective H N] :
    ∃ s : N →ₗ[H] M,
      LinearMap.IsHomogeneous s G (contentHomogeneousCoefficientsGrading A n Λ ν).piece 0 ∧
      (contentHomogeneousReduction A n Λ ν).comp s = LinearMap.id := by
  let : Fact (Parameters.universalHomogeneous A).IsHomogeneous :=
    ⟨Parameters.isHomogeneous_universalHomogeneous A⟩
  let target : InternalGrading H N ℤ :=
    ⟨G, DirectSum.Decomposition.isInternal G⟩
  let f := contentHomogeneousReduction A n Λ ν
  let source := contentHomogeneousCoefficientsGrading A n Λ ν
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id
    (contentHomogeneousReduction_surjective A n Λ ν)
  refine ⟨target.homogeneousPart source s 0,
    target.isHomogeneous_homogeneousPart source s 0, ?_⟩
  rw [target.comp_homogeneousPart source target s 0
    (isHomogeneous_contentHomogeneousReduction A n Λ ν), add_zero, hs]
  exact target.homogeneousPart_eq_self target LinearMap.id 0 (by
    rw [LinearMap.isHomogeneous_def]
    simpa only [add_zero, LinearMap.id_apply] using fun _ _ h ↦ h)

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
