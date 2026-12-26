/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.CoefficientGrading
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.HomogeneousFibre.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.HomogeneousFibre.Grading
import TauCeti.Algebra.Module.GradedModule.ChangeScalars
import TauCeti.LinearAlgebra.Graded.Splitting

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
def contentHomogeneousCoefficientsGrading : InternalGrading H M ℤ := by
  let : Fact ((Parameters.universalFiltered A).IsHomogeneousOver
      (FilteredCoefficients.integerGradedPiece A)) :=
    ⟨Parameters.isHomogeneousOver_universalFiltered A⟩
  let integerGrading : InternalGrading ℤ M ℤ :=
    { piece d := (F d).toIntSubmodule
      isInternal := isInternal_contentTotalGradedPiece _ _ _ ν }
  refine integerGrading.ofSMulMem fun d c x hx => ?_
  have hx' : x ∈ (F d).toIntSubmodule := hx
  rw [← SetLike.mem_coe, AddSubgroup.coe_toIntSubmodule] at hx'
  have hc := SetLike.algebraMap_mem_graded (FilteredCoefficients.integerGradedPiece A) c
  have h := SetLike.GradedSMul.smul_mem (A := FilteredCoefficients.integerGradedPiece A)
    (B := F) hc hx'
  rwa [vadd_eq_add, zero_add, IsScalarTower.algebraMap_smul 𝔅 c x] at h

/-- Over homogeneous coefficients the graded pieces have the same elements as the total
graded pieces over filtered coefficients. -/
@[simp]
theorem mem_contentHomogeneousCoefficientsGrading_piece (d : ℤ) (x : M) :
    x ∈ (contentHomogeneousCoefficientsGrading A n Λ ν).piece d ↔ x ∈ F d := by
  unfold contentHomogeneousCoefficientsGrading
  exact InternalGrading.mem_ofSMulMem_piece _ _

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
  let target := InternalGrading.ofDecomposition G
  have hf : LinearMap.IsHomogeneous (contentHomogeneousReduction A n Λ ν)
      (contentHomogeneousCoefficientsGrading A n Λ ν).piece target.piece 0 := by
    simpa only [target, InternalGrading.ofDecomposition_piece] using
      isHomogeneous_contentHomogeneousReduction A n Λ ν
  obtain ⟨s, hs, hdeg⟩ := hf.exists_rightInverse (contentHomogeneousReduction_surjective A n Λ ν)
  exact ⟨s, by simpa only [target, InternalGrading.ofDecomposition_piece, neg_zero] using hdeg, hs⟩

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
