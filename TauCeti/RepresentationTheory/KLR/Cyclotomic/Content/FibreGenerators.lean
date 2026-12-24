/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.CoefficientGrading
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.HomogeneousFibre
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.HomogeneousFibre.Grading
import TauCeti.Algebra.Module.GradedModule.Nakayama.Basic
import TauCeti.Algebra.Module.GradedModule.Span

/-!
# Lifting generators from the homogeneous cyclotomic fibre

A homogeneous element of the universal homogeneous cyclotomic block admits a lift of the
same total degree in the universal filtered block. The total-degree pieces give an internal
grading over the homogeneous coefficients. Any such lifts of a generating family
generate the filtered block over the filtered coefficient ring, by graded Nakayama.
This supplies the surjectivity argument for obtaining the filtered family by scalar
extension from its homogeneous fibre.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §§3–4, for the cyclotomic algebras over graded bases.
* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, §2.3, for graded Nakayama.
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
local notation "L" => (HomogeneousCoefficients.positiveIdeal A • (⊤ : Submodule 𝔅 M))
local notation "F" =>
  contentTotalGradedPiece (Parameters.universalFiltered A)
    (FilteredCoefficients.integerGradedPiece A) Λ (n := n) ν

private local instance : Fact ((Parameters.universalFiltered A).IsHomogeneousOver
    (FilteredCoefficients.integerGradedPiece A)) :=
  ⟨Parameters.isHomogeneousOver_universalFiltered A⟩

private local instance : Fact (Parameters.universalHomogeneous A).IsHomogeneous :=
  ⟨Parameters.isHomogeneous_universalHomogeneous A⟩

/-- The total-degree grading of the universal filtered block as a module over the
homogeneous coefficients, which act in degree zero. -/
def contentTotalInternalGrading : InternalGrading H M ℤ where
  piece d :=
    { (F d).toAddSubmonoid with
      smul_mem' := fun c z hz => by
        have hc := SetLike.algebraMap_mem_graded (FilteredCoefficients.integerGradedPiece A) c
        have h := SetLike.GradedSMul.smul_mem (A := FilteredCoefficients.integerGradedPiece A)
          (B := F) hc hz
        rwa [vadd_eq_add, zero_add, IsScalarTower.algebraMap_smul 𝔅 c z] at h }
  isInternal := isInternal_contentTotalGradedPiece _ _ _ ν

/-- The internal grading over homogeneous coefficients has the usual total-degree pieces. -/
@[simp]
theorem mem_contentTotalInternalGrading_piece {d : ℤ} {x : M} :
    x ∈ (contentTotalInternalGrading A n Λ ν).piece d ↔ x ∈ F d :=
  Iff.rfl

/-- A filtered coefficient of degree `i` raises the degree in the internal grading by `i`. -/
instance :
    SetLike.GradedSMul (FilteredCoefficients.integerGradedPiece A)
      (contentTotalInternalGrading A n Λ ν).piece where
  smul_mem i d _ _ hc hz :=
    SetLike.GradedSMul.smul_mem (B := F) (i := i) (j := d) hc hz

/-- Every homogeneous element in the fibre of a fixed-content cyclotomic block has a lift of
the same total degree in the universal filtered block. -/
theorem exists_mem_contentTotalGradedPiece_contentHomogeneousFiberEquiv_mk_eq
    {d : ℤ} {y : N}
    (hy : y ∈ contentGradedPiece (Parameters.universalHomogeneous A) Λ (n := n) ν d) :
    ∃ x ∈ F d, contentHomogeneousFiberEquiv A n Λ ν (Submodule.Quotient.mk x) = y := by
  obtain ⟨z, hz, hzy⟩ := exists_mem_totalGradedPiece_map_project_eq A n Λ
    ((mem_contentGradedPiece_iff _ _ _ _ _).mp hy)
  refine ⟨_, compress_mem_contentTotalGradedPiece _ _ _ ν hz, ?_⟩
  apply (contentHomogeneousFiberEquiv A n Λ ν).symm.injective
  rw [LinearEquiv.symm_apply_apply, ← contentHomogeneousFiberEquiv_symm_compress_map, hzy,
    IsIdempotentElem.compress_val]

private theorem sup_positiveIdeal_smul_top_eq_top_of_span_fiber {ι : Type*}
    (x : ι → M)
    (hspan : Submodule.span H (Set.range fun i =>
      contentHomogeneousFiberEquiv A n Λ ν (Submodule.Quotient.mk (x i))) = ⊤) :
    (L).restrictScalars H ⊔ (Submodule.span 𝔅 (Set.range x)).restrictScalars H = ⊤ := by
  have hf : Submodule.span H (Set.range fun i => (L).mkQ (x i)) = ⊤ := by
    rw [← Submodule.map_eq_top_iff (e := contentHomogeneousFiberEquiv A n Λ ν),
      Submodule.map_span, ← Set.range_comp]
    exact hspan
  rw [← Submodule.restrictScalars_sup, Submodule.restrictScalars_eq_top_iff,
    ← Submodule.map_mkQ_eq_top, Submodule.map_span, ← Set.range_comp]
  exact Submodule.span_eq_top_of_span_eq_top H 𝔅 _ hf

/-- Any total-homogeneous lifts of a generating family of the homogeneous cyclotomic block
generate the universal filtered block over the filtered coefficient ring. -/
theorem span_eq_top_of_span_contentHomogeneousFiberEquiv {ι : Type*} (x : ι → M)
    (hx : ∀ i, ∃ d, x i ∈ F d)
    (hspan : Submodule.span H (Set.range fun i =>
      contentHomogeneousFiberEquiv A n Λ ν (Submodule.Quotient.mk (x i))) = ⊤) :
    Submodule.span 𝔅 (Set.range x) = ⊤ := by
  obtain ⟨b, hb⟩ := exists_forall_lt_contentTotalGradedPiece_eq_bot
    (Parameters.universalFiltered A) (FilteredCoefficients.integerGradedPiece A) Λ (n := n) ν
    (fun d hd z hz => by
      rw [FilteredCoefficients.integerGradedPiece, Graded.extendByZero_of_neg _ hd,
        Submodule.mem_bot] at hz
      exact hz)
  refine InternalGrading.eq_top_of_piece_le_sup_positive_smul_top
    (G := contentTotalInternalGrading A n Λ ν) (FilteredCoefficients.integerGradedPiece A) _
    (InternalGrading.isHomogeneous_span_of_gradedSMul
      (FilteredCoefficients.integerGradedPiece A) _ (Set.forall_mem_range.mpr hx))
    b (fun d hd => Submodule.toAddSubgroup_eq_bot.mp (hb d hd)) ?_
  intro d
  rw [← Graded.restrictScalars_irrelevant_smul_top (FilteredCoefficients.gradedPiece A),
    ← FilteredCoefficients.positiveIdeal_eq_irrelevant, sup_comm,
    sup_positiveIdeal_smul_top_eq_top_of_span_fiber A n Λ ν x hspan]
  exact le_top

/-- A homogeneous generating family of a universal homogeneous cyclotomic block lifts to
a generating family of the filtered block, with the same degrees and index set. -/
theorem exists_contentTotalGradedPiece_generators_of_homogeneousFiber {ι : Type*}
    (d : ι → ℤ) (y : ι → N)
    (hdegree : ∀ i, y i ∈ contentGradedPiece (Parameters.universalHomogeneous A) Λ (n := n) ν
      (d i))
    (hy : Submodule.span H (Set.range y) = ⊤) :
    ∃ x : ι → M, (∀ i, x i ∈ F (d i)) ∧
      (∀ i, contentHomogeneousFiberEquiv A n Λ ν (Submodule.Quotient.mk (x i)) = y i) ∧
      Submodule.span 𝔅 (Set.range x) = ⊤ := by
  choose x hx hxy using fun i =>
    exists_mem_contentTotalGradedPiece_contentHomogeneousFiberEquiv_mk_eq A n Λ ν (hdegree i)
  refine ⟨x, hx, hxy,
    span_eq_top_of_span_contentHomogeneousFiberEquiv A n Λ ν x (fun i => ⟨d i, hx i⟩) ?_⟩
  rw [funext hxy, hy]

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
