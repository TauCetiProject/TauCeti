/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.HomogeneousFibre.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.CoefficientGrading
public import TauCeti.RepresentationTheory.KLR.Parameters.Universal.Grading

/-!
# The grading of the homogeneous cyclotomic fibre

Homogeneous reduction of the universal filtered cyclotomic algebra preserves total degree
and maps each total-degree piece onto the corresponding piece of the universal homogeneous
cyclotomic algebra. The homogeneous fibre comparison therefore identifies the quotient grading
with the usual homogeneous cyclotomic grading.

These statements supply homogeneous lifts for constructing graded sections of reduction.
They do not require projectivity or a basis theorem.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §§3–4, for cyclotomic algebras over graded bases.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

variable {I : Type*} [Fintype I] [DecidableEq I] (A : SymmetrizableDatum I)
  (n : ℕ) (Λ : I → ℕ)

/-- Homogeneous reduction is a graded ring homomorphism from the total grading of the universal
filtered cyclotomic algebra to the ordinary grading of the universal homogeneous quotient. -/
def homogeneousReductionGradedRingHom :
    totalGradedPiece (Parameters.universalFiltered A) (FilteredCoefficients.integerGradedPiece A)
      n Λ →+*ᵍ gradedPiece (Parameters.universalHomogeneous A) n Λ where
  __ := map (HomogeneousCoefficients.project A) (Parameters.map_universalFiltered_project A)
  map_mem {d x} hx := by
    let 𝒞 : ℤ → AddSubgroup (HomogeneousCoefficients A) := fun a => if a = 0 then ⊤ else ⊥
    have hf (a : ℤ) (b : FilteredCoefficients A)
        (hb : b ∈ FilteredCoefficients.integerGradedPiece A a) :
        HomogeneousCoefficients.project A b ∈ 𝒞 a := by
      by_cases ha : a = 0
      · simp [𝒞, ha]
      · suffices HomogeneousCoefficients.project A b = 0 by simpa [𝒞, ha]
        by_cases hneg : a < 0
        · have hb0 : b = 0 := by
            simpa [FilteredCoefficients.integerGradedPiece,
              Graded.extendByZero_of_neg _ hneg] using hb
          simp [hb0]
        · lift a to ℕ using (by omega : 0 ≤ a)
          exact FilteredCoefficients.project_eq_zero_of_mem_gradedPiece A
            (by exact_mod_cast ha) (by simpa using hb)
    have h := (mapTotalGradedRingHom (𝒞 := 𝒞) (n := n) (Λ := Λ)
      (HomogeneousCoefficients.project A)
      (Parameters.map_universalFiltered_project A) hf).map_mem hx
    rw [← toAddSubgroup_gradedPiece (Parameters.universalHomogeneous A) 𝒞 n Λ
      (fun a b => by by_cases ha : a = 0 <;> simp [𝒞, ha])] at h
    simpa using h

/-- The underlying homomorphism of graded reduction is coefficient reduction. -/
@[simp]
theorem homogeneousReductionGradedRingHom_toRingHom :
    (homogeneousReductionGradedRingHom A n Λ).toRingHom =
      map (HomogeneousCoefficients.project A) (Parameters.map_universalFiltered_project A) :=
  (rfl)

@[simp]
theorem homogeneousReductionGradedRingHom_apply
    (x : CyclotomicQuiverHeckeAlgebra (Parameters.universalFiltered A) n Λ) :
    homogeneousReductionGradedRingHom A n Λ x =
      map (HomogeneousCoefficients.project A) (Parameters.map_universalFiltered_project A) x :=
  (rfl)

private local instance universalFilteredHomogeneousOver :
    Fact ((Parameters.universalFiltered A).IsHomogeneousOver
      (FilteredCoefficients.integerGradedPiece A)) :=
  ⟨Parameters.isHomogeneousOver_universalFiltered A⟩

private local instance universalHomogeneous :
    Fact (Parameters.universalHomogeneous A).IsHomogeneous :=
  ⟨Parameters.isHomogeneous_universalHomogeneous A⟩

/-- A homogeneous cyclotomic element lifts to an element of the same total degree in the
universal filtered algebra. -/
theorem exists_mem_totalGradedPiece_map_project_eq {d : ℤ}
    {y : CyclotomicQuiverHeckeAlgebra (Parameters.universalHomogeneous A) n Λ}
    (hy : y ∈ gradedPiece (Parameters.universalHomogeneous A) n Λ d) :
    ∃ x ∈ totalGradedPiece (Parameters.universalFiltered A)
      (FilteredCoefficients.integerGradedPiece A) n Λ d,
      map (HomogeneousCoefficients.project A)
        (Parameters.map_universalFiltered_project A) x = y := by
  obtain ⟨x, rfl⟩ := map_project_surjective A n Λ y
  refine ⟨(DirectSum.decompose (totalGradedPiece (Parameters.universalFiltered A)
    (FilteredCoefficients.integerGradedPiece A) n Λ) x d : _),
    (DirectSum.decompose _ x d).property, ?_⟩
  rw [← homogeneousReductionGradedRingHom_apply, GradedRingHom.map_directSumDecompose,
    homogeneousReductionGradedRingHom_apply]
  exact DirectSum.decompose_of_mem_same _ hy

/-- The image of each total-degree piece under homogeneous reduction is exactly the
corresponding homogeneous cyclotomic piece. -/
theorem map_project_totalGradedPiece (d : ℤ) :
    (totalGradedPiece (Parameters.universalFiltered A)
      (FilteredCoefficients.integerGradedPiece A) n Λ d).map
        (map (HomogeneousCoefficients.project A)
          (Parameters.map_universalFiltered_project A)).toAddMonoidHom =
      (gradedPiece (Parameters.universalHomogeneous A) n Λ d).toAddSubgroup := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (homogeneousReductionGradedRingHom A n Λ).map_mem hx
  · exact exists_mem_totalGradedPiece_map_project_eq A n Λ

/-- The homogeneous fibre comparison identifies the quotient of the total-degree piece with
the usual homogeneous piece. In particular the comparison respects the quotient grading. -/
theorem homogeneousFiberEquiv_mem_gradedPiece_iff (d : ℤ)
    (z : CyclotomicQuiverHeckeAlgebra (Parameters.universalFiltered A) n Λ ⧸
      (HomogeneousCoefficients.positiveIdeal A • ⊤ : Submodule (FilteredCoefficients A)
        (CyclotomicQuiverHeckeAlgebra (Parameters.universalFiltered A) n Λ))) :
    homogeneousFiberEquiv A n Λ z ∈ gradedPiece (Parameters.universalHomogeneous A) n Λ d ↔
      ∃ x ∈ totalGradedPiece (Parameters.universalFiltered A)
        (FilteredCoefficients.integerGradedPiece A) n Λ d, Submodule.Quotient.mk x = z := by
  constructor
  · intro hz
    obtain ⟨x, hx, h⟩ := exists_mem_totalGradedPiece_map_project_eq A n Λ hz
    exact ⟨x, hx, (homogeneousFiberEquiv A n Λ).injective
      ((homogeneousFiberEquiv_mk A n Λ x).trans h)⟩
  · rintro ⟨x, hx, rfl⟩
    rw [homogeneousFiberEquiv_mk]
    exact (homogeneousReductionGradedRingHom A n Λ).map_mem hx

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
