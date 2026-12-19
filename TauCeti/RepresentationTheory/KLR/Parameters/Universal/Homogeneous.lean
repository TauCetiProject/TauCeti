/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Parameters.Universal.Filtered
public import TauCeti.RepresentationTheory.KLR.UniversalCoefficients.Homogeneous
public import TauCeti.RepresentationTheory.KLR.Parameters.Homogeneous

/-!
# The universal homogeneous quiver Hecke parameter family

Ring homomorphisms from the universal homogeneous coefficient ring correspond to homogeneous
parameter families over arbitrary commutative rings. Reducing universal filtered parameters
sets exactly the strictly lower-weight coefficients to zero. Including the result back into
the filtered ring gives the homogeneous part of the universal filtered family.

Thus specialization at any parameter family, restricted to homogeneous coefficients, produces
its homogeneous part; for a homogeneous family it factors the filtered specialization through
homogeneous reduction. The coefficient reduction is the one used in comparing
cyclotomic quotients for filtered parameters with quotients for their homogeneous parts.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §§3.2.2 and 3.3.3.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §3.
-/

public section

noncomputable section

namespace TauCeti.KLR.Parameters

variable {I k k' : Type*} [CommRing k] [CommRing k'] {A : SymmetrizableDatum I}

/-- The universal family containing exactly the lower coefficients of the leading weight. -/
def universalHomogeneous (A : SymmetrizableDatum I) : Parameters A (HomogeneousCoefficients A) :=
  (universalFiltered A).map (HomogeneousCoefficients.project A)

/-- Homogeneous reduction of the universal filtered parameter family is the universal
homogeneous family. -/
theorem map_universalFiltered_project (A : SymmetrizableDatum I) :
    (universalFiltered A).map (HomogeneousCoefficients.project A) = universalHomogeneous A :=
  (rfl)

@[simp]
theorem universalHomogeneous_t (i j : I) (h : i ≠ j) :
    (universalHomogeneous A).t i j h =
      HomogeneousCoefficients.unit A (leadingIndex A i j h) := by
  apply Units.ext
  simp [universalHomogeneous]

open Classical in
/-- The universal lower coefficient is an independent variable exactly at the leading weight. -/
@[simp]
theorem universalHomogeneous_s (i j : I) (h : i ≠ j)
    (p : Fin (edgeDegree A i j)) (q : Fin (edgeDegree A j i)) :
    (universalHomogeneous A).s i j h p q =
      if hw : A.symmetrizer i * (p : ℕ) + A.symmetrizer j * (q : ℕ) =
          A.symmetrizer i * edgeDegree A i j then
        HomogeneousCoefficients.lowerVar A
          ⟨⟨lowerIndex A ⟨i, j, h, p.cast (edgeDegree_def A i j),
            q.cast (edgeDegree_def A j i)⟩, by simpa using hw.le⟩, by simpa using hw⟩
      else 0 := by
  classical
  simp only [universalHomogeneous, map_s, universalFiltered_s]
  by_cases hw : A.symmetrizer i * (p : ℕ) + A.symmetrizer j * (q : ℕ) =
      A.symmetrizer i * edgeDegree A i j
  · simp only [dite_eq_left hw.le, dite_eq_left hw]
    exact HomogeneousCoefficients.project_lowerVar_of_isHomogeneous A (by simpa using hw)
  · split_ifs with hf
    · exact HomogeneousCoefficients.project_lowerVar_eq_zero A (by simpa using hw)
    · exact map_zero _

/-- Universal homogeneous parameters satisfy the homogeneous weight condition. -/
theorem isHomogeneous_universalHomogeneous (A : SymmetrizableDatum I) :
    (universalHomogeneous A).IsHomogeneous := by
  rw [isHomogeneous_iff]
  intro i j h p q hw
  rw [universalHomogeneous_s, dite_eq_right (by simpa [mul_comm] using hw)]

variable (P : Parameters A k)

/-- Restrict specialization to the independent homogeneous parameters. -/
def homogeneousSpecialization : HomogeneousCoefficients A →+* k :=
  P.filteredSpecialization.comp (HomogeneousCoefficients.embed A)

@[simp]
theorem homogeneousSpecialization_unit (i j : I) (h : i ≠ j) :
    P.homogeneousSpecialization (HomogeneousCoefficients.unit A (leadingIndex A i j h)) =
      (P.t i j h : k) := by
  simp [homogeneousSpecialization]

@[simp]
theorem homogeneousSpecialization_lowerVar (a : LowerSlot A)
    (h : (lowerIndex A a).IsHomogeneous) :
    P.homogeneousSpecialization
        (HomogeneousCoefficients.lowerVar A ⟨⟨lowerIndex A a, h.isFiltered⟩, h⟩) =
      P.s a.left a.right a.distinct
        (a.leftPower.cast (edgeDegree_def A a.left a.right).symm)
        (a.rightPower.cast (edgeDegree_def A a.right a.left).symm) := by
  simp [homogeneousSpecialization]

/-- Restricting specialization to homogeneous coefficients produces exactly the homogeneous
part, for every parameter family. -/
@[simp]
theorem map_universalHomogeneous_homogeneousSpecialization :
    (universalHomogeneous A).map P.homogeneousSpecialization = P.homogeneousPart := by
  classical
  apply Parameters.ext
  · funext i j h
    apply Units.ext
    simp
  · funext i j h p q
    rw [map_s, universalHomogeneous_s, homogeneousPart_s]
    by_cases hw : A.symmetrizer i * (p : ℕ) + A.symmetrizer j * (q : ℕ) =
        A.symmetrizer i * edgeDegree A i j <;>
      simp [hw, mul_comm (p : ℕ), mul_comm (q : ℕ)]

/-- Including homogeneous parameters back into the filtered ring gives its homogeneous part. -/
theorem map_universalHomogeneous_embed (A : SymmetrizableDatum I) :
    (universalHomogeneous A).map (HomogeneousCoefficients.embed A) =
      (universalFiltered A).homogeneousPart := by
  simpa only [homogeneousSpecialization, filteredSpecialization_universalFiltered,
    RingHom.id_comp] using
    map_universalHomogeneous_homogeneousSpecialization (universalFiltered A)

/-- Specializing the universal homogeneous family at a homogeneous family recovers it. -/
theorem map_universalHomogeneous_homogeneousSpecialization_of_isHomogeneous
    (hP : P.IsHomogeneous) :
    (universalHomogeneous A).map P.homogeneousSpecialization = P := by
  rw [map_universalHomogeneous_homogeneousSpecialization,
    (homogeneousPart_eq_self_iff P).mpr hP]

/-- For a homogeneous family, specialization factors through homogeneous reduction. -/
theorem homogeneousSpecialization_comp_project (hP : P.IsHomogeneous) :
    P.homogeneousSpecialization.comp (HomogeneousCoefficients.project A) =
      P.filteredSpecialization :=
  ((filteredSpecialization_eq_iff P hP.isFiltered _).mpr (by
    rw [← map_map, ← universalHomogeneous,
      map_universalHomogeneous_homogeneousSpecialization_of_isHomogeneous P hP])).symm

/-- Homogeneous specialization is characterized by the homogeneous parameter family it produces. -/
theorem homogeneousSpecialization_eq_iff (hP : P.IsHomogeneous)
    (f : HomogeneousCoefficients A →+* k) :
    P.homogeneousSpecialization = f ↔ (universalHomogeneous A).map f = P := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← h, map_universalHomogeneous_homogeneousSpecialization_of_isHomogeneous P hP]
  · apply (RingHom.cancel_right (HomogeneousCoefficients.project_surjective A)).mp
    rw [homogeneousSpecialization_comp_project P hP]
    apply (filteredSpecialization_eq_iff P hP.isFiltered _).mpr
    simpa only [universalHomogeneous, map_map] using h

/-- Ring maps from universal homogeneous coefficients classify homogeneous parameter families. -/
def universalHomogeneousEquiv (A : SymmetrizableDatum I) (k : Type*) [CommRing k] :
    (HomogeneousCoefficients A →+* k) ≃ {P : Parameters A k // P.IsHomogeneous} where
  toFun f := ⟨(universalHomogeneous A).map f, (isHomogeneous_universalHomogeneous A).map f⟩
  invFun P := P.val.homogeneousSpecialization
  left_inv f := (homogeneousSpecialization_eq_iff _
    ((isHomogeneous_universalHomogeneous A).map f) f).mpr rfl
  right_inv P := Subtype.ext ((homogeneousSpecialization_eq_iff P.val P.property _).mp rfl)

@[simp]
theorem universalHomogeneousEquiv_apply (A : SymmetrizableDatum I)
    (f : HomogeneousCoefficients A →+* k) :
    (universalHomogeneousEquiv A k f).val = (universalHomogeneous A).map f := (rfl)

@[simp]
theorem universalHomogeneousEquiv_symm_apply (P : {P : Parameters A k // P.IsHomogeneous}) :
    (universalHomogeneousEquiv A k).symm P = P.val.homogeneousSpecialization := (rfl)

/-- Changing the target coefficient ring postcomposes homogeneous specialization. -/
@[simp]
theorem homogeneousSpecialization_map (f : k →+* k') :
    (P.map f).homogeneousSpecialization = f.comp P.homogeneousSpecialization := by
  simp [homogeneousSpecialization, RingHom.comp_assoc]

/-- Specializing the universal homogeneous family to itself is the identity. -/
@[simp]
theorem homogeneousSpecialization_universalHomogeneous (A : SymmetrizableDatum I) :
    (universalHomogeneous A).homogeneousSpecialization = RingHom.id _ := by
  apply (homogeneousSpecialization_eq_iff _ (isHomogeneous_universalHomogeneous A) _).mpr
  exact map_id _

/-- The quadratic relation polynomials specialize to those of the homogeneous part. -/
@[simp]
theorem map_Q_universalHomogeneous (i j : I) :
    MvPolynomial.map P.homogeneousSpecialization ((universalHomogeneous A).Q i j) =
      P.homogeneousPart.Q i j := by
  rw [← Q_map, map_universalHomogeneous_homogeneousSpecialization]

/-- The braid defect polynomials specialize to those of the homogeneous part. -/
@[simp]
theorem map_braidPolynomial_universalHomogeneous (i j : I) :
    MvPolynomial.map P.homogeneousSpecialization ((universalHomogeneous A).braidPolynomial i j) =
      P.homogeneousPart.braidPolynomial i j := by
  rw [← braidPolynomial_map, map_universalHomogeneous_homogeneousSpecialization]

end TauCeti.KLR.Parameters
