/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Parameters.Universal.Basic
public import TauCeti.RepresentationTheory.KLR.UniversalCoefficients.Filtered.Basic
public import TauCeti.RepresentationTheory.KLR.Filtered

import all TauCeti.RepresentationTheory.KLR.Filtered

/-!
# The universal filtered quiver Hecke parameter family

The family `Parameters.universalFiltered` has independent leading units and exactly the lower
coefficients permitted by the filtered weight bound. Its specialization maps identify ring
homomorphisms from `FilteredCoefficients A` with filtered parameter families over any commutative
ring. The quadratic and braid polynomials specialize along these maps, providing the coefficient
change needed to pass projectivity of universal cyclotomic quotients to arbitrary filtered families.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §3.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.3.3.
-/

public section

noncomputable section

namespace TauCeti.KLR.Parameters

variable {I k k' : Type*} [CommRing k] [CommRing k'] {A : SymmetrizableDatum I}

/-- The universal parameter family with precisely the filtered lower coefficients. -/
def universalFiltered (A : SymmetrizableDatum I) : Parameters A (FilteredCoefficients A) :=
  (universal A).map (FilteredCoefficients.project A)

/-- The universal filtered family satisfies the filtered weight bound. -/
theorem isFiltered_universalFiltered (A : SymmetrizableDatum I) :
    (universalFiltered A).IsFiltered := by
  intro i j h p q hpq
  simp only [universalFiltered, map_s, universal_s, UniversalCoefficients.s_def]
  apply FilteredCoefficients.project_lowerVar_eq_zero
  simpa using (not_le.mpr hpq)

@[simp]
theorem universalFiltered_t (i j : I) (h : i ≠ j) :
    (universalFiltered A).t i j h =
      FilteredCoefficients.unit A (leadingIndex A i j h) := by
  apply Units.ext
  simp [universalFiltered, UniversalCoefficients.t_def]

open Classical in
@[simp]
theorem universalFiltered_s (i j : I) (h : i ≠ j)
    (p : Fin (edgeDegree A i j)) (q : Fin (edgeDegree A j i)) :
    (universalFiltered A).s i j h p q =
      if hw : A.symmetrizer i * (p : ℕ) + A.symmetrizer j * (q : ℕ) ≤
          A.symmetrizer i * edgeDegree A i j then
        FilteredCoefficients.lowerVar A
          ⟨lowerIndex A ⟨i, j, h, p.cast (edgeDegree_def A i j),
            q.cast (edgeDegree_def A j i)⟩, by simpa using hw⟩
      else 0 := by
  classical
  simp only [universalFiltered, map_s, universal_s, UniversalCoefficients.s_def]
  split_ifs with hw
  · exact FilteredCoefficients.project_lowerVar_of_isFiltered A (by simpa using hw)
  · exact FilteredCoefficients.project_lowerVar_eq_zero A (by simpa using hw)

variable (P : Parameters A k)

/-- The specialization from the universal filtered ring to a given parameter family.
It recovers that family precisely when the family is filtered. -/
def filteredSpecialization : FilteredCoefficients A →+* k :=
  P.specialization.comp (FilteredCoefficients.embed A)

@[simp]
theorem filteredSpecialization_unit (i j : I) (h : i ≠ j) :
    P.filteredSpecialization (FilteredCoefficients.unit A (leadingIndex A i j h)) =
      (P.t i j h : k) := by
  simp only [filteredSpecialization, RingHom.comp_apply, FilteredCoefficients.embed_unit,
    ← UniversalCoefficients.t_def, specialization_t]

@[simp]
theorem filteredSpecialization_lowerVar (a : LowerSlot A) (h : (lowerIndex A a).IsFiltered) :
    P.filteredSpecialization (FilteredCoefficients.lowerVar A ⟨lowerIndex A a, h⟩) =
      P.s a.left a.right a.distinct
        (a.leftPower.cast (edgeDegree_def A a.left a.right).symm)
        (a.rightPower.cast (edgeDegree_def A a.right a.left).symm) := by
  simp only [filteredSpecialization, RingHom.comp_apply, FilteredCoefficients.embed_lowerVar,
    ← UniversalCoefficients.s_def, specialization_s]

/-- For a filtered family, specialization factors through deletion of the forbidden variables. -/
theorem filteredSpecialization_comp_project (hP : P.IsFiltered) :
    P.filteredSpecialization.comp (FilteredCoefficients.project A) = P.specialization := by
  classical
  apply UniversalCoefficients.hom_ext A
  · intro a
    simp [filteredSpecialization]
  · intro a
    obtain ⟨a, rfl⟩ := lowerIndex_surjective A a
    simp only [filteredSpecialization, RingHom.comp_apply]
    by_cases h : (lowerIndex A a).IsFiltered
    · rw [FilteredCoefficients.project_lowerVar_of_isFiltered A h,
        FilteredCoefficients.embed_lowerVar]
    · rw [FilteredCoefficients.project_lowerVar_eq_zero A h, map_zero, map_zero]
      have hs := hP a.left a.right a.distinct
        (a.leftPower.cast (edgeDegree_def A a.left a.right).symm)
        (a.rightPower.cast (edgeDegree_def A a.right a.left).symm)
        (by simpa using h)
      rw [← UniversalCoefficients.s_def A a, specialization_s]
      exact hs.symm

/-- Every filtered family is obtained by specializing the universal filtered family. -/
@[simp]
theorem map_universalFiltered_filteredSpecialization (hP : P.IsFiltered) :
    (universalFiltered A).map P.filteredSpecialization = P := by
  rw [universalFiltered, map_map, filteredSpecialization_comp_project P hP,
    map_universal_specialization]

/-- The specialization of a filtered family is the unique ring map producing that family. -/
theorem filteredSpecialization_eq_iff (hP : P.IsFiltered) (f : FilteredCoefficients A →+* k) :
    P.filteredSpecialization = f ↔ (universalFiltered A).map f = P := by
  refine ⟨fun h => h ▸ map_universalFiltered_filteredSpecialization P hP, fun h => ?_⟩
  apply (RingHom.cancel_right (FilteredCoefficients.project_surjective A)).mp
  rw [filteredSpecialization_comp_project P hP]
  apply (specialization_eq_iff P _).mpr
  simpa only [universalFiltered, map_map] using h

/-- Ring homomorphisms from the universal filtered coefficient ring correspond exactly to
filtered parameter families, over every commutative target ring. -/
def universalFilteredEquiv (A : SymmetrizableDatum I) (k : Type*) [CommRing k] :
    (FilteredCoefficients A →+* k) ≃ {P : Parameters A k // P.IsFiltered} where
  toFun f := ⟨(universalFiltered A).map f, (isFiltered_universalFiltered A).map f⟩
  invFun P := P.val.filteredSpecialization
  left_inv f := (filteredSpecialization_eq_iff _ ((isFiltered_universalFiltered A).map f) f).mpr rfl
  right_inv P := Subtype.ext (map_universalFiltered_filteredSpecialization P.val P.property)

@[simp]
theorem universalFilteredEquiv_apply (A : SymmetrizableDatum I)
    (f : FilteredCoefficients A →+* k) :
    (universalFilteredEquiv A k f).val = (universalFiltered A).map f := (rfl)

@[simp]
theorem universalFilteredEquiv_symm_apply (P : {P : Parameters A k // P.IsFiltered}) :
    (universalFilteredEquiv A k).symm P = P.val.filteredSpecialization := (rfl)

/-- Changing coefficients postcomposes the filtered specialization. -/
@[simp]
theorem filteredSpecialization_map (f : k →+* k') :
    (P.map f).filteredSpecialization = f.comp P.filteredSpecialization := by
  simp [filteredSpecialization, RingHom.comp_assoc]

/-- Specializing the universal filtered family to itself is the identity. -/
@[simp]
theorem filteredSpecialization_universalFiltered (A : SymmetrizableDatum I) :
    (universalFiltered A).filteredSpecialization = RingHom.id _ := by
  apply (filteredSpecialization_eq_iff _ (isFiltered_universalFiltered A) _).mpr
  exact map_id _

/-- The quadratic relation polynomials specialize along the universal filtered family. -/
@[simp]
theorem map_Q_universalFiltered (hP : P.IsFiltered) (i j : I) :
    MvPolynomial.map P.filteredSpecialization ((universalFiltered A).Q i j) = P.Q i j := by
  rw [← Q_map, map_universalFiltered_filteredSpecialization P hP]

/-- The braid defect polynomials specialize along the universal filtered family. -/
@[simp]
theorem map_braidPolynomial_universalFiltered (hP : P.IsFiltered) (i j : I) :
    MvPolynomial.map P.filteredSpecialization ((universalFiltered A).braidPolynomial i j) =
      P.braidPolynomial i j := by
  rw [← braidPolynomial_map, map_universalFiltered_filteredSpecialization P hP]

end TauCeti.KLR.Parameters
