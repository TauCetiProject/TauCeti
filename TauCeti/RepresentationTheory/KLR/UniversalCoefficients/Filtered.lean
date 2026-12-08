/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Parameters.Universal
public import TauCeti.RepresentationTheory.KLR.Filtered

import all TauCeti.RepresentationTheory.KLR.UniversalCoefficients.Basic
import all TauCeti.RepresentationTheory.KLR.Filtered

/-!
# Universal coefficients for filtered quiver Hecke parameters

The universal filtered coefficient ring is the integer Laurent polynomial ring in the leading
units and in just those lower coefficients whose symmetrizer weight does not exceed the leading
weight. Its variables are indexed modulo simultaneous exchange of colours and exponents.
In particular it is a domain, even though its specializations may have zero divisors.

`FilteredCoefficients.project` deletes the forbidden variables from the unrestricted universal
ring; `FilteredCoefficients.embed` includes the retained variables. The universal filtered
parameter family specializes uniquely to every filtered family over any commutative ring.
This is the coefficient ring used to pass projectivity of universal cyclotomic quotients to
arbitrary filtered parameters by base change.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §3, for parameters over a graded coefficient ring.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.3.3, for universal parameters.
-/

public section

noncomputable section

namespace TauCeti.KLR

variable {I k k' : Type*} [CommRing k] [CommRing k'] {A : SymmetrizableDatum I}

namespace LowerIndex

/-- The filtered weight bound on an unoriented lower-coefficient index. -/
def IsFiltered (a : LowerIndex A) : Prop :=
  Quotient.lift (fun b : LowerSlot A =>
    A.symmetrizer b.left * (b.leftPower : ℕ) + A.symmetrizer b.right * (b.rightPower : ℕ) ≤
      A.symmetrizer b.left * edgeDegree A b.left b.right) (by
    rintro a b (rfl | rfl)
    · rfl
    · simp only [LowerSlot.swap_left, LowerSlot.swap_right, LowerSlot.swap_leftPower,
        LowerSlot.swap_rightPower]
      rw [symmetrizer_mul_edgeDegree A a.right a.left, add_comm]) a

/-- On an oriented representative, the index condition is the usual weight inequality. -/
@[simp]
theorem isFiltered_lowerIndex (a : LowerSlot A) :
    (lowerIndex A a).IsFiltered ↔
      A.symmetrizer a.left * (a.leftPower : ℕ) + A.symmetrizer a.right * (a.rightPower : ℕ) ≤
        A.symmetrizer a.left * edgeDegree A a.left a.right := Iff.rfl

end LowerIndex

/-- The independent lower variables that occur in filtered parameter families. -/
abbrev FilteredLowerIndex (A : SymmetrizableDatum I) := {a : LowerIndex A // a.IsFiltered}

/-- The integer Laurent polynomial ring of universal filtered parameters. Leading variables
are invertible, and lower variables are present exactly at the permitted weights. -/
abbrev FilteredCoefficients (A : SymmetrizableDatum I) :=
  AddMonoidAlgebra (MvPolynomial (FilteredLowerIndex A) ℤ) (LeadingIndex A →₀ ℤ)

namespace FilteredCoefficients

variable (A)

/-- Delete all lower variables above the filtered weight bound. -/
def project : UniversalCoefficients A →+* FilteredCoefficients A :=
  AddMonoidAlgebra.mapRingHom _
    (MvPolynomial.killCompl (R := ℤ) (Subtype.val_injective (p := LowerIndex.IsFiltered))).toRingHom

/-- Include the permitted lower variables into the unrestricted universal ring. -/
def embed : FilteredCoefficients A →+* UniversalCoefficients A :=
  AddMonoidAlgebra.mapRingHom _ (MvPolynomial.rename Subtype.val).toRingHom

/-- Projecting after including a filtered coefficient changes nothing. -/
@[simp]
theorem project_embed (x : FilteredCoefficients A) : project A (embed A x) = x := by
  simp only [project, embed, ← RingHom.comp_apply, ← AddMonoidAlgebra.mapRingHom_comp]
  have h : (MvPolynomial.killCompl (R := ℤ)
      (Subtype.val_injective (p := LowerIndex.IsFiltered (A := A)))).toRingHom.comp
      (MvPolynomial.rename Subtype.val).toRingHom = RingHom.id _ :=
    RingHom.ext (MvPolynomial.killCompl_rename_app _)
  rw [h, AddMonoidAlgebra.mapRingHom_id, RingHom.id_apply]

/-- Every filtered coefficient is the projection of an unrestricted coefficient. -/
theorem project_surjective : Function.Surjective (project A) :=
  fun x => ⟨embed A x, project_embed A x⟩

/-- The permitted variables remain algebraically independent in the unrestricted ring. -/
theorem embed_injective : Function.Injective (embed A) :=
  Function.LeftInverse.injective (project_embed A)

/-- Projection followed by inclusion fixes the leading units. -/
@[simp]
theorem embed_project_unit (a : LeadingIndex A) :
    embed A (project A (UniversalCoefficients.unit A a)) = UniversalCoefficients.unit A a := by
  simp [project, embed, UniversalCoefficients.coe_unit]

open Classical in
/-- Projection followed by inclusion retains exactly the permitted lower variables. -/
@[simp]
theorem embed_project_lowerVar (a : LowerIndex A) :
    embed A (project A (UniversalCoefficients.lowerVar A a)) =
      if a.IsFiltered then UniversalCoefficients.lowerVar A a else 0 := by
  classical
  simp only [project, embed, UniversalCoefficients.lowerVar,
    AddMonoidAlgebra.mapRingHom_single, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  by_cases h : a.IsFiltered
  · have he : MvPolynomial.killCompl (R := ℤ) Subtype.val_injective (MvPolynomial.X a) =
        MvPolynomial.X (⟨a, h⟩ : FilteredLowerIndex A) := by
      simpa using MvPolynomial.killCompl_rename_app (R := ℤ)
        (Subtype.val_injective (p := LowerIndex.IsFiltered))
        (MvPolynomial.X (⟨a, h⟩ : FilteredLowerIndex A))
    simp [h, he]
  · simp [h, MvPolynomial.killCompl]

/-- A forbidden lower variable projects to zero. -/
theorem project_lowerVar_eq_zero {a : LowerIndex A} (h : ¬a.IsFiltered) :
    project A (UniversalCoefficients.lowerVar A a) = 0 := by
  apply embed_injective A
  simp [embed_project_lowerVar, h]

end FilteredCoefficients

namespace Parameters

/-- The universal parameter family with precisely the filtered lower coefficients. -/
def universalFiltered (A : SymmetrizableDatum I) : Parameters A (FilteredCoefficients A) :=
  (universal A).map (FilteredCoefficients.project A)

/-- The universal filtered family satisfies the filtered weight bound. -/
theorem isFiltered_universalFiltered (A : SymmetrizableDatum I) :
    (universalFiltered A).IsFiltered := by
  intro i j h p q hpq
  simp only [universalFiltered, map_s, universal_s]
  apply FilteredCoefficients.project_lowerVar_eq_zero
  simpa using (not_le.mpr hpq)

@[simp]
theorem universalFiltered_t (i j : I) (h : i ≠ j) :
    (universalFiltered A).t i j h =
      Units.map (FilteredCoefficients.project A) (UniversalCoefficients.t A i j h) := by
  simp [universalFiltered]

@[simp]
theorem universalFiltered_s (i j : I) (h : i ≠ j)
    (p : Fin (edgeDegree A i j)) (q : Fin (edgeDegree A j i)) :
    (universalFiltered A).s i j h p q = FilteredCoefficients.project A
      (UniversalCoefficients.s A
        ⟨i, j, h, p.cast (edgeDegree_def A i j), q.cast (edgeDegree_def A j i)⟩) := by
  simp [universalFiltered]

variable (P : Parameters A k)

/-- The specialization from the universal filtered ring to a given parameter family.
It recovers that family precisely when the family is filtered. -/
def filteredSpecialization : FilteredCoefficients A →+* k :=
  P.specialization.comp (FilteredCoefficients.embed A)

/-- For a filtered family, specialization factors through deletion of the forbidden variables. -/
theorem filteredSpecialization_comp_project (hP : P.IsFiltered) :
    P.filteredSpecialization.comp (FilteredCoefficients.project A) = P.specialization := by
  classical
  apply UniversalCoefficients.hom_ext A
  · intro a
    simp [filteredSpecialization]
  · intro a
    obtain ⟨a, rfl⟩ := lowerIndex_surjective A a
    simp only [filteredSpecialization, RingHom.comp_apply,
      FilteredCoefficients.embed_project_lowerVar, LowerIndex.isFiltered_lowerIndex]
    split_ifs with h
    · rfl
    · rw [map_zero]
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

end Parameters

end TauCeti.KLR
