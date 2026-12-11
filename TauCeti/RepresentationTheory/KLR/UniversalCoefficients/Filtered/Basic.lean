/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.UniversalCoefficients.Basic
public import TauCeti.RepresentationTheory.KLR.Parameters.Basic
import TauCeti.Algebra.MvPolynomial.Rename

import all TauCeti.RepresentationTheory.KLR.UniversalCoefficients.Basic
import all TauCeti.RepresentationTheory.KLR.Parameters.Basic

/-!
# Universal coefficients for filtered quiver Hecke parameters

The universal filtered coefficient ring is the integer Laurent polynomial ring in the leading
units and in just those lower coefficients whose symmetrizer weight does not exceed the leading
weight. Its variables are indexed modulo simultaneous exchange of colours and exponents.
In particular it is a domain, even though its specializations may have zero divisors.

`FilteredCoefficients.project` deletes the forbidden variables from the unrestricted universal
ring; `FilteredCoefficients.embed` includes the retained variables. Named generators, evaluation
and extensionality characterize its ring homomorphisms. This is the coefficient ring used to pass
projectivity of universal cyclotomic quotients to arbitrary filtered parameters by base change.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §3, for parameters over a graded coefficient ring.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.3.3, for universal parameters.
-/

public section

noncomputable section

namespace TauCeti.KLR

variable {I : Type*} {A : SymmetrizableDatum I}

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

/-- Twice the missing symmetrizer weight of a lower parameter. For filtered indices the
subtraction is exact; on unrestricted indices above the weight bound it is truncated. -/
def coefficientDegree (a : LowerIndex A) : ℕ :=
  Quotient.lift (fun b : LowerSlot A =>
    KLR.coefficientDegree A b.left b.right b.leftPower b.rightPower) (by
    intro a b h
    rcases h with rfl | rfl
    · rfl
    · simp only [KLR.coefficientDegree, LowerSlot.swap_left, LowerSlot.swap_right,
        LowerSlot.swap_leftPower, LowerSlot.swap_rightPower]
      rw [symmetrizer_mul_edgeDegree A a.right a.left, add_comm]) a

/-- The degree formula on an oriented lower-coefficient position. -/
@[simp]
theorem coefficientDegree_lowerIndex (a : LowerSlot A) :
    (lowerIndex A a).coefficientDegree =
      2 * (A.symmetrizer a.left * edgeDegree A a.left a.right -
        (A.symmetrizer a.left * (a.leftPower : ℕ) +
          A.symmetrizer a.right * (a.rightPower : ℕ))) := (rfl)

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
    congrArg AlgHom.toRingHom (MvPolynomial.killCompl_comp_rename _)
  rw [h, AddMonoidAlgebra.mapRingHom_id, RingHom.id_apply]

/-- Every filtered coefficient is the projection of an unrestricted coefficient. -/
theorem project_surjective : Function.Surjective (project A) :=
  fun x => ⟨embed A x, project_embed A x⟩

/-- The permitted variables remain algebraically independent in the unrestricted ring. -/
theorem embed_injective : Function.Injective (embed A) :=
  Function.LeftInverse.injective (project_embed A)

/-- The universal invertible leading coefficient at a variable index. -/
def unit (a : LeadingIndex A) : (FilteredCoefficients A)ˣ :=
  Units.map (project A) (UniversalCoefficients.unit A a)

/-- The leading unit is the Laurent monomial with exponent one. -/
theorem coe_unit (a : LeadingIndex A) :
    (unit A a : FilteredCoefficients A) = AddMonoidAlgebra.single (Finsupp.single a 1) 1 := by
  simp [unit, project, UniversalCoefficients.coe_unit]

/-- The inverse leading unit is the Laurent monomial with exponent negative one. -/
theorem coe_unit_inv (a : LeadingIndex A) :
    (↑((unit A a)⁻¹) : FilteredCoefficients A) =
      AddMonoidAlgebra.single (Finsupp.single a (-1)) 1 := by
  -- Units.map computes its inverse by mapping the inverse unit.
  change project A (↑((UniversalCoefficients.unit A a)⁻¹)) = _
  unfold UniversalCoefficients.unit
  rw [← (AddMonoidAlgebra.of (MvPolynomial (LowerIndex A) ℤ)
    (LeadingIndex A →₀ ℤ)).toHomUnits.map_inv]
  simp only [MonoidHom.coe_toHomUnits, AddMonoidAlgebra.of_apply]
  simp [project]

/-- The universal lower coefficient at a permitted variable index. -/
def lowerVar (a : FilteredLowerIndex A) : FilteredCoefficients A :=
  AddMonoidAlgebra.single 0 (MvPolynomial.X a)

@[simp]
theorem project_unit (a : LeadingIndex A) :
    project A (UniversalCoefficients.unit A a) = (unit A a : FilteredCoefficients A) := (rfl)

@[simp]
theorem embed_unit (a : LeadingIndex A) :
    embed A (unit A a) = (UniversalCoefficients.unit A a : UniversalCoefficients A) := by
  simp [unit, project, embed, UniversalCoefficients.coe_unit]

@[simp]
theorem project_lowerVar_of_isFiltered {a : LowerIndex A} (h : a.IsFiltered) :
    project A (UniversalCoefficients.lowerVar A a) = lowerVar A ⟨a, h⟩ := by
  simp only [project, UniversalCoefficients.lowerVar, lowerVar,
    AddMonoidAlgebra.mapRingHom_single, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [← MvPolynomial.rename_X Subtype.val (⟨a, h⟩ : FilteredLowerIndex A),
    MvPolynomial.killCompl_rename_app]

@[simp]
theorem embed_lowerVar (a : FilteredLowerIndex A) :
    embed A (lowerVar A a) = UniversalCoefficients.lowerVar A a.val := by
  simp [embed, lowerVar, UniversalCoefficients.lowerVar]

/-- A forbidden lower variable projects to zero. -/
@[simp]
theorem project_lowerVar_eq_zero {a : LowerIndex A} (h : ¬a.IsFiltered) :
    project A (UniversalCoefficients.lowerVar A a) = 0 := by
  have ha : a ∉ Set.range (Subtype.val : FilteredLowerIndex A → LowerIndex A) := by
    rintro ⟨⟨a, ha⟩, rfl⟩
    exact h ha
  simp [project, UniversalCoefficients.lowerVar,
    MvPolynomial.killCompl_X_of_notMem_range _ ha]

variable {R : Type*} [CommRing R]

open Classical in
/-- Evaluate the filtered coefficient ring at arbitrary leading units and permitted lower
scalars. -/
def lift (u : LeadingIndex A → Rˣ) (c : FilteredLowerIndex A → R) :
    FilteredCoefficients A →+* R :=
  (UniversalCoefficients.lift A u (fun a ↦ if h : a.IsFiltered then c ⟨a, h⟩ else 0)).comp
    (embed A)

@[simp]
theorem lift_unit (u : LeadingIndex A → Rˣ) (c : FilteredLowerIndex A → R)
    (a : LeadingIndex A) : lift A u c (unit A a) = u a := by
  simp [lift]

@[simp]
theorem lift_lowerVar (u : LeadingIndex A → Rˣ) (c : FilteredLowerIndex A → R)
    (a : FilteredLowerIndex A) : lift A u c (lowerVar A a) = c a := by
  simp [lift, a.property]

/-- A ring homomorphism is determined by its values on the leading units and permitted lower
coefficients. -/
@[ext high + 1]
theorem hom_ext {f g : FilteredCoefficients A →+* R}
    (hu : ∀ a, f (unit A a) = g (unit A a))
    (hc : ∀ a, f (lowerVar A a) = g (lowerVar A a)) : f = g := by
  apply (RingHom.cancel_right (project_surjective A)).mp
  apply UniversalCoefficients.hom_ext A
  · intro a
    simpa using hu a
  · intro a
    by_cases h : a.IsFiltered
    · simpa [h] using hc ⟨a, h⟩
    · simp [h]

end FilteredCoefficients

end TauCeti.KLR
