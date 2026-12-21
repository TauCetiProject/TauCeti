/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Filtration.ReesModule.Grading

/-!
# The Rees quotient of the regular module

For the adic filtration on the regular module, the Rees module uses polynomial vectors
and the Rees algebra uses polynomials. After quotienting by the action of the ideal,
`Ideal.ReesModuleQuotient.regularEquiv` identifies the module with the ring acting on
itself by multiplication. This lets one apply graded module results to the ring while
keeping the same homogeneous coordinates. The theorems
`Ideal.ReesModuleQuotient.regularEquiv_mem_quotientPiece_iff` and
`Ideal.ReesModuleQuotient.regularEquiv_symm_mem_grade_iff` transport degree membership
in both directions.

The comparison uses `Ideal.Filtration.AssociatedGraded.stableFiltrationTopEquiv` between
the two direct sums. The coefficient and inclusion formulas identify the projections
on the two quotient carriers.
-/

public section

namespace Ideal.ReesModuleQuotient

open Filtration.AssociatedGraded

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- The Rees module quotient of the regular module is the regular module over the
Rees quotient ring. -/
noncomputable def regularEquiv :
    I.ReesModuleQuotient (⊤ : Ideal R) ≃ₗ[I.ReesQuotient] I.ReesQuotient :=
  AddEquiv.toLinearEquiv
    (((equivAssociatedGraded I ⊤).toAddEquiv.trans
      (stableFiltrationTopEquiv I).toAddEquiv).trans
      (ReesQuotient.equivAssociatedGraded I).symm.toAddEquiv) fun q x ↦ by
    -- The composite additive equivalence applies the three underlying functions in order.
    change (ReesQuotient.equivAssociatedGraded I).symm
      (stableFiltrationTopEquiv I (equivAssociatedGraded I ⊤ (q • x))) =
      q • (ReesQuotient.equivAssociatedGraded I).symm
        (stableFiltrationTopEquiv I (equivAssociatedGraded I ⊤ x))
    simp only [equivAssociatedGraded_smul, map_smul, smul_eq_mul, map_mul,
      AlgEquiv.symm_apply_apply]

variable {I}

/-- The two comparisons with the associated graded direct sums commute. -/
theorem regularEquiv_apply (x : I.ReesModuleQuotient (⊤ : Ideal R)) :
    regularEquiv I x = (ReesQuotient.equivAssociatedGraded I).symm
      (stableFiltrationTopEquiv I (equivAssociatedGraded I ⊤ x)) := (rfl)

/-- The inverse comparison passes through the inverse regular module comparison on direct sums. -/
theorem regularEquiv_symm_apply (q : I.ReesQuotient) :
    (regularEquiv I).symm q = (equivAssociatedGraded I ⊤).symm
      ((stableFiltrationTopEquiv I).symm (ReesQuotient.equivAssociatedGraded I q)) := (rfl)

/-- A homogeneous module class goes to the ring class with the same representative. -/
@[simp]
theorem regularEquiv_mk (n : ℕ) (x : ↥((I.stableFiltration (⊤ : Ideal R)).N n)) :
    regularEquiv I (mk I ⊤ n x) =
      ReesQuotient.mk I n ⟨(x : R), stableFiltration_top_N I n ▸ x.property⟩ := by
  rw [regularEquiv_apply, equivAssociatedGraded_mk, stableFiltrationTopEquiv_mk,
    ReesQuotient.equivAssociatedGraded_symm_mk]

/-- A homogeneous ring class goes back to the corresponding module class. -/
@[simp]
theorem regularEquiv_symm_mk (n : ℕ) (x : ↥(I ^ n)) :
    (regularEquiv I).symm (ReesQuotient.mk I n x) =
      mk I ⊤ n ⟨(x : R), (stableFiltration_top_N I n).symm ▸ x.property⟩ := by
  rw [LinearEquiv.symm_apply_eq, regularEquiv_mk]

/-- Inclusions of quotient pieces commute with the regular module comparison. -/
@[simp]
theorem regularEquiv_of (n : ℕ) (x : (I.stableFiltration (⊤ : Ideal R)).GradedPiece n) :
    regularEquiv I (of I ⊤ n x) = ReesQuotient.of I n (gradedPieceTopEquiv I n x) := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
  rw [of_mk, regularEquiv_mk, gradedPieceTopEquiv_mk, ReesQuotient.of_mk]

/-- The ring coefficient of the comparison is the corresponding module coefficient. -/
@[simp]
theorem coeff_regularEquiv (n : ℕ) (x : I.ReesModuleQuotient (⊤ : Ideal R)) :
    ReesQuotient.coeff I n (regularEquiv I x) =
      gradedPieceTopEquiv I n (coeff I ⊤ n x) := by
  rw [ReesQuotient.coeff_apply, regularEquiv_apply, AlgEquiv.apply_symm_apply,
    stableFiltrationTopEquiv_apply, coeff_apply]

/-- The inverse comparison includes a ring coefficient as a module coefficient. -/
@[simp]
theorem regularEquiv_symm_of (n : ℕ) (x : I.GradedPiece n) :
    (regularEquiv I).symm (ReesQuotient.of I n x) =
      of I ⊤ n ((gradedPieceTopEquiv I n).symm x) := by
  rw [LinearEquiv.symm_apply_eq, regularEquiv_of, LinearEquiv.apply_symm_apply]

/-- The module coefficient of the inverse comparison is the corresponding ring coefficient. -/
@[simp]
theorem coeff_regularEquiv_symm (n : ℕ) (q : I.ReesQuotient) :
    coeff I (⊤ : Ideal R) n ((regularEquiv I).symm q) =
      (gradedPieceTopEquiv I n).symm (ReesQuotient.coeff I n q) := by
  rw [LinearEquiv.eq_symm_apply, ← coeff_regularEquiv, LinearEquiv.apply_symm_apply]

/-- The regular module comparison preserves and reflects membership in each degree. -/
@[simp high]
theorem regularEquiv_mem_quotientPiece_iff {n : ℕ} {x : I.ReesModuleQuotient (⊤ : Ideal R)} :
    regularEquiv I x ∈ TauCeti.GradedAlgebra.quotientPiece (reesAlgebra.grade I)
      (I.map (algebraMap R (reesAlgebra I))) n ↔ x ∈ grade I ⊤ n := by
  rw [← ReesQuotient.range_of, LinearMap.mem_range, mem_grade_iff_exists_of]
  constructor
  · rintro ⟨y, hy⟩
    rw [← LinearEquiv.symm_apply_eq, regularEquiv_symm_of] at hy
    exact ⟨_, hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, (regularEquiv_of n y).symm⟩

/-- The inverse regular module comparison preserves and reflects membership in each degree. -/
@[simp]
theorem regularEquiv_symm_mem_grade_iff {n : ℕ} {q : I.ReesQuotient} :
    (regularEquiv I).symm q ∈ grade I ⊤ n ↔
      q ∈ TauCeti.GradedAlgebra.quotientPiece (reesAlgebra.grade I)
        (I.map (algebraMap R (reesAlgebra I))) n := by
  rw [← regularEquiv_mem_quotientPiece_iff, LinearEquiv.apply_symm_apply]

end Ideal.ReesModuleQuotient
