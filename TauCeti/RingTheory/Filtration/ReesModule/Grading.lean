/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.RingTheory.Filtration.ReesModule

/-!
# The internal grading of the Rees module quotient

The ranges of the homogeneous inclusions grade the quotient of the Rees module by the
degree-zero action of the ideal. This lets graded module arguments use the quotient itself.
Under `Ideal.ReesModuleQuotient.equivAssociatedGraded`, the projection to degree `n` selects
the summand `Iⁿ N / Iⁿ⁺¹ N`. We use `TauCeti.homogeneousComponent` for the resulting endomorphism.
-/

public section

namespace Ideal.ReesModuleQuotient

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (I : Ideal R) (N : Submodule R M)

/-- The degree-`n` submodule of the Rees module quotient consists of classes of monomials. -/
noncomputable def grade (n : ℕ) : Submodule R (I.ReesModuleQuotient N) :=
  LinearMap.range (of I N n)

/-- The homogeneous inclusion identifies the quotient piece with the grading submodule. -/
theorem range_of (n : ℕ) : LinearMap.range (of I N n) = grade I N n := (rfl)

/-- Every homogeneous class has a representative in the corresponding filtration step. -/
theorem range_mk (n : ℕ) : LinearMap.range (mk I N n) = grade I N n := by
  have h : of I N n ∘ₗ Submodule.mkQ _ = mk I N n := LinearMap.ext (of_mk n)
  rw [← h, LinearMap.range_comp_of_range_eq_top _ (Submodule.range_mkQ _), range_of]

/-- The degree-`n` inclusion lands in the degree-`n` submodule. -/
@[simp]
theorem of_mem_grade (n : ℕ) (x : (I.stableFiltration N).GradedPiece n) :
    of I N n x ∈ grade I N n := by
  rw [← range_of]
  exact LinearMap.mem_range_self _ _

/-- The class of a degree-`n` monomial lies in the degree-`n` submodule. -/
@[simp]
theorem mk_mem_grade (n : ℕ) (x : ↥((I.stableFiltration N).N n)) :
    mk I N n x ∈ grade I N n := by
  rw [← range_mk]
  exact LinearMap.mem_range_self _ _

/-- The inclusion of the degree-`n` quotient piece into the Rees module quotient is injective. -/
theorem of_injective (n : ℕ) : Function.Injective (of I N n) :=
  Function.LeftInverse.injective (g := coeff I N n) (coeff_of_self n)

/-- The homogeneous inclusions give an internal direct sum on the quotient itself. -/
noncomputable instance instDecomposition : DirectSum.Decomposition (grade I N) := by
  apply DirectSum.IsInternal.chooseDecomposition
  rw [← funext (range_of I N)]
  refine TauCeti.DirectSum.isInternal_of_lof
    (fun n ↦ LinearEquiv.ofInjective _ (of_injective I N n))
    (equivAssociatedGraded I N).symm ?_
  intro n x
  apply (equivAssociatedGraded I N).injective
  rw [LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of, LinearEquiv.ofInjective_apply,
    equivAssociatedGraded_of]

/-- The grading is compatible with the quotient grading of the Rees algebra. -/
instance instGradedSMul :
    SetLike.GradedSMul (TauCeti.GradedAlgebra.quotientPiece (reesAlgebra.grade I)
      (I.map (algebraMap R (reesAlgebra I)))) (grade I N) where
  smul_mem {i j} _ _ ha hx := by
    rw [← ReesQuotient.range_mk I i] at ha
    rw [← range_mk I N j] at hx
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨x, rfl⟩ := hx
    rw [mk_smul_mk]
    exact mk_mem_grade _ _ _ _

variable {I N}

/-- Every element of the degree-`n` submodule comes from the degree-`n` quotient piece. -/
theorem mem_grade_iff_exists_of {n : ℕ} {x : I.ReesModuleQuotient N} :
    x ∈ grade I N n ↔ ∃ y, of I N n y = x := by
  rw [← range_of, LinearMap.mem_range]

/-- The internal projection includes the actual quotient coefficient back in degree `n`. -/
@[simp]
theorem coe_decompose_grade (n : ℕ) (x : I.ReesModuleQuotient N) :
    (DirectSum.decompose (grade I N) x n : I.ReesModuleQuotient N) =
      of I N n (coeff I N n x) := by
  apply (equivAssociatedGraded I N).injective
  rw [equivAssociatedGraded_of, coeff_apply,
    ← DirectSum.coe_decompose_summand (R := R) (equivAssociatedGraded I N x) n]
  apply TauCeti.DirectSum.map_decompose_restrict
  intro i y hy
  obtain ⟨a, rfl⟩ := mem_grade_iff_exists_of.mp hy
  rw [equivAssociatedGraded_of]
  exact DirectSum.of_mem_summand _ _

/-- Homogeneity in degree `n` is the fixed-point condition for the coefficient projection. -/
theorem mem_grade_iff {n : ℕ} {x : I.ReesModuleQuotient N} :
    x ∈ grade I N n ↔ of I N n (coeff I N n x) = x := by
  rw [TauCeti.mem_iff_homogeneousComponent_apply_eq, TauCeti.homogeneousComponent_apply,
    coe_decompose_grade]

/-- A homogeneous class vanishes exactly when its input in the quotient piece vanishes. -/
@[simp]
theorem of_eq_zero_iff {n : ℕ} (x : (I.stableFiltration N).GradedPiece n) :
    of I N n x = 0 ↔ x = 0 :=
  map_eq_zero_iff _ (of_injective I N n)

end Ideal.ReesModuleQuotient
