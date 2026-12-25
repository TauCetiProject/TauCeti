/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Closed.Generators
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.LinearAlgebra.Basis.ExtendedIdeal

/-!
# First Koszul homology over the stationary quotient

The stationary quotient is `R ⧸ LinearMap.range φ`. When the entries of `φ` are
equations on a space of fields, this quotient describes functions on the locus
where those equations vanish.

For a split family of equations `(φ,0)` with independent part exact in degree one,
the classes of a basis of the closed summand form a basis of first homology
over the quotient by the equation ideal. The coordinates of a class are given by
reducing the original coefficients modulo that ideal. No finiteness assumption
on the basis, or properness assumption on the ideal, is needed.
-/

public section

noncomputable section

universe v

namespace TauCeti.koszulComplex

variable {R : Type*} [CommRing R] {M N P : Type v}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] (φ : Module.Dual R M) (ψ : Module.Dual R P)
  (e : (M × N) ≃ₗ[R] P) (he : ψ ∘ₗ e.toLinearMap = φ.coprod 0)
  {ι : Type*} (b : Module.Basis ι R N)

/-- A combination of closed generators is a boundary exactly when every
coefficient belongs to the equation ideal, even without exactness. -/
theorem closedClass_eq_zero_iff (n : N) :
    closedClass φ ψ e he n = 0 ↔ ∀ i, b.repr n i ∈ LinearMap.range φ := by
  rw [← LinearMap.mem_ker, ker_closedClass, b.mem_smul_top_iff]

include he in
/-- The ideal `range φ` annihilates the first homology of the Koszul complex of `ψ`.
This lets the quotient ring act on that homology. -/
theorem isTorsionBySet_homology_one_range_of_split :
    Module.IsTorsionBySet R ((koszulComplex ψ).homology 1) (LinearMap.range φ : Ideal R) := by
  have hr : LinearMap.range ψ = LinearMap.range φ := by
    rw [← LinearEquiv.range_comp e ψ, he, LinearMap.range_coprod, LinearMap.range_zero,
      sup_bot_eq]
  rw [Module.isTorsionBySet_iff_subset_annihilator, SetLike.coe_subset_coe, ← hr]
  exact range_le_annihilator_homology ψ 1

variable (hex : (koszulComplex φ).ExactAt 1)

/-- If the Koszul complex of `φ` is exact in degree one, the classes represented by
`e (0, b i)` form a basis of the first homology of `ψ` over `R ⧸ LinearMap.range φ`. -/
def stationaryBasis :
    letI := (isTorsionBySet_homology_one_range_of_split φ ψ e he).module
    Module.Basis ι (R ⧸ LinearMap.range φ) ((koszulComplex ψ).homology 1) := by
  letI := (isTorsionBySet_homology_one_range_of_split φ ψ e he).module
  exact .ofRepr ((homologyOneEquivQuotient φ ψ e he hex ≪≫ₗ
    b.quotSMulEquiv (LinearMap.range φ)).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective)

/-- Reduce the coordinates of a representative modulo the equation ideal. -/
@[simp] theorem stationaryBasis_repr_closedClass (n : N) (i : ι) :
    letI := (isTorsionBySet_homology_one_range_of_split φ ψ e he).module
    (stationaryBasis φ ψ e he b hex).repr (closedClass φ ψ e he n) i =
      Ideal.Quotient.mk _ (b.repr n i) := by
  let _ := (isTorsionBySet_homology_one_range_of_split φ ψ e he).module
  rw [stationaryBasis, LinearEquiv.extendScalarsOfSurjective_apply,
    LinearEquiv.trans_apply, homologyOneEquivQuotient_closedClass, Module.Basis.quotSMulEquiv_mk]

/-- To read the class of any cycle, express it in the split coordinates, project to
the closed summand and reduce modulo the equations. -/
theorem stationaryBasis_repr_classOne (x : LinearMap.ker ψ) (i : ι) :
    letI := (isTorsionBySet_homology_one_range_of_split φ ψ e he).module
    (stationaryBasis φ ψ e he b hex).repr (classOne ψ x) i =
      Ideal.Quotient.mk _ (b.repr (e.symm x.val).2 i) := by
  rw [classOne_eq_closedClass φ ψ e he hex, stationaryBasis_repr_closedClass]

/-- A basis vector is represented by the corresponding closed generator. -/
@[simp] theorem stationaryBasis_apply (i : ι) :
    letI := (isTorsionBySet_homology_one_range_of_split φ ψ e he).module
    stationaryBasis φ ψ e he b hex i = closedClass φ ψ e he (b i) := by
  classical
  let _ := (isTorsionBySet_homology_one_range_of_split φ ψ e he).module
  apply (stationaryBasis φ ψ e he b hex).repr.injective
  rw [Module.Basis.repr_self]
  ext j
  rw [stationaryBasis_repr_closedClass, b.repr_self]
  by_cases h : i = j <;> simp [h]

end TauCeti.koszulComplex
