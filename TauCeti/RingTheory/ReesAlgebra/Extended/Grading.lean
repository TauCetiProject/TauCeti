/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Grading
public import TauCeti.RingTheory.GradedAlgebra.Subalgebra
public import TauCeti.RingTheory.ReesAlgebra.Extended
import TauCeti.Algebra.MonoidAlgebra.Grading

/-!
# The grading of the extended Rees algebra

The extended Rees algebra `R[It, t⁻¹]` of an ideal `I` is a homogeneous subalgebra of the Laurent
polynomial ring `R[T;T⁻¹]`, so it is graded by the integers: the piece of degree `n` consists of the
monomials `r Tⁿ` with `r ∈ Iⁿ`, where `Iⁿ = R` for `n ≤ 0`. The parameter `t⁻¹` has degree `-1`, and
the elements `a t` with `a ∈ I` have degree `1`. In this way the extended Rees algebra encodes the
`I`-adic filtration of `R`, extended by `R` in negative degrees: its piece of degree `n` is the
`n`-th step, and multiplication by `t⁻¹` is the inclusion of a step into the previous one.

## Main definitions

* `Ideal.extendedReesAlgebra.grade I n`: the piece of degree `n`.
* `Ideal.extendedReesAlgebra.gradedAlgebra`: these pieces grade the extended Rees algebra.

## Main results

* `Ideal.extendedReesAlgebra.mem_grade_iff`: the elements of degree `n` are the monomials `r Tⁿ`
  with `r ∈ Iⁿ`.
* `Ideal.extendedReesAlgebra.mem_grade_iff_C_coeff_mul_T`: an element has degree `n` exactly when it
  is its monomial of degree `n`.

## References

* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, §4.5.
-/

public section

open LaurentPolynomial

namespace Ideal

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- The extended Rees algebra is a homogeneous subalgebra of the Laurent polynomial ring. -/
theorem isHomogeneous_extendedReesAlgebra :
    DirectSum.SetLike.IsHomogeneous (AddMonoidAlgebra.grade R) I.extendedReesAlgebra := by
  rw [← adjoin_eq_extendedReesAlgebra]
  refine Algebra.isHomogeneous_adjoin ?_
  rintro _ (rfl | ⟨a, -, rfl⟩)
  · exact ⟨-1, AddMonoidAlgebra.single_mem_grade _ _⟩
  · exact ⟨1, by simpa only [← single_eq_C_mul_T] using AddMonoidAlgebra.single_mem_grade _ _⟩

namespace extendedReesAlgebra

/-- The piece of degree `n` of the extended Rees algebra: the monomials `r Tⁿ` with `r ∈ Iⁿ`. -/
noncomputable abbrev grade (n : ℤ) : Submodule R I.extendedReesAlgebra :=
  I.extendedReesAlgebra.grading (AddMonoidAlgebra.grade R) n

/-- The extended Rees algebra is graded by the powers of `T`. -/
noncomputable instance gradedAlgebra : GradedAlgebra (grade I) :=
  Subalgebra.gradedAlgebra I.isHomogeneous_extendedReesAlgebra

variable {I}

/-- An element of the extended Rees algebra has degree `n` exactly when it is its monomial of
degree `n`. -/
theorem mem_grade_iff_C_coeff_mul_T {n : ℤ} {f : I.extendedReesAlgebra} :
    f ∈ grade I n ↔ C ((f : R[T;T⁻¹]).coeff n) * T n = (f : R[T;T⁻¹]) := by
  rw [Subalgebra.mem_grading_iff, ← single_eq_C_mul_T]
  exact ⟨AddMonoidAlgebra.single_coeff_eq_of_mem_grade,
    fun h ↦ h ▸ AddMonoidAlgebra.single_mem_grade _ _⟩

/-- The elements of degree `n` of the extended Rees algebra are the monomials `r Tⁿ` with
`r ∈ Iⁿ`. -/
theorem mem_grade_iff {n : ℤ} {f : I.extendedReesAlgebra} :
    f ∈ grade I n ↔ ∃ r ∈ I ^ n.toNat, C r * T n = (f : R[T;T⁻¹]) := by
  refine ⟨fun h ↦ ⟨_, mem_extendedReesAlgebra_iff.mp f.property n,
    mem_grade_iff_C_coeff_mul_T.mp h⟩, ?_⟩
  rintro ⟨r, -, hr⟩
  rw [Subalgebra.mem_grading_iff, ← hr, ← single_eq_C_mul_T]
  exact AddMonoidAlgebra.single_mem_grade n r

/-- The monomial `r Tⁿ` of the extended Rees algebra has degree `n`. -/
theorem C_mul_T_mem_grade {n : ℤ} {r : R} (h : C r * T n ∈ I.extendedReesAlgebra) :
    (⟨C r * T n, h⟩ : I.extendedReesAlgebra) ∈ grade I n :=
  mem_grade_iff.mpr ⟨r, C_mul_T_mem_extendedReesAlgebra_iff.mp h, rfl⟩

variable (I) in
/-- The parameter `t⁻¹` has degree `-1`. -/
theorem tInv_mem_grade : tInv I ∈ grade I (-1) :=
  mem_grade_iff.mpr ⟨1, by simp, by simp⟩

end extendedReesAlgebra

end Ideal
