/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.Module.GradedModule.Trivial
public import TauCeti.LinearAlgebra.Graded.LinearMap

/-!
# The trivial grading of an algebra

The trivial grading `TauCeti.trivialGrading` of `TauCeti.Algebra.Module.GradedModule.Trivial`,
concentrated in degree zero, is an internal `GradedAlgebra` when the module is an algebra.  This
file records that instance, whose decomposition and degree projection come from the module-level
file, and shows that the unit map `Algebra.linearMap R A` from `trivialGrading R R` into any
`ℤ`-indexed family `𝒜` with `1 ∈ 𝒜 0` has degree `0`.  This grading is the canonical target for
augmentations of integer-graded algebras and the grading of coefficients in degree-zero examples.

## Main results

* `TauCeti.instGradedAlgebraTrivialGrading`: the trivial grading of an algebra is a graded algebra.
* `TauCeti.isHomogeneous_algebraLinearMap`: `Algebra.linearMap R A` is homogeneous of degree `0`
  from `trivialGrading R R` to `𝒜` whenever `[SetLike.GradedOne 𝒜]`.
* `TauCeti.algebraMap_mem_of_mem_trivialGrading`: `algebraMap R A` sends each piece of
  `trivialGrading R R` into the piece of `𝒜` of the same degree.
-/

public section

namespace TauCeti

section Algebra

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- The trivial grading is an internal grading: an element is its own degree-zero component, and
all nonzero-degree components vanish. -/
instance instGradedAlgebraTrivialGrading : GradedAlgebra (trivialGrading R A) where
  one_mem := by simp
  mul_mem := by
    intro p q a b ha hb
    rcases (mem_trivialGrading_iff R A).mp ha with rfl | rfl
    · rcases (mem_trivialGrading_iff R A).mp hb with rfl | rfl <;> simp
    · simp
  __ := instDecompositionTrivialGrading R A

end Algebra

/-- The algebra unit map `Algebra.linearMap R A` is homogeneous of degree `0` from the trivially
graded base ring `trivialGrading R R` into any `ℤ`-indexed family `𝒜` with `1 ∈ 𝒜 0`. -/
theorem isHomogeneous_algebraLinearMap {R A σ : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [SetLike σ A] [ZeroMemClass σ A] [SMulMemClass σ R A] (𝒜 : ℤ → σ) [SetLike.GradedOne 𝒜] :
    LinearMap.IsHomogeneous (Algebra.linearMap R A) (trivialGrading R R) 𝒜 0 :=
  LinearMap.isHomogeneous_def.mpr fun _ r hr => by
    rcases (mem_trivialGrading_iff R R).mp hr with rfl | rfl
    · rw [add_zero, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
      exact SMulMemClass.smul_mem r (SetLike.one_mem_graded 𝒜)
    · simp

/-- The algebra map sends the degree-`i` piece of the trivially graded base ring
`trivialGrading R R` into `𝒜 i`. This is the compatibility hypothesis for extending scalars
from `trivialGrading R R` to `𝒜`. -/
theorem algebraMap_mem_of_mem_trivialGrading {R A σ : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [SetLike σ A] [ZeroMemClass σ A] [SMulMemClass σ R A] (𝒜 : ℤ → σ)
    [SetLike.GradedOne 𝒜] ⦃i : ℤ⦄ ⦃r : R⦄ (hr : r ∈ trivialGrading R R i) :
    algebraMap R A r ∈ 𝒜 i := by
  simpa using (isHomogeneous_algebraLinearMap 𝒜).map_mem hr

end TauCeti
