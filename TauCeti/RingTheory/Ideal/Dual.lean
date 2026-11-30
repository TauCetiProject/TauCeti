/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Ideal.Defs

/-!
# Linear maps and functionals on ideals

In a commutative semiring `R`, any two elements `j, k` of an ideal `I` satisfy `j • k = k • j`
inside `I`, so every `R`-linear map `h : I →ₗ[R] M` satisfies `(j : R) • h k = (k : R) • h j`
(`Ideal.linearMap_smul_comm`). In particular, any linear functional `h : Module.Dual R I`
satisfies `(j : R) * h k = (k : R) * h j` (`Ideal.dual_apply_mul_comm`).

## Main results

* `Ideal.linearMap_smul_comm`: `(j : R) • h k = (k : R) • h j` for `h : I →ₗ[R] M`.
* `Ideal.dual_apply_mul_comm`: `(j : R) * h k = (k : R) * h j` for `h : Module.Dual R I`.
-/

public section

namespace Ideal

/-- Over a commutative semiring `R`, any `R`-linear map `h : I →ₗ[R] M` out of an ideal `I`
satisfies `(j : R) • h k = (k : R) • h j`. -/
theorem linearMap_smul_comm {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {I : Ideal R} (h : I →ₗ[R] M) (j k : I) :
    (j : R) • h k = (k : R) • h j := by
  have hjk : (j : R) • k = (k : R) • j := Subtype.ext (mul_comm (j : R) (k : R))
  simpa [map_smul] using congrArg h hjk

/-- Over a commutative semiring `R`, any `R`-linear functional `h : Module.Dual R I` on an ideal
`I` satisfies `(j : R) * h k = (k : R) * h j`. -/
theorem dual_apply_mul_comm {R : Type*} [CommSemiring R] {I : Ideal R}
    (h : Module.Dual R I) (j k : I) :
    (j : R) * h k = (k : R) * h j :=
  linearMap_smul_comm h j k

end Ideal
