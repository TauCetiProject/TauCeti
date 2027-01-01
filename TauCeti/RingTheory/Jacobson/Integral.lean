/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import TauCeti.RingTheory.Ideal.GoingUp

/-!
# The Jacobson radical of an integral algebra

Let `A` be an integral algebra over a commutative ring `R`, for instance one that is finitely
generated as an `R`-module; `A` need not be commutative. The image of the Jacobson radical of `R`
lies in the Jacobson radical of `A` (`Ideal.map_le_ringJacobson_of_isIntegral`).

## Main results

* `TauCeti.Ring.algebraMap_mem_jacobson`: the image of an element of the Jacobson radical of `R`
  lies in the Jacobson radical of an integral `R`-algebra.
* `TauCeti.span_algebraMap_le_jacobson`: if `R` is `ϖ`-adically complete then `ϖ A` lies in the
  Jacobson radical of `A`.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., GTM 131, Springer (2001),
  Corollary (5.9).
-/

public section

namespace TauCeti

namespace Ring

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Algebra.IsIntegral R A]

/-- **The radical of the base lies in the radical of an integral algebra.** If `A` is an integral
`R`-algebra, not necessarily commutative, and `r` lies in the Jacobson radical of `R`, then
`algebraMap R A r` lies in the Jacobson radical of `A`. -/
theorem algebraMap_mem_jacobson {r : R} (hr : r ∈ Ring.jacobson R) :
    algebraMap R A r ∈ Ring.jacobson A :=
  Ideal.map_le_ringJacobson_of_isIntegral le_rfl (Ideal.mem_map_of_mem _ hr)

end Ring

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Algebra.IsIntegral R A]

/-- **`ϖ A` lies in the Jacobson radical** of an integral algebra `A` over a ring that is
`ϖ`-adically complete. -/
theorem span_algebraMap_le_jacobson (ϖ : R) [IsAdicComplete (Ideal.span {ϖ}) R] :
    Ideal.span {algebraMap R A ϖ} ≤ Ring.jacobson A := by
  simpa [Ideal.map_span] using
    Ideal.map_le_ringJacobson_of_isIntegral (B := A) (IsAdicComplete.le_jacobson (Ideal.span {ϖ}))

end TauCeti
