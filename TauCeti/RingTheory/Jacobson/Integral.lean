/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import TauCeti.RingTheory.Ideal.Extended
import TauCeti.RingTheory.Ideal.GoingUp

/-!
# The Jacobson radical of an integral algebra

Let `A` be an integral algebra over a commutative ring `R`, for instance one that is finitely
generated as an `R`-module; `A` need not be commutative. The image of the Jacobson radical of `R`
lies in the Jacobson radical of `A` (`Ideal.map_le_ringJacobson_of_isIntegral`).

## Main results

* `TauCeti.Ring.algebraMap_mem_jacobson`: the image of an element of the Jacobson radical of `R`
  lies in the Jacobson radical of an integral `R`-algebra.
* `RingHom.ker_le_jacobson_of_forall_mem_smul_top`: a ring homomorphism from an integral
  `R`-algebra `A` with kernel in `I A`, for an ideal `I` in the Jacobson radical of `R`, has kernel
  in the Jacobson radical of `A`.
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

/-- **A homomorphism with kernel in `I A` has kernel in the radical.** Let `A` be an integral
`R`-algebra and `I` an ideal of `R` in the Jacobson radical. If every element of the kernel of a
ring homomorphism `f` from `A` lies in `I A`, then the kernel lies in the Jacobson radical of
`A`. -/
theorem _root_.RingHom.ker_le_jacobson_of_forall_mem_smul_top {B : Type*} [Semiring B] (f : A →+* B)
    {I : Ideal R} (hI : I ≤ Ring.jacobson R) (hf : ∀ x, f x = 0 → x ∈ I • (⊤ : Submodule R A)) :
    RingHom.ker f ≤ Ring.jacobson A := fun x hx ↦
  Ideal.map_le_ringJacobson_of_isIntegral hI ((Ideal.mem_map_algebraMap_iff I).mpr (hf x hx))

/-- **`ϖ A` lies in the Jacobson radical** of an integral algebra `A` over a ring that is
`ϖ`-adically complete. -/
theorem span_algebraMap_le_jacobson (ϖ : R) [IsAdicComplete (Ideal.span {ϖ}) R] :
    Ideal.span {algebraMap R A ϖ} ≤ Ring.jacobson A := by
  simpa [Ideal.map_span] using
    Ideal.map_le_ringJacobson_of_isIntegral (B := A) (IsAdicComplete.le_jacobson (Ideal.span {ϖ}))

end TauCeti
