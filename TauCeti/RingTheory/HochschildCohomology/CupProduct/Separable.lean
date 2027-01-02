/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HochschildCohomology.CupProduct.GradedAlgebra
public import TauCeti.RingTheory.SeparabilityIdempotent
import TauCeti.RingTheory.HochschildCohomology.Separable

/-!
# The Hochschild cohomology algebra of a separable algebra

Let `A` be an algebra over a commutative ring `R` with a separability idempotent. Then
`HHⁿ(A, A) = 0` for every `n > 0`, so the Hochschild cohomology algebra `⨁ n, HHⁿ(A, A)` is equal to
its part of degree zero, which is the centre of `A`.

## Main results

* `TauCeti.gradedHochschildBimoduleCohomologyZeroAlgHom_bijective_of_isSeparabilityIdempotent`:
  the inclusion of the centre of `A` into the Hochschild cohomology algebra is bijective.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, §9.2.
-/

public section

open scoped TensorProduct

namespace TauCeti

/-- **The Hochschild cohomology algebra of a separable algebra is its centre.** -/
theorem gradedHochschildBimoduleCohomologyZeroAlgHom_bijective_of_isSeparabilityIdempotent
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {e : A ⊗[R] A}
    (he : IsSeparabilityIdempotent R A e) :
    Function.Bijective (gradedHochschildBimoduleCohomologyZeroAlgHom R A) :=
  gradedHochschildBimoduleCohomologyZeroAlgHom_bijective_iff.2
    (hochschildBimoduleCohomology.subsingleton_succ_of_isSeparabilityIdempotent A he)

end TauCeti
