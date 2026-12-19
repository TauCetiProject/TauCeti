/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Algebra

/-!
# Homogeneous symmetric functions and their specializations

The ring `Λ_R` of symmetric functions over a commutative semiring `R` is the direct sum of its
homogeneous components `Λⁿ`. As a submodule of `Λ_R`, the component of degree `n` is the summand
`DirectSum.summand R (fun k => TauCeti.stableSymmetricSubmodule R k) n`. This file shows that
membership in it can be tested in finite alphabets.

## Main results

* `TauCeti.SymmetricFunction.mem_summand_iff_forall_isHomogeneous_specialization`: a symmetric
  function has degree `n` exactly when all its specializations to finitely many variables are
  homogeneous of degree `n`.

## Implementation notes

This file is separate from `TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Algebra`, where the
specializations are defined, because the statement needs `DirectSum.summand` and hence a public
import of the namespace `TauCeti.DirectSum`, which makes `open DirectSum` ambiguous inside
`namespace TauCeti` in every file that imports it.
-/

public section

open MvPolynomial

namespace TauCeti.SymmetricFunction

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- **Homogeneity is detected in finite alphabets**: a symmetric function has degree `n` exactly
when all its specializations to finitely many variables are homogeneous of degree `n`. -/
theorem mem_summand_iff_forall_isHomogeneous_specialization {x : SymmetricFunction R} :
    x ∈ DirectSum.summand R (fun k => stableSymmetricSubmodule R k) n ↔
      ∀ d, (specialization R d x).IsHomogeneous n := by
  rw [DirectSum.mem_summand]
  refine ⟨?_, fun h => ⟨x n, ext_specialization fun d => ?_⟩⟩
  · rintro ⟨f, rfl⟩ d
    rw [specialization_of]
    exact (mem_symmetricHomogeneousSubmodule.mp (stableSymmetricProj R n d f).prop).2
  · rw [specialization_of, ← homogeneousComponent_specialization,
      homogeneousComponent_eq_self (h d)]

end TauCeti.SymmetricFunction
