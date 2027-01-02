/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# The algebra of continuous linear endomorphisms

For a topological `R`-module `M` with a compatible action of a commutative semiring `S`, for
instance `S = R`, forgetting continuity is an `S`-algebra homomorphism from the continuous
`R`-linear endomorphisms of `M` to its `R`-linear endomorphisms. Composing with it turns an action
of an algebra by continuous operators into an action by linear maps, to which the algebraic API
for representations applies.

## Main definitions

* `ContinuousLinearMap.toLinearMapAlgHom`: the coercion `(M →L[R] M) →ₐ[S] Module.End R M`. It is
  the algebra version of Mathlib's `ContinuousLinearMap.toLinearMapRingHom`.
-/

public section

namespace ContinuousLinearMap

variable (S R M : Type*) [CommSemiring S] [Semiring R] [TopologicalSpace M] [AddCommGroup M]
  [Module R M] [Module S M] [SMulCommClass R S M] [SMul S R] [IsScalarTower S R M]
  [ContinuousConstSMul S M] [IsTopologicalAddGroup M]

/-- Forgetting continuity, as an `S`-algebra homomorphism from the continuous `R`-linear
endomorphisms of `M` to its `R`-linear endomorphisms. -/
def toLinearMapAlgHom : (M →L[R] M) →ₐ[S] Module.End R M where
  __ := toLinearMapRingHom
  commutes' _ := rfl

variable {R M}

@[simp]
theorem toLinearMapAlgHom_apply (f : M →L[R] M) :
    toLinearMapAlgHom S R M f = (f : M →ₗ[R] M) :=
  (rfl)

end ContinuousLinearMap
