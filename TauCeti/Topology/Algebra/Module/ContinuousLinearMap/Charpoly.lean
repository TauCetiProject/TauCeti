/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining

/-!
# The Cayley–Hamilton theorem for continuous linear maps

A continuous linear endomorphism `u` of a finite free topological module is killed by the
characteristic polynomial of its underlying linear map, evaluated in the algebra of continuous
linear endomorphisms. This transports `LinearMap.aeval_self_charpoly` along
`ContinuousLinearMap.toLinearMap_aeval`, for use with operator-algebraic constructions such as the
exponential `exp (t • u)`, which live in the algebra of continuous linear maps.
-/

public section

namespace ContinuousLinearMap

variable {R M : Type*} [CommRing R] [TopologicalSpace M] [AddCommGroup M] [Module R M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul R M] [Module.Free R M] [Module.Finite R M]

/-- **The Cayley–Hamilton theorem for continuous linear maps.** The characteristic polynomial of
a continuous linear endomorphism `u` of a finite free module kills `u`. -/
theorem aeval_self_charpoly (u : M →L[R] M) :
    Polynomial.aeval u (u : M →ₗ[R] M).charpoly = 0 :=
  coe_injective <| by
    rw [toLinearMap_aeval, toLinearMap_zero]
    exact LinearMap.aeval_self_charpoly _

end ContinuousLinearMap
