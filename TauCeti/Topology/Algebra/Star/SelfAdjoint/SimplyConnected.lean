/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Algebra.Star.Module
public import Mathlib.Basic.Real.Star
public import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.Basic

/-!
# The self-adjoint part of a real topological vector space is simply connected

Let `A` be a real topological vector space with a star operation that is `ℝ`-linear. Its
self-adjoint part `selfAdjoint A` is a real vector subspace, so it is contractible and hence simply
connected; when `A` is locally convex, so is the subspace, which is therefore locally path
connected. For instance, this applies to the Hermitian matrices `selfAdjoint (Matrix m m 𝕜)`. These
instances let covering-space lifting criteria, such as
`IsCoveringMap.existsUnique_continuousMap_lifts`, apply to maps out of a self-adjoint part.

## Main results

* `TauCeti.instSimplyConnectedSpaceSelfAdjoint`: the self-adjoint part is simply connected.
* `TauCeti.instLocallyPathConnectedSpaceSelfAdjoint`: in a locally convex space, it is locally
  path connected.
-/

public section

namespace TauCeti

variable {A : Type*} [AddCommGroup A] [Module ℝ A] [StarAddMonoid A] [StarModule ℝ A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul ℝ A]

/-- The self-adjoint part of a real topological vector space is simply connected, since it is a
real vector subspace. -/
instance instSimplyConnectedSpaceSelfAdjoint : SimplyConnectedSpace (selfAdjoint A) :=
  inferInstanceAs (SimplyConnectedSpace (selfAdjoint.submodule ℝ A))

/-- The self-adjoint part of a real locally convex space is locally path connected, since it is a
real vector subspace. -/
instance instLocallyPathConnectedSpaceSelfAdjoint [LocallyConvexSpace ℝ A] :
    LocallyPathConnectedSpace (selfAdjoint A) :=
  inferInstanceAs (LocallyPathConnectedSpace (selfAdjoint.submodule ℝ A))

end TauCeti
