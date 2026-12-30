/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Connected.TotallyDisconnected
import TauCeti.Topology.Connected.TotallyDisconnected

/-!
# Total disconnectedness of the module topology

Basis coordinates give a continuous injection into a product of copies of the scalars.
This transfers total disconnectedness to free modules without requiring a finite basis
or compact scalars.
-/

public section

namespace TauCeti.ModuleTopology

variable {K V ι : Type*} [Semiring K] [TopologicalSpace K] [IsTopologicalSemiring K]
  [AddCommMonoid V] [Module K V] [TopologicalSpace V] [IsModuleTopology K V]

/-- Over a totally disconnected topological semiring, the module topology on a module
with a basis is totally disconnected, even for an infinite basis. -/
theorem totallyDisconnectedSpace (b : Module.Basis ι K V) [TotallyDisconnectedSpace K] :
    TotallyDisconnectedSpace V :=
  .of_injective_continuous_apply (fun x i ↦ b.coord i x)
    (fun _ _ h ↦ b.ext_elem (congrFun h))
    (fun i ↦ IsModuleTopology.continuous_of_linearMap (b.coord i))

end TauCeti.ModuleTopology
