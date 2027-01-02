/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LeftMulMatrix
public import TauCeti.Topology.Algebra.Algebra.LeftMulMatrix
import Mathlib.Topology.Algebra.Group.Units

/-!
# The left multiplication embedding of units is a closed embedding

Let `S` be an algebra over a topological commutative ring `R`, with a finite basis
`b : Module.Basis ι R S`, and give `S` the module topology. The left multiplication embedding
`Algebra.leftMulMatrix b : S → Matrix ι ι R` is continuous, and closed when `R` is Hausdorff
(`Algebra.isClosedEmbedding_leftMulMatrix`). So the same holds for the induced homomorphism of unit
groups `TauCeti.unitsLeftMulMatrix b : Sˣ →* GL ι R`.

## Main results

* `TauCeti.continuous_unitsLeftMulMatrix`: the left multiplication embedding is continuous.
* `TauCeti.isClosedEmbedding_unitsLeftMulMatrix`: it is a closed embedding when `R` is Hausdorff.
-/

public section

open Topology

namespace TauCeti

variable {R S ι : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R] [Ring S] [Algebra R S] [TopologicalSpace S] [IsModuleTopology R S]

/-- **The left multiplication embedding of units is continuous**: `x ↦ leftMulMatrix b x` from
`Sˣ` to `GL ι R`, for `S` with a finite basis and the module topology. -/
@[fun_prop]
theorem continuous_unitsLeftMulMatrix (b : Module.Basis ι R S) :
    Continuous (unitsLeftMulMatrix b) := by
  refine (Units.continuous_map (f := (Algebra.leftMulMatrix b).toRingHom.toMonoidHom)
    (Algebra.continuous_leftMulMatrix b)).congr fun x ↦ ?_
  ext : 1
  simp

/-- Over a Hausdorff ring `R`, the unit group of an algebra with a finite basis and the module
topology is a closed subgroup of `GL ι R`, through left multiplication. -/
theorem isClosedEmbedding_unitsLeftMulMatrix [T2Space R] (b : Module.Basis ι R S) :
    IsClosedEmbedding (unitsLeftMulMatrix b) := by
  have : Module.Finite R S := Module.Finite.of_basis b
  have := IsModuleTopology.isTopologicalRing R S
  have := (Algebra.isClosedEmbedding_leftMulMatrix b).isEmbedding.t2Space
  convert Topology.IsClosedEmbedding.units_map
    (f := (Algebra.leftMulMatrix b).toRingHom.toMonoidHom)
    (Algebra.isClosedEmbedding_leftMulMatrix b)
  ext : 2
  simp

end TauCeti
