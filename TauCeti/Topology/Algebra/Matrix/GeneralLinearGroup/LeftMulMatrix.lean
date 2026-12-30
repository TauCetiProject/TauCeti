/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LeftMulMatrix
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# The left multiplication embedding of units is a closed embedding

Let `S` be an algebra over a topological commutative ring `R`, with a finite basis
`b : Module.Basis ι R S`, and give `S` the module topology. The matrix of left multiplication by
`x` is linear in `x`, and `x` is recovered from it as a linear function of the matrix, namely as the
value at `1`. So `Algebra.leftMulMatrix b : S → Matrix ι ι R` and the induced homomorphism of unit
groups `TauCeti.unitsLeftMulMatrix b : Sˣ →* GL ι R` are closed embeddings when `R` is Hausdorff.

Over a complete nontrivially normed field, every Hausdorff vector space topology on a
finite-dimensional algebra is the module topology (`isModuleTopologyOfFiniteDimensional`).

## Main results

* `TauCeti.continuous_unitsLeftMulMatrix`: the left multiplication embedding is continuous.
* `Algebra.isClosedEmbedding_leftMulMatrix`, `TauCeti.isClosedEmbedding_unitsLeftMulMatrix`: the
  left multiplication embeddings of `S` and of `Sˣ` are closed when `R` is Hausdorff.
-/

public section

open Topology

namespace TauCeti

variable {R S ι : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R] [Ring S] [Algebra R S] [TopologicalSpace S] [IsModuleTopology R S]

/-- The matrix of left multiplication by `x` depends continuously on `x`. -/
@[fun_prop]
theorem _root_.Algebra.continuous_leftMulMatrix (b : Module.Basis ι R S) :
    Continuous (Algebra.leftMulMatrix b) :=
  IsModuleTopology.continuous_of_linearMap (Algebra.leftMulMatrix b).toLinearMap

/-- **The left multiplication embedding of units is continuous**: `x ↦ leftMulMatrix b x` from
`Sˣ` to `GL ι R`, for `S` with a finite basis and the module topology. -/
@[fun_prop]
theorem continuous_unitsLeftMulMatrix (b : Module.Basis ι R S) :
    Continuous (unitsLeftMulMatrix b) := by
  refine (Units.continuous_map (f := (Algebra.leftMulMatrix b).toRingHom.toMonoidHom)
    (Algebra.continuous_leftMulMatrix b)).congr fun x ↦ ?_
  ext : 1
  simp

/-- Over a Hausdorff ring, an algebra with a finite basis and the module topology is a closed
subspace of the matrices, through left multiplication. -/
theorem _root_.Algebra.isClosedEmbedding_leftMulMatrix [T2Space R] (b : Module.Basis ι R S) :
    IsClosedEmbedding (Algebra.leftMulMatrix b) := by
  have := IsModuleTopology.toContinuousAdd R S
  exact Function.LeftInverse.isClosedEmbedding
    (f := (LinearMap.applyₗ (1 : S)).comp (Matrix.toLin b b).toLinearMap)
    (fun x ↦ by simp [← Algebra.toMatrix_lmul_eq])
    (IsModuleTopology.continuous_of_linearMap _) (Algebra.continuous_leftMulMatrix b)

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
