/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Instances.Matrix
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# The left multiplication embedding of an algebra is a closed embedding

Let `S` be an algebra over a topological commutative ring `R`, with a finite basis
`b : Module.Basis ι R S`, and give `S` the module topology. The matrix of left multiplication by
`x` is linear in `x`, and `x` is recovered from it as a linear function of the matrix, namely as the
value at `1`. So `Algebra.leftMulMatrix b : S → Matrix ι ι R` is continuous, and it is a closed
embedding when `R` is Hausdorff.

Over a complete nontrivially normed field, every Hausdorff vector space topology on a
finite-dimensional algebra is the module topology (`isModuleTopologyOfFiniteDimensional`).

## Main results

* `Algebra.continuous_leftMulMatrix`: the left multiplication embedding is continuous.
* `Algebra.isClosedEmbedding_leftMulMatrix`: it is a closed embedding when `R` is Hausdorff.
-/

public section

open Topology

namespace Algebra

variable {R S ι : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R] [Ring S] [Algebra R S] [TopologicalSpace S] [IsModuleTopology R S]

/-- The matrix of left multiplication by `x` depends continuously on `x`. -/
@[fun_prop]
theorem continuous_leftMulMatrix (b : Module.Basis ι R S) : Continuous (leftMulMatrix b) :=
  IsModuleTopology.continuous_of_linearMap (leftMulMatrix b).toLinearMap

/-- Over a Hausdorff ring, an algebra with a finite basis and the module topology is a closed
subspace of the matrices, through left multiplication. -/
theorem isClosedEmbedding_leftMulMatrix [T2Space R] (b : Module.Basis ι R S) :
    IsClosedEmbedding (leftMulMatrix b) := by
  have := IsModuleTopology.toContinuousAdd R S
  exact Function.LeftInverse.isClosedEmbedding
    (f := (LinearMap.applyₗ (1 : S)).comp (Matrix.toLin b b).toLinearMap)
    (fun x ↦ by simp [← toMatrix_lmul_eq])
    (IsModuleTopology.continuous_of_linearMap _) (continuous_leftMulMatrix b)

end Algebra
