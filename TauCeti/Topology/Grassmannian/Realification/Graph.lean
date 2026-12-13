/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Grassmannian.Graph
public import TauCeti.Topology.Grassmannian.Realification.Basic
public import TauCeti.Topology.Grassmannian.Map
import TauCeti.LinearAlgebra.LinearMap.RestrictScalars
import TauCeti.LinearAlgebra.Prod.Graph

/-!
# Coordinate graph charts under Grassmannian realification

Scalar forgetting sends a coordinate graph of right multiplication by a complex matrix
to the graph of the same operation in interleaved real coordinates.
-/

public section

namespace TauCeti
namespace finiteGrassmannian

/-- After reindexing the ambient coordinates by distributivity, scalar forgetting sends the
graph of `A` to the graph of right multiplication by `A` expressed in interleaved real
coordinates. The matrix is obtained by reindexing `(A.transpose.realify).transpose`.
Its block for an entry with real part `a` and imaginary part `b` is `[[a, b], [-b, a]]`.
`Matrix.realify` uses the column-vector block `[[a, -b], [b, a]]`. -/
@[simp] theorem map_realify_graph {r q : ℕ} (A : Matrix (Fin r) (Fin q) ℂ) :
    map (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (Nat.mul_add 2 r q).symm)).toLinearMap
      (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (Nat.mul_add 2 r q).symm)).injective
      (graph A).realify =
      graph (Matrix.reindex (complexRealSumIndexEquiv r) (complexRealSumIndexEquiv q)
        (A.transpose.realify).transpose) := by
  let t := LinearEquiv.piFinAppend ℝ ℝ (2 * r) (2 * q)
  apply Subtype.ext
  simp only [coe_map, coe_realify]
  apply Submodule.map_injective_of_injective t.injective
  simp only [t, ← Submodule.map_comp, piFinAppend_comp_complexPiEquivRealPi]
  rw [Submodule.map_comp, ← Submodule.restrictScalars_map]
  rw [map_piFinAppend_graph, map_piFinAppend_graph, ← LinearMap.graph_restrictScalars,
    LinearEquiv.coe_prodCongr]
  apply LinearMap.map_prodMap_graph (complexPiEquivRealPi r).surjective
  apply LinearMap.ext
  intro z
  simpa [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_transpose] using
    complexPiEquivRealPi_mulVec A.transpose z

end finiteGrassmannian

end TauCeti
