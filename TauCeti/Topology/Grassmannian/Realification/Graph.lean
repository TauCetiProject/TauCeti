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

/-!
# Coordinate graph charts under Grassmannian realification

The realification of a coordinate graph is the graph obtained by replacing each complex
matrix entry by its real two-by-two block in the interleaved coordinates.
-/

public section

namespace TauCeti
namespace finiteGrassmannian

/-- After reindexing the ambient coordinates by distributivity, scalar forgetting sends the
graph of `A` to the graph of its matrix realification in interleaved coordinates. The transpose
accounts for the row-vector convention of the Grassmannian chart. -/
@[simp] theorem map_realify_graph {r q : ℕ} (A : Matrix (Fin r) (Fin q) ℂ) :
    let e := LinearEquiv.funCongrLeft ℝ ℝ
      (finCongr (Nat.mul_add 2 r q).symm)
    let B := Matrix.reindex (complexRealSumIndexEquiv r) (complexRealSumIndexEquiv q)
      (A.transpose.realify).transpose
    map e.toLinearMap e.injective (graph A).realify = graph B := by
  intro e B
  let s := LinearEquiv.piFinAppend ℂ ℂ r q
  let t := LinearEquiv.piFinAppend ℝ ℝ (2 * r) (2 * q)
  let c := (complexPiEquivRealPi r).toLinearEquiv
  let d := (complexPiEquivRealPi q).toLinearEquiv
  apply Subtype.ext
  simp only [coe_map, coe_realify]
  apply Submodule.map_injective_of_injective t.injective
  have hs : t.toLinearMap.comp
        (e.toLinearMap.comp (complexPiEquivRealPi (r + q)).toLinearEquiv.toLinearMap) =
      (c.prodCongr d).toLinearMap.comp (s.toLinearMap.restrictScalars ℝ) := by
    apply LinearMap.ext
    intro z
    simpa only [t, e, c, d, s, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.prodCongr_apply, LinearEquiv.piFinAppend_apply, splitCoords_apply,
      LinearMap.restrictScalars_apply, ContinuousLinearEquiv.coe_toLinearEquiv] using
      splitCoords_complexPiEquivRealPi (m := r) (n := q) z
  simp only [← Submodule.map_comp, hs]
  rw [Submodule.map_comp, ← Submodule.restrictScalars_map]
  rw [map_piFinAppend_graph, map_piFinAppend_graph, LinearMap.map_graph_restrictScalars]
  congr 1
  apply LinearMap.ext
  intro w
  obtain ⟨z, rfl⟩ := c.surjective w
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.restrictScalars_apply, Matrix.toLin'_apply]
  simpa only [B, c, d, ContinuousLinearEquiv.coe_toLinearEquiv, Matrix.transpose_reindex,
    Matrix.transpose_transpose] using
    complexPiEquivRealPi_mulVec A.transpose z

end finiteGrassmannian

end TauCeti
