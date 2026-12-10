/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.LinearAlgebra.LinearPMap.ArrowCongr

/-!
# Transporting a partial linear map along continuous linear equivalences

For a partial linear map `T : E →ₗ.[R] F` and continuous linear equivalences `a : E ≃L[R] E'` and
`c : F ≃L[R] F'`, the graph of the transport `c T a⁻¹` (`LinearPMap.arrowCongr`) is the preimage
of the graph of `T` under the homeomorphism `a⁻¹ × c⁻¹`. Every notion defined through the closure
of the graph therefore passes through transport: closedness, closability, the closure and graph
cores. The domain of the transport is the image of the domain of `T` under the homeomorphism `a`,
so it is dense exactly when the domain of `T` is; for this `c` may be any linear equivalence.
Conjugation is the case `a = c` (`TauCeti.Topology.Algebra.Module.LinearPMap.Conj`).

## Main results

* `LinearPMap.dense_arrowCongr_domain_iff`: the transport is densely defined exactly when `T` is.
* `LinearPMap.isClosed_arrowCongr_iff`, `LinearPMap.isClosable_arrowCongr_iff` and
  `LinearPMap.closure_arrowCongr`: closedness, closability and closures.
* `LinearPMap.HasCore.arrowCongr`: transport carries cores to cores.
-/

public section

namespace LinearPMap

section Ring

variable {R E F E' F' : Type*} [Ring R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [AddCommGroup F] [Module R F] [AddCommGroup E'] [Module R E'] [TopologicalSpace E']
  [AddCommGroup F'] [Module R F']

/-- The domain of the transport of `T` along a continuous linear equivalence `a` is dense exactly
when the domain of `T` is. -/
@[simp]
theorem dense_arrowCongr_domain_iff {T : E →ₗ.[R] F} (a : E ≃L[R] E') (c : F ≃ₗ[R] F') :
    Dense ((T.arrowCongr (a : E ≃ₗ[R] E') c).domain : Set E') ↔ Dense (T.domain : Set E) := by
  rw [arrowCongr_domain, Submodule.map_coe, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv, ← ContinuousLinearEquiv.coe_toHomeomorph]
  exact a.toHomeomorph.isDenseEmbedding.dense_image

variable [TopologicalSpace F] [TopologicalSpace F']

/-- The graph of `c T a⁻¹` is, as a set, the preimage of the graph of `T` under `a⁻¹ × c⁻¹`. -/
theorem coe_graph_arrowCongr (T : E →ₗ.[R] F) (a : E ≃L[R] E') (c : F ≃L[R] F') :
    ((T.arrowCongr (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F')).graph : Set (E' × F')) =
      Prod.map a.symm c.symm ⁻¹' T.graph := by
  ext p
  exact mem_graph_arrowCongr_iff

end Ring

/-! ### Closedness, closures and cores -/

section CommRing

variable {R E F E' F' : Type*} [CommRing R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F] [AddCommGroup E'] [Module R E']
  [TopologicalSpace E'] [AddCommGroup F'] [Module R F'] [TopologicalSpace F']

variable {T : E →ₗ.[R] F} (a : E ≃L[R] E') (c : F ≃L[R] F')

/-- The transport of a closed partial map along continuous linear equivalences is closed. -/
theorem IsClosed.arrowCongr (hT : T.IsClosed) :
    (T.arrowCongr (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F')).IsClosed := by
  rw [LinearPMap.IsClosed, coe_graph_arrowCongr]
  exact hT.preimage (a.symm.continuous.prodMap c.symm.continuous)

/-- A transport along continuous linear equivalences is closed exactly when the original partial
map is. -/
@[simp]
theorem isClosed_arrowCongr_iff :
    (T.arrowCongr (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F')).IsClosed ↔ T.IsClosed :=
  ⟨fun h ↦ by simpa using h.arrowCongr a.symm c.symm, (·.arrowCongr a c)⟩

variable [ContinuousAdd E] [ContinuousAdd F] [ContinuousAdd E'] [ContinuousAdd F']
  [TopologicalSpace R] [ContinuousSMul R E] [ContinuousSMul R F] [ContinuousSMul R E']
  [ContinuousSMul R F']

/-- The closure of the graph of `c T a⁻¹` is the preimage of the closure of the graph of `T`. -/
private theorem coe_topologicalClosure_graph_arrowCongr (T : E →ₗ.[R] F) :
    ((T.arrowCongr (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F')).graph.topologicalClosure :
        Set (E' × F')) =
      Prod.map a.symm c.symm ⁻¹' T.graph.topologicalClosure := by
  rw [Submodule.topologicalClosure_coe, Submodule.topologicalClosure_coe, coe_graph_arrowCongr]
  exact ((a.symm.toHomeomorph.prodCongr c.symm.toHomeomorph).preimage_closure _).symm

/-- The transport of a closable partial map along continuous linear equivalences is closable. -/
theorem IsClosable.arrowCongr (hT : T.IsClosable) :
    (T.arrowCongr (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F')).IsClosable := by
  obtain ⟨B, hB⟩ := hT
  exact ⟨B.arrowCongr a c, SetLike.coe_injective <| by
    rw [coe_topologicalClosure_graph_arrowCongr, hB, coe_graph_arrowCongr]⟩

/-- A transport along continuous linear equivalences is closable exactly when the original partial
map is. -/
@[simp]
theorem isClosable_arrowCongr_iff :
    (T.arrowCongr (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F')).IsClosable ↔ T.IsClosable :=
  ⟨fun h ↦ by simpa using h.arrowCongr a.symm c.symm, (·.arrowCongr a c)⟩

/-- The closure of `c T a⁻¹` is the transport of the closure of `T`. -/
@[simp]
theorem closure_arrowCongr (T : E →ₗ.[R] F) :
    (T.arrowCongr (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F')).closure = T.closure.arrowCongr a c := by
  by_cases hT : T.IsClosable
  · refine eq_of_eq_graph (SetLike.coe_injective ?_)
    rw [← (hT.arrowCongr a c).graph_closure_eq_closure_graph,
      coe_topologicalClosure_graph_arrowCongr, hT.graph_closure_eq_closure_graph,
      coe_graph_arrowCongr]
  · rw [closure_def' hT, closure_def' (mt (isClosable_arrowCongr_iff a c).1 hT)]

/-- Transport along continuous linear equivalences carries a core of `T` to a core of
`c T a⁻¹`. -/
theorem HasCore.arrowCongr {S : Submodule R E} (hS : T.HasCore S) :
    (T.arrowCongr (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F')).HasCore
      (S.map ((a : E ≃ₗ[R] E') : E →ₗ[R] E')) where
  le_domain := by
    rw [arrowCongr_domain]
    exact Submodule.map_mono hS.le_domain
  closure_eq := by rw [domRestrict_arrowCongr, closure_arrowCongr, hS.closure_eq]

end CommRing

end LinearPMap
