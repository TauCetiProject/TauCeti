/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Banach
public import TauCeti.Topology.Algebra.Module.LinearPMap.Basic

/-!
# Closed partial linear maps with full domain

A closed partial linear map between Banach spaces whose domain is the whole source
is the entire partial map of a continuous linear map. Equality retains both the
original domain and action, so the result applies to spectral integrals and generators.

## References

* The closed graph theorem in `Mathlib.Analysis.Normed.Operator.Banach`.
-/

public noncomputable section

namespace LinearPMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Converting a full-domain partial linear map to a linear map and back retains its domain
and action. -/
@[simp]
theorem toLinearMap_toPMap_top (T : E →ₗ.[𝕜] F) (h : T.domain = ⊤) :
    (T.toLinearMap h).toPMap ⊤ = T := by
  symm
  apply LinearPMap.ext h
  intro x hx hL
  simpa only [LinearMap.toPMap_apply] using
    (T.toLinearMap_apply_eq h (x := x)).symm

/-- A full-domain partial linear map and its associated linear map have the same graph. -/
theorem graph_toLinearMap (T : E →ₗ.[𝕜] F) (h : T.domain = ⊤) :
    (T.toLinearMap h).graph = T.graph := by
  ext z
  rw [LinearMap.mem_graph_iff, LinearPMap.mem_graph_iff]
  constructor
  · intro hz
    refine ⟨⟨z.1, ?_⟩, rfl, ?_⟩
    · rw [h]
      exact Submodule.mem_top
    · exact (T.toLinearMap_apply_eq h (x := z.1)).symm.trans hz.symm
  · rintro ⟨x, hx, hTx⟩
    calc
      z.2 = T x := hTx.symm
      _ = T.toLinearMap h x := (T.toLinearMap_apply_eq h (x := x)).symm
      _ = T.toLinearMap h z.1 := congrArg (T.toLinearMap h) hx

variable [CompleteSpace E] [CompleteSpace F]

/-- A closed full-domain partial linear map between Banach spaces equals the entire partial
map of a continuous linear map, with its original domain and action. -/
theorem IsClosed.exists_continuousLinearMap_eq_toPMap_of_domain_eq_top {T : E →ₗ.[𝕜] F}
    (hT : T.IsClosed) (h : T.domain = ⊤) :
    ∃ C : E →L[𝕜] F, T = (C : E →ₗ[𝕜] F).toPMap ⊤ := by
  let L : E →ₗ[𝕜] F := T.toLinearMap h
  have heq : T = L.toPMap ⊤ := (T.toLinearMap_toPMap_top h).symm
  have hgraph : L.graph = T.graph := T.graph_toLinearMap h
  have hclosed : _root_.IsClosed (L.graph : Set (E × F)) := by
    rw [hgraph]
    exact hT
  refine ⟨ContinuousLinearMap.ofIsClosedGraph hclosed, ?_⟩
  rw [ContinuousLinearMap.coe_ofIsClosedGraph]
  exact heq

end LinearPMap
