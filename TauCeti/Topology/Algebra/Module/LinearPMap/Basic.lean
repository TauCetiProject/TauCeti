/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Basic topological lemmas on partial linear maps

General topological lemmas on `LinearPMap` that Mathlib does not provide.

## Main results

* `LinearPMap.IsClosed.isClosed_ker`: a closed partial linear map has a closed kernel, the preimage
  of its graph under `x ↦ (x, 0)`.
* `LinearPMap.IsClosed.isClosed_graph_toFun`: a closed partial linear map has a closed graph as a
  linear map on its domain.
* `LinearPMap.IsClosed.vadd`: the sum `f + A` of a closed partial linear map `A` and a continuous
  linear map `f` is closed. `LinearPMap.IsClosed.of_vadd` is the converse, which does not need
  negation to be continuous.
-/

public section

namespace LinearPMap

variable {R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F]

/-- The kernel of a closed partial linear map is closed: it is the preimage of the graph under the
continuous map `x ↦ (x, 0)` (`LinearPMap.mem_ker_iff_mem_graph`). -/
theorem IsClosed.isClosed_ker {f : E →ₗ.[R] F} (hf : f.IsClosed) :
    _root_.IsClosed (f.ker : Set E) := by
  have h : (f.ker : Set E) = (fun x : E ↦ (x, (0 : F))) ⁻¹' f.graph := by
    ext x
    exact mem_ker_iff_mem_graph f
  rw [h]
  exact hf.preimage (continuous_id.prodMk continuous_const)

/-- The graph of a closed partial linear map, viewed as a linear map on its domain, is closed: it
is the preimage of the graph of `f` under the continuous map `(x, y) ↦ (↑x, y)`. -/
theorem IsClosed.isClosed_graph_toFun {f : E →ₗ.[R] F} (hf : f.IsClosed) :
    _root_.IsClosed (f.toFun.graph : Set (f.domain × F)) := by
  have h : (f.toFun.graph : Set (f.domain × F)) =
      Prod.map Subtype.val id ⁻¹' (f.graph : Set (E × F)) := by
    ext ⟨x, y⟩
    exact (f.toFun.mem_graph_iff _).trans (image_iff x.property)
  rw [h]
  exact hf.preimage (continuous_subtypeVal.prodMap continuous_id)

/-- If the sum `f + A` of a partial linear map `A` and a continuous linear map `f` is closed, then
`A` is closed: its graph is the preimage of the graph of `f + A` under the continuous map
`(x, y) ↦ (x, f x + y)`. -/
theorem IsClosed.of_vadd [ContinuousAdd F] {A : E →ₗ.[R] F} (f : E →L[R] F)
    (h : ((f : E →ₗ[R] F) +ᵥ A).IsClosed) : A.IsClosed := by
  have hgraph : (A.graph : Set (E × F)) =
      (fun p : E × F ↦ (p.1, f p.1 + p.2)) ⁻¹' ((f : E →ₗ[R] F) +ᵥ A).graph := by
    ext ⟨x, y⟩
    simp [mem_graph_iff, vadd_apply]
  rw [LinearPMap.IsClosed, hgraph]
  exact h.preimage (by fun_prop)

/-- **Closedness is stable under continuous perturbations.** The sum `f + A` of a closed partial
linear map `A` and a continuous linear map `f` is closed. -/
theorem IsClosed.vadd [IsTopologicalAddGroup F] {A : E →ₗ.[R] F} (hA : A.IsClosed)
    (f : E →L[R] F) : ((f : E →ₗ[R] F) +ᵥ A).IsClosed :=
  .of_vadd (-f) (by simpa using hA)

end LinearPMap
