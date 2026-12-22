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

* `LinearPMap.domRestrict_domain_le`: the actual restriction domain lies in the restricting
  submodule, for a partial semilinear map.
* `LinearPMap.IsClosed.isClosed_ker`: a closed partial linear map has a closed kernel, the preimage
  of its graph under `x ↦ (x, 0)`.
* `LinearPMap.IsClosed.isClosed_graph_toFun`: a closed partial linear map has a closed graph as a
  linear map on its domain.
-/

public section

namespace LinearPMap

section DomainRestriction

variable {R S E F : Type*} [Ring R] [Ring S] {σ : R →+* S}
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module S F]

/-- The domain of a domain restriction lies in the restricting submodule. -/
theorem domRestrict_domain_le (f : E →ₛₗ.[σ] F) (D : Submodule R E) :
    (f.domRestrict D).domain ≤ D := by
  rw [domRestrict_domain]
  exact inf_le_left

end DomainRestriction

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

end LinearPMap
