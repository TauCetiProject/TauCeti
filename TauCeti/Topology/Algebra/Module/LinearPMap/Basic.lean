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
* `LinearPMap.mem_domain_of_isClosed_graph_of_tendsto`: a closed graph contains limits of
  domain-valued nets whose images converge.

## Provenance

The closed-graph net-limit argument is adapted from the Apache-2.0 DKPS formalization
(`DavisKahan/Sources/DavisKahan1970/SineTheta/CommonCore.lean`, Kitware, Inc., Jon Crall),
previously recorded in `TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore`.
-/

public section

namespace LinearPMap

open Filter Topology

section ClosedGraphLimits

variable {R E F : Type*} [Ring R]
  [AddCommGroup E] [AddCommGroup F] [Module R E] [Module R F]
  [TopologicalSpace E] [TopologicalSpace F]

/-- A closed graph contains the limit of a domain-valued net whose images converge;
the map's value at the limit is the limit of the images. -/
theorem mem_domain_of_isClosed_graph_of_tendsto
    (A : E →ₗ.[R] F) (hA : _root_.IsClosed (A.graph : Set (E × F)))
    {ι : Type*} {l : Filter ι} [NeBot l] {u : ι → E} {x : E} {y : F}
    (hu : ∀ i, u i ∈ A.domain)
    (hlim : Tendsto u l (𝓝 x))
    (hAlim : Tendsto (fun i ↦ A ⟨u i, hu i⟩) l (𝓝 y)) :
    ∃ h : x ∈ A.domain, A ⟨x, h⟩ = y := by
  have h := hA.mem_of_tendsto (hlim.prodMk_nhds hAlim)
    (.of_forall fun i ↦ A.mem_graph ⟨u i, hu i⟩)
  exact ⟨mem_domain_of_mem_graph h, ((image_iff _).2 h).symm⟩

end ClosedGraphLimits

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

end LinearPMap
