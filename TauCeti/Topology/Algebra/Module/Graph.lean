/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Closed graphs of linear maps

A linear map `e : E → F` has closed graph as soon as `g ∘ e` is continuous for one injective
continuous map `g` from `F` to a Hausdorff space
(`LinearMap.isClosed_graph_of_continuous_comp_of_injective`): the graph is the set of pairs `(x, y)`
with `g y = g (e x)`. This is the form in which the closed graph theorems are usually applied.
-/

public section

/-- **A closed graph from an injective continuous map.** Let `e : E → F` be a linear map and `g` an
injective continuous map from `F` to a Hausdorff space. If `g ∘ e` is continuous, then the graph of
`e` is closed. -/
theorem LinearMap.isClosed_graph_of_continuous_comp_of_injective {R E F X : Type*} [Semiring R]
    [AddCommMonoid E] [Module R E] [AddCommMonoid F] [Module R F] [TopologicalSpace E]
    [TopologicalSpace F] [TopologicalSpace X] [T2Space X] (e : E →ₗ[R] F) {g : F → X}
    (hg : Continuous g) (hg_inj : Function.Injective g) (h : Continuous (g ∘ e)) :
    IsClosed (e.graph : Set (E × F)) := by
  have : (e.graph : Set (E × F)) = {q | g q.2 = (g ∘ e) q.1} := by
    ext q
    simp [LinearMap.mem_graph_iff, hg_inj.eq_iff]
  rw [this]
  exact isClosed_eq (hg.comp continuous_snd) (h.comp continuous_fst)
