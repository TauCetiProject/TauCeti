/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall
-/
module

public import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Topology.Sequences

/-!
# Closed-graph limits for partial linear maps

Mathlib's `LinearPMap.HasCore` is the canonical abstraction for graph cores:
`A.HasCore S` means that restricting `A` to `S` and taking its closure
recovers `A`. No second graph-core predicate is needed.

A closed graph contains the limit of a domain-valued net whenever the vectors
and their images both converge along a nontrivial filter. On first-countable spaces
sequences suffice, and this sequential condition characterises closed partial maps,
`LinearPMap.isClosed_iff_forall_tendsto`. Dually, a closed set
containing the graph of the restriction of a partial map to a core contains its
whole graph, `LinearPMap.HasCore.graph_subset_of_isClosed`, so on first-countable spaces every
vector of the domain is approached from the core together with its image,
`LinearPMap.HasCore.exists_seq_tendsto`. For a closed partial map
this characterises cores: a submodule of its domain is a core exactly when the closure of
the graph of the restriction contains the whole graph,
`LinearPMap.IsClosed.hasCore_iff_graph_subset_closure`. A closed partial map is also
its own closure, `LinearPMap.IsClosed.closure_eq`.

The theorem `LinearPMap.HasCore.mono` states that enlarging a core inside the original domain
keeps it a core.

For a closed endomorphism `A`, the limit `y` of domain vectors `x i` with `A (x i) - z • x i → 0`
lies in the domain and satisfies `A y = z • y`, `LinearPMap.IsClosed.apply_eq_smul_of_tendsto`.

## Provenance

Adapted from the graph-limit argument in the Apache-2.0 DKPS formalization
(`DavisKahan/Sources/DavisKahan1970/SineTheta/CommonCore.lean`, Kitware, Inc.),
formerly phrased for the project's bundled closed-operator representation.
-/

public section

namespace LinearPMap

open Filter Topology

variable {R E F : Type*} [CommRing R]
variable [AddCommGroup E] [AddCommGroup F] [Module R E] [Module R F]
variable [TopologicalSpace E] [TopologicalSpace F]

/-- A closed partial map contains the limit of a domain-valued net whose images
converge; its value at the limit is the limit of the images. -/
theorem IsClosed.mem_domain_of_tendsto
    {A : E →ₗ.[R] F} (hA : A.IsClosed)
    {ι : Type*} {l : Filter ι} [NeBot l] {u : ι → E} {x : E} {y : F}
    (hu : ∀ i, u i ∈ A.domain)
    (hlim : Tendsto u l (𝓝 x))
    (hAlim : Tendsto (fun i => A ⟨u i, hu i⟩) l (𝓝 y)) :
    ∃ h : x ∈ A.domain, A ⟨x, h⟩ = y := by
  have h := hA.mem_of_tendsto (hlim.prodMk_nhds hAlim)
    (.of_forall fun i => A.mem_graph ⟨u i, hu i⟩)
  exact ⟨mem_domain_of_mem_graph h, ((image_iff _).2 h).symm⟩

/-- **The sequential closed-graph criterion.** On first-countable spaces, a partial map `A` is
closed if and only if, whenever domain vectors `u n` converge to `x` and their images `A (u n)`
converge to `y`, the limit `x` lies in the domain of `A` and `A x = y`. -/
theorem isClosed_iff_forall_tendsto [FirstCountableTopology E] [FirstCountableTopology F]
    {A : E →ₗ.[R] F} :
    A.IsClosed ↔ ∀ (u : ℕ → A.domain) (x : E) (y : F),
      Tendsto (fun n => (u n : E)) atTop (𝓝 x) → Tendsto (fun n => A (u n)) atTop (𝓝 y) →
        ∃ h : x ∈ A.domain, A ⟨x, h⟩ = y := by
  refine ⟨fun hA u x y hx hy => hA.mem_domain_of_tendsto (fun n => (u n).property) hx hy,
    fun h => ?_⟩
  refine IsSeqClosed.isClosed fun z p hz hp => ?_
  choose u hu₁ hu₂ using fun n => A.mem_graph_iff.mp (hz n)
  obtain ⟨hp₁, hp₂⟩ := h u p.1 p.2 (by simpa only [hu₁] using hp.fst_nhds)
    (by simpa only [hu₂] using hp.snd_nhds)
  exact A.mem_graph_iff.mpr ⟨⟨p.1, hp₁⟩, rfl, hp₂⟩

/-- **Convergent approximate eigenvectors.** If `A` is closed and vectors `x i` of its domain
converge to `y` with `A (x i) - z • x i → 0`, then `y` lies in the domain and `A y = z • y`. -/
theorem IsClosed.apply_eq_smul_of_tendsto [ContinuousAdd E] [ContinuousConstSMul R E]
    {A : E →ₗ.[R] E} (hA : A.IsClosed) {z : R} {ι : Type*} {l : Filter ι} [NeBot l]
    {x : ι → A.domain} {y : E} (hx : Tendsto (fun i ↦ (x i : E)) l (𝓝 y))
    (hlim : Tendsto (fun i ↦ A (x i) - z • (x i : E)) l (𝓝 0)) :
    ∃ hy : y ∈ A.domain, A ⟨y, hy⟩ = z • y := by
  have hAx : Tendsto (fun i ↦ A (x i)) l (𝓝 (z • y)) := by
    simpa using hlim.add (hx.const_smul z)
  exact hA.mem_domain_of_tendsto (fun i ↦ (x i).property) hx hAx

variable [ContinuousAdd E] [ContinuousAdd F]
variable [TopologicalSpace R] [ContinuousSMul R E] [ContinuousSMul R F]

/-- A closed partial linear map is its own closure: its graph is already topologically closed. -/
theorem IsClosed.closure_eq {A : E →ₗ.[R] F} (hA : A.IsClosed) : A.closure = A := by
  refine eq_of_eq_graph ?_
  rw [← hA.isClosable.graph_closure_eq_closure_graph]
  rw [IsClosed] at hA
  exact hA.submodule_topologicalClosure_eq

/-- The domain of a closed partial linear map is a core for it. -/
theorem IsClosed.hasCore_domain {A : E →ₗ.[R] F} (hA : A.IsClosed) : A.HasCore A.domain :=
  by simpa only [hA.closure_eq] using A.closureHasCore

/-- A closed set containing the graph of the restriction of `A` to a core `S` contains the whole
graph of `A`, since that graph is the closure of the graph of the restriction. -/
theorem HasCore.graph_subset_of_isClosed {A : E →ₗ.[R] F} {S : Submodule R E}
    (hS : A.HasCore S) {s : Set (E × F)} (hs : _root_.IsClosed s)
    (h : ((A.domRestrict S).graph : Set (E × F)) ⊆ s) : (A.graph : Set (E × F)) ⊆ s := by
  rw [← hS.closure_eq]
  by_cases hT : (A.domRestrict S).IsClosable
  · rw [← hT.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe]
    exact closure_minimal h hs
  · rwa [closure_def' hT]

/-- **Approximation from a core.** On first-countable spaces, every vector `x` of the domain of
`A` is the limit of vectors `z n` of a core `S` with `A (z n) → A x`. -/
theorem HasCore.exists_seq_tendsto [FirstCountableTopology E] [FirstCountableTopology F]
    {A : E →ₗ.[R] F} {S : Submodule R E} (hS : A.HasCore S) (x : A.domain) :
    ∃ z : ℕ → A.domain, (∀ n, (z n : E) ∈ S) ∧ Tendsto (fun n ↦ (z n : E)) atTop (𝓝 x) ∧
      Tendsto (fun n ↦ A (z n)) atTop (𝓝 (A x)) := by
  obtain ⟨p, hp, hlim⟩ := mem_closure_iff_seq_limit.1 <|
    hS.graph_subset_of_isClosed isClosed_closure subset_closure (A.mem_graph x)
  choose z hz₁ hz₂ using fun n ↦ (A.domRestrict S).mem_graph_iff.1 (hp n)
  refine ⟨fun n ↦ ⟨z n, (z n).property.2⟩, fun n ↦ (z n).property.1, ?_, ?_⟩
  · simpa only [hz₁] using hlim.fst_nhds
  · exact hlim.snd_nhds.congr fun n ↦ (hz₂ n).symm.trans (domRestrict_apply rfl)

/-- A submodule `S` of the domain of a closed partial map `A` is a core for `A` if and only if the
graph of `A` lies in the closure of the graph of the restriction of `A` to `S`. -/
theorem IsClosed.hasCore_iff_graph_subset_closure {A : E →ₗ.[R] F} (hA : A.IsClosed)
    {S : Submodule R E} (hS : S ≤ A.domain) :
    A.HasCore S ↔
      (A.graph : Set (E × F)) ⊆ _root_.closure ((A.domRestrict S).graph : Set (E × F)) := by
  refine ⟨fun hS' => hS'.graph_subset_of_isClosed isClosed_closure subset_closure, fun h => ?_⟩
  have hT : (A.domRestrict S).IsClosable := hA.isClosable.leIsClosable domRestrict_le
  refine ⟨hS, eq_of_eq_graph ?_⟩
  rw [← hT.graph_closure_eq_closure_graph]
  refine le_antisymm (Submodule.topologicalClosure_minimal _ (le_graph_of_le domRestrict_le) hA) ?_
  rwa [← SetLike.coe_subset_coe, Submodule.topologicalClosure_coe]

/-- Any intermediate submodule between a core and the original domain is a core.
This also respects Mathlib's fallback closure for nonclosable partial maps. -/
theorem HasCore.mono {A : E →ₗ.[R] F} {S₀ S : Submodule R E}
    (h₀ : A.HasCore S₀) (h₀S : S₀ ≤ S) (hS : S ≤ A.domain) : A.HasCore S := by
  have hrest : A.domRestrict S₀ ≤ A.domRestrict S := by
    refine ⟨inf_le_inf h₀S le_rfl, fun x y hxy => ?_⟩
    have hx : A.domRestrict S₀ x = A ⟨x, x.property.2⟩ := domRestrict_apply rfl
    have hy : A.domRestrict S y = A ⟨x, x.property.2⟩ := domRestrict_apply hxy.symm
    exact hx.trans hy.symm
  refine ⟨hS, ?_⟩
  by_cases hA : A.IsClosable
  · have hA₀ : (A.domRestrict S₀).IsClosable := hA.leIsClosable domRestrict_le
    have hA₁ : (A.domRestrict S).IsClosable := hA.leIsClosable domRestrict_le
    have hclosed : A.IsClosed := h₀.closure_eq ▸ hA₀.closure_isClosed
    refine le_antisymm ?_ ?_
    · calc
        (A.domRestrict S).closure ≤ A.closure := hA.closure_mono domRestrict_le
        _ = A := hclosed.closure_eq
    · calc
        A = (A.domRestrict S₀).closure := h₀.closure_eq.symm
        _ ≤ (A.domRestrict S).closure := hA₁.closure_mono hrest
  · have h₀not : ¬ (A.domRestrict S₀).IsClosable := by
      intro h
      have hclosed : A.IsClosed := h₀.closure_eq ▸ h.closure_isClosed
      exact hA hclosed.isClosable
    have h₀eq : A.domRestrict S₀ = A := (closure_def' h₀not).symm.trans h₀.closure_eq
    have hSeq : A.domRestrict S = A := le_antisymm domRestrict_le (by
      calc
        A = A.domRestrict S₀ := h₀eq.symm
        _ ≤ A.domRestrict S := hrest)
    calc
      (A.domRestrict S).closure = A.closure := congrArg closure hSeq
      _ = A := closure_def' hA

end LinearPMap
