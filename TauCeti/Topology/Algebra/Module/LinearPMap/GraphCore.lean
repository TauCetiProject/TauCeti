/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall
-/
module

public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Topology.UniformSpace.Cauchy
public import TauCeti.LinearAlgebra.LinearPMap.Basic
import Mathlib.Topology.Sequences

/-!
# Closed-graph limits for partial linear maps

Mathlib's `LinearPMap.HasCore` is the canonical abstraction for graph cores:
`A.HasCore S` means that restricting `A` to `S` and taking its closure
recovers `A`. For `A ≤ B`, the domain of `A` is a core of `B` exactly when
`A.closure = B` (`LinearPMap.hasCore_domain_iff_closure_eq`).

A closed graph contains the limit of a domain-valued net whenever the vectors
and their images both converge along a nontrivial filter. On first-countable spaces
sequences suffice, and this sequential condition characterises closed partial maps,
`LinearPMap.isClosed_iff_forall_tendsto`. Dually, a closed set
containing the graph of a partial map contains the graph of its closure,
`LinearPMap.closure_graph_subset_of_isClosed` (pointwise,
`LinearPMap.closure_apply_mem_of_isClosed`), so a closed set containing the graph of the
restriction of a partial map to a core contains its whole graph,
`LinearPMap.HasCore.graph_subset_of_isClosed`. In particular a closed submodule of
the graph that has a pair over every vector of a core is the whole graph,
`LinearPMap.HasCore.graph_eq_of_isClosed`. On first-countable spaces every
vector of the domain is approached from the core together with its image,
`LinearPMap.HasCore.exists_seq_tendsto`. For a closed partial map
this characterises cores: a submodule of its domain is a core exactly when the closure of
the graph of the restriction contains the whole graph,
`LinearPMap.IsClosed.hasCore_iff_graph_subset_closure`. A closed partial map is also
its own closure, `LinearPMap.IsClosed.closure_eq`.

A point `(x, y)` in the closure of the graph of a partial semilinear map `T` is approached along a
nontrivial filter on its domain. Let a second map `B` with closed graph and complete target be
defined on `T.domain`, and suppose its values are Cauchy along every nontrivial filter on
`T.domain` along which the inputs converge to `x` and the values of `T` converge to `y`. Then `x`
lies in the domain of `B` and the values of `B` converge to `B x` along such a filter,
`LinearPMap.exists_tendsto_apply_of_mem_closure_graph`.
The input-output pairs of a partial map lie in the closure of those of its restriction to a core,
`LinearPMap.HasCore.range_subset_closure_range_domRestrict`.

For a closed endomorphism `A`, the limit `y` of domain vectors `x i` with `A (x i) - z • x i → 0`
lies in the domain and satisfies `A y = z • y`, `LinearPMap.IsClosed.apply_eq_smul_of_tendsto`.

A core of a densely defined partial map is dense, `LinearPMap.HasCore.dense`, and a submodule of
the domain of a closed partial map containing a core is a core, `LinearPMap.HasCore.mono`.
Conversely, a dense submodule is a core of an everywhere-defined continuous linear map,
`LinearPMap.hasCore_toPMap_top_of_dense`, in particular of the zero map,
`LinearPMap.hasCore_zero_of_dense`.

## Provenance

Adapted from the graph-limit argument in the Apache-2.0 DKPS formalization
(`DavisKahan/Sources/DavisKahan1970/SineTheta/CommonCore.lean`, Kitware, Inc.),
formerly phrased for the project's bundled closed-operator representation.
-/

public section

namespace LinearPMap

open Filter Topology

section GraphLimit

variable {R S U E F G : Type*} [Ring R] [Ring S] [Ring U]
  {σ : R →+* S} {τ : R →+* U}
  [AddCommGroup E] [TopologicalSpace E] [Module R E]
  [AddCommGroup F] [TopologicalSpace F] [Module U F]
  [AddCommGroup G] [UniformSpace G] [Module S G] [CompleteSpace G]

/-- A point `(x, y)` in the closure of a partial map's graph is approached along a nontrivial
filter on its domain. Suppose the comparison values are Cauchy along every nontrivial domain filter
along which the inputs converge to `x` and the images under `T` converge to `y`. Then such a filter
exists, the closed comparison graph contains `x`, and the comparison values converge to its value
there. -/
theorem exists_tendsto_apply_of_mem_closure_graph {B : E →ₛₗ.[σ] G} {T : E →ₛₗ.[τ] F}
    (hBT : T.domain ≤ B.domain) (hB : _root_.IsClosed (Set.range fun s : B.domain ↦ ((s : E), B s)))
    {x : E} {y : F} (hxy : (x, y) ∈ _root_.closure (Set.range fun s : T.domain ↦ ((s : E), T s)))
    (hC : ∀ l : Filter T.domain, l.NeBot →
      Tendsto (fun s : T.domain ↦ (s : E)) l (𝓝 x) →
      Tendsto T l (𝓝 y) → Cauchy (l.map fun s : T.domain ↦ B ⟨s, hBT s.property⟩)) :
    ∃ l : Filter T.domain, l.NeBot ∧ Tendsto (fun s : T.domain ↦ (s : E)) l (𝓝 x) ∧
      Tendsto T l (𝓝 y) ∧ ∃ hx : x ∈ B.domain,
        Tendsto (fun s : T.domain ↦ B ⟨s, hBT s.property⟩) l (𝓝 (B ⟨x, hx⟩)) := by
  let l := comap (fun s : T.domain ↦ ((s : E), T s)) (𝓝 (x, y))
  have hl : l.NeBot := comap_neBot_iff_frequently.2 (mem_closure_iff_frequently.1 hxy)
  have hlim : Tendsto (fun s : T.domain ↦ ((s : E), T s)) l (𝓝 (x, y)) := tendsto_comap
  obtain ⟨v, hv⟩ := cauchy_map_iff_exists_tendsto.mp (hC l hl hlim.fst_nhds hlim.snd_nhds)
  have hgraph := hB.mem_of_tendsto (hlim.fst_nhds.prodMk_nhds hv)
    (.of_forall fun s : T.domain ↦ ⟨⟨s, hBT s.property⟩, rfl⟩)
  obtain ⟨u, hu⟩ := hgraph
  dsimp only at hu
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
  exact ⟨l, hl, hlim.fst_nhds, hlim.snd_nhds, u.property, hv⟩

end GraphLimit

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

/-- A closed set containing the graph of `A` contains the graph of its closure, since that graph
is the closure of the graph of `A` (or the graph of `A` itself when `A` is not closable). -/
theorem closure_graph_subset_of_isClosed {A : E →ₗ.[R] F} {s : Set (E × F)}
    (hs : _root_.IsClosed s) (h : (A.graph : Set (E × F)) ⊆ s) :
    (A.closure.graph : Set (E × F)) ⊆ s := by
  by_cases hA : A.IsClosable
  · rw [← hA.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe]
    exact closure_minimal h hs
  · rwa [closure_def' hA]

/-- Pointwise form of `LinearPMap.closure_graph_subset_of_isClosed`: if a closed set contains
`(x, A x)` for every `x` in the domain of `A`, then it contains `(x, closure A x)` for every `x` in
the domain of the closure. -/
theorem closure_apply_mem_of_isClosed {A : E →ₗ.[R] F} {s : Set (E × F)}
    (hs : _root_.IsClosed s) (h : ∀ x : A.domain, ((x : E), A x) ∈ s) (x : A.closure.domain) :
    ((x : E), A.closure x) ∈ s := by
  refine closure_graph_subset_of_isClosed hs (fun ⟨_, _⟩ hp ↦ ?_) (A.closure.mem_graph x)
  obtain ⟨x', rfl, rfl⟩ := (mem_graph_iff _).1 hp
  exact h x'

/-- A closed set containing the graph of the restriction of `A` to a core `S` contains the whole
graph of `A`, since that graph is the closure of the graph of the restriction. -/
theorem HasCore.graph_subset_of_isClosed {A : E →ₗ.[R] F} {S : Submodule R E}
    (hS : A.HasCore S) {s : Set (E × F)} (hs : _root_.IsClosed s)
    (h : ((A.domRestrict S).graph : Set (E × F)) ⊆ s) : (A.graph : Set (E × F)) ⊆ s := by
  rw [← hS.closure_eq]
  exact closure_graph_subset_of_isClosed hs h

/-- A closed submodule `G` of the graph of `A` is the whole graph once it contains, over every
vector of a core `S`, some pair: the graph of `A` restricted to `S` then lies in `G`. -/
theorem HasCore.graph_eq_of_isClosed {A : E →ₗ.[R] F} {S : Submodule R E} (hS : A.HasCore S)
    {G : Submodule R (E × F)} (hG : _root_.IsClosed (G : Set (E × F))) (hGA : G ≤ A.graph)
    (hSG : S ≤ G.map (LinearMap.fst R E F)) : A.graph = G := by
  refine le_antisymm (fun p hp ↦ hS.graph_subset_of_isClosed hG (fun p hp ↦ ?_) hp) hGA
  obtain ⟨q, hq, hqp⟩ := hSG (mem_domain_of_mem_graph hp).1
  convert hq
  exact Prod.ext hqp.symm
    (A.mem_graph_snd_inj' (le_graph_of_le domRestrict_le hp) (hGA hq) hqp.symm)

/-- The input-output pairs of a partial map lie in the closure of those of its restriction
to a core. -/
theorem HasCore.range_subset_closure_range_domRestrict
    {T : E →ₗ.[R] F} {S : Submodule R E} (hT : T.HasCore S) :
    Set.range (fun x : T.domain ↦ ((x : E), T x)) ⊆
      _root_.closure
        (Set.range fun x : (T.domRestrict S).domain ↦ ((x : E), (T.domRestrict S) x)) := by
  simpa only [coe_graph_eq_range] using
    hT.graph_subset_of_isClosed isClosed_closure subset_closure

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

/-- A core of a densely defined partial map is dense: its closure contains the domain, since the
graph of the restriction to the core is dense in the graph. -/
theorem HasCore.dense {A : E →ₗ.[R] F} {S : Submodule R E} (hS : A.HasCore S)
    (hA : Dense (A.domain : Set E)) : Dense (S : Set E) := by
  refine dense_closure.1 (hA.mono fun x hx ↦ hS.graph_subset_of_isClosed
    (isClosed_closure.preimage continuous_fst) ?_ (A.mem_graph ⟨x, hx⟩))
  intro p hp
  obtain ⟨y, rfl⟩ := (mem_graph_iff' _).1 hp
  exact subset_closure (Submodule.mem_inf.1 y.property).1

/-- A submodule of the domain of a closed partial map that contains a core is a core. -/
theorem HasCore.mono {A : E →ₗ.[R] F} {S T : Submodule R E} (hS : A.HasCore S)
    (hA : A.IsClosed) (hST : S ≤ T) (hT : T ≤ A.domain) : A.HasCore T :=
  (hA.hasCore_iff_graph_subset_closure hT).2 <| hS.graph_subset_of_isClosed isClosed_closure <|
    subset_closure.trans' <| le_graph_of_le ⟨inf_le_inf_right _ hST, fun x y h ↦
      (domRestrict_apply (y := ⟨(x : E), (Submodule.mem_inf.1 x.property).2⟩) rfl).trans
        (domRestrict_apply (x := y) (y := ⟨(x : E), (Submodule.mem_inf.1 x.property).2⟩)
          h.symm).symm⟩

/-- A dense submodule is a core of an everywhere-defined continuous linear map. -/
theorem hasCore_toPMap_top_of_dense [T2Space F] (f : E →L[R] F) {S : Submodule R E}
    (hS : Dense (S : Set E)) : ((f : E →ₗ[R] F).toPMap ⊤).HasCore S := by
  have hcl : ((f : E →ₗ[R] F).toPMap ⊤).IsClosed := by
    have h : (((f : E →ₗ[R] F).toPMap ⊤).graph : Set (E × F)) = {p | f p.1 = p.2} := by
      ext p
      simp [mem_graph_iff, LinearMap.toPMap_apply]
    rw [LinearPMap.IsClosed, h]
    exact isClosed_eq (f.continuous.comp continuous_fst) continuous_snd
  refine (hcl.hasCore_iff_graph_subset_closure le_top).2 fun q hq ↦ ?_
  obtain ⟨x, rfl⟩ := (mem_graph_iff' _).1 hq
  refine map_mem_closure (f := fun s : E ↦ (s, f s)) (continuous_id.prodMk f.continuous)
    (hS (x : E)) fun s hs ↦ (mem_graph_iff _).2
      ⟨⟨s, Submodule.mem_inf.2 ⟨hs, Submodule.mem_top⟩⟩, rfl, ?_⟩
  exact (domRestrict_apply (y := ⟨s, Submodule.mem_top⟩) rfl).trans (LinearMap.toPMap_apply _ _ _)

/-- A dense submodule is a core of the everywhere-defined zero map. -/
theorem hasCore_zero_of_dense [T2Space F] {S : Submodule R E} (hS : Dense (S : Set E)) :
    (0 : E →ₗ.[R] F).HasCore S := by
  convert hasCore_toPMap_top_of_dense (0 : E →L[R] F) hS
  exact ext rfl fun x _ _ ↦ by simp [LinearMap.toPMap_apply]

/-- The domain of a restriction is a core exactly when its closure recovers the extension. -/
theorem hasCore_domain_iff_closure_eq {A B : E →ₗ.[R] F} (hAB : A ≤ B) :
    B.HasCore A.domain ↔ A.closure = B := by
  constructor
  · intro h
    have hr : A = B.domRestrict A.domain := by
      refine dExt (by rw [domRestrict_domain, inf_eq_left.mpr hAB.1]) ?_
      intro x y hxy
      exact (hAB.2 (y := ⟨x, hAB.1 x.property⟩) rfl).trans (domRestrict_apply hxy.symm).symm
    exact (congrArg LinearPMap.closure hr).trans h.closure_eq
  · intro h
    exact h ▸ A.closureHasCore

end LinearPMap
