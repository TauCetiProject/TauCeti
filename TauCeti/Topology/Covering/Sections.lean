/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Compactness.LocallyFinite
public import Mathlib.Topology.Maps.Basic

/-!
# Sections and locally finite lifted families

Sections over a simply connected base form an exhaustive locally finite family.
Distinct lifts of an embedding agree as soon as their images meet.
Closed embeddings preserve local finiteness of families of subsets.
-/

public section

universe u

section

open Set Topology

variable {A E X : Type*} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace X]

/-- Two lifts of the same embedding agree if their images meet. -/
theorem lifts_eq_of_range_inter [PreconnectedSpace A]
    {p : E → X} (hp : IsCoveringMap p) {f : A → X} (hf : Function.Injective f)
    {g h : C(A, E)} (hg : p ∘ g = f) (hh : p ∘ h = f)
    (hi : (range g ∩ range h).Nonempty) : g = h := by
  obtain ⟨z, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hi
  have hab : a = b := hf (by
    rw [← congrFun hg a, ← congrFun hh b]
    exact congrArg p (ha.trans hb.symm))
  subst b
  have hgh : (g : A → E) = h := hp.eq_of_comp_eq g.continuous h.continuous
    (hg.trans hh.symm) a (ha.trans hb.symm)
  exact DFunLike.coe_injective hgh

end

section

open Set Topology

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- A continuous section of a covering is a closed embedding without separation assumptions. -/
theorem IsCoveringMap.isClosedEmbedding_section {p : E → X} (hp : IsCoveringMap p)
    (g : C(X, E)) (hg : p ∘ g = id) : IsClosedEmbedding g := by
  have hgo : IsOpenEmbedding g := by
    apply hp.isLocalHomeomorph.isOpenEmbedding_of_comp _ g.continuous
    rw [hg]
    exact IsOpenEmbedding.id
  have heq : range g = {x | g (p x) = x} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact congrArg g (congrFun hg y)
    · intro hx
      exact ⟨p x, hx⟩
  have hproj : p ∘ (g ∘ p) = p ∘ id := by
    funext x
    exact congrFun hg (p x)
  refine ⟨hgo.isEmbedding, ?_⟩
  rw [heq]
  exact hp.isSeparatedMap.isClosed_eqLocus
    (g.continuous.comp hp.continuous) continuous_id hproj

/-- An injectively indexed exhaustive family of covering sections is locally finite. -/
theorem IsCoveringMap.locallyFinite_sections [PreconnectedSpace X]
    {p : E → X} (hp : IsCoveringMap p) {ι : Type*} (g : ι → C(X, E))
    (hg : ∀ i, p ∘ g i = id) (hi : Function.Injective g)
    (hc : ∀ e : E, ∃ i, e ∈ range (g i)) : LocallyFinite (fun i => range (g i)) := by
  intro e
  obtain ⟨i, hei⟩ := hc e
  have hgo : IsOpenEmbedding (g i) := by
    apply hp.isLocalHomeomorph.isOpenEmbedding_of_comp _ (g i).continuous
    rw [hg i]
    exact IsOpenEmbedding.id
  refine ⟨range (g i), hgo.isOpen_range.mem_nhds hei,
    (finite_singleton i).subset ?_⟩
  intro j hj
  exact mem_singleton_iff.mpr
    (hi (lifts_eq_of_range_inter hp Function.injective_id (hg j) (hg i) hj))

/-- A covering over a simply connected base has an exhaustive locally finite family of sections. -/
theorem IsCoveringMap.exists_locallyFinite_sections [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {p : E → X} (hp : IsCoveringMap p) (x₀ : X) :
    ∃ g : (p ⁻¹' {x₀}) → C(X, E),
      (∀ i, g i x₀ = i) ∧ (∀ i, p ∘ g i = id) ∧ Function.Injective g ∧
      (∀ e : E, ∃ i, e ∈ range (g i)) ∧ LocallyFinite (fun i => range (g i)) := by
  classical
  choose g hg using fun i : p ⁻¹' {x₀} =>
    (hp.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀ i i.property).exists
  have hgi : Function.Injective g := by
    intro i j hij
    apply Subtype.ext
    exact (hg i).1.symm.trans ((congrArg (fun f : C(X, E) => f x₀) hij).trans (hg j).1)
  have hgc : ∀ e : E, ∃ i, e ∈ range (g i) := by
    intro e
    obtain ⟨h, hh, _⟩ := hp.existsUnique_continuousMap_lifts (ContinuousMap.id X) (p e) e rfl
    let i : p ⁻¹' {x₀} := ⟨h x₀, congrFun hh.2 x₀⟩
    have heq : g i = h := DFunLike.coe_injective (hp.eq_of_comp_eq (g i).continuous h.continuous
      ((hg i).2.trans hh.2.symm) x₀ (hg i).1)
    exact ⟨i, p e, by rw [heq, hh.1]⟩
  exact ⟨g, fun i => (hg i).1, fun i => (hg i).2, hgi, hgc,
    hp.locallyFinite_sections g (fun i => (hg i).2) hgi hgc⟩

end

section

open Set Topology

variable {A E ι : Type*} [TopologicalSpace A] [TopologicalSpace E]

/-- A closed embedding preserves local finiteness of families of subsets. -/
theorem LocallyFinite.image_isClosedEmbedding {f : ι → Set A} (hf : LocallyFinite f)
    {e : A → E} (he : IsClosedEmbedding e) : LocallyFinite (fun i => e '' f i) := by
  intro x
  by_cases hx : x ∈ range e
  · obtain ⟨a, rfl⟩ := hx
    obtain ⟨t, ht, hft⟩ := hf a
    obtain ⟨u, hut, hu, hau⟩ := mem_nhds_iff.mp ht
    have heau : e a ∈ (e '' uᶜ)ᶜ := by
      rintro ⟨b, hb, hba⟩
      exact hb (he.injective hba ▸ hau)
    refine ⟨(e '' uᶜ)ᶜ, (he.isClosedMap _ hu.isClosed_compl).isOpen_compl.mem_nhds heau,
      hft.subset ?_⟩
    rintro i ⟨y, ⟨b, hb, rfl⟩, hby⟩
    have hbu : b ∈ u := by
      by_contra h
      exact hby ⟨b, h, rfl⟩
    exact ⟨b, hb, hut hbu⟩
  · refine ⟨(range e)ᶜ, he.isClosed_range.isOpen_compl.mem_nhds hx,
      (finite_empty : (∅ : Set ι).Finite).subset ?_⟩
    rintro i ⟨y, ⟨a, ha, rfl⟩, hy⟩
    exact (hy (mem_range_self a)).elim

end

section

open Set Topology

variable {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]

/-- A covering of a Hausdorff space is Hausdorff, including for arbitrary fibres. -/
theorem IsCoveringMap.t2Space [T2Space M] {p : N → M} (hp : IsCoveringMap p) :
    T2Space N := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases h : p x = p y
  · exact hp.isSeparatedMap x y h hxy
  · obtain ⟨U, V, hU, hV, hxU, hyV, hd⟩ := t2_separation h
    exact ⟨p ⁻¹' U, p ⁻¹' V, hU.preimage hp.continuous, hV.preimage hp.continuous,
      hxU, hyV, hd.preimage p⟩

end
