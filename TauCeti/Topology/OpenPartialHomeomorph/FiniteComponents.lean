/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import TauCeti.Topology.ConnectedComponents

/-!
# Transport of finite complementary component bounds

Adapted from [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
(revision `381ba51aca2ed7fbee89c3849cf635e6177b2298`): `finite_complement_chart_image`
and the neighborhood transport in `ChartLevel.Neighborhood`.
-/

public section

open Set Topology

namespace OpenPartialHomeomorph

variable {M : Type*} [TopologicalSpace M]

/-- An open partial homeomorphism transports a complementary neighborhood,
retaining finiteness of components and the requested containment. -/
theorem finite_connectedComponents_symm_image_sdiff
    {Y : Type*} [TopologicalSpace Y] (c : OpenPartialHomeomorph M Y)
    {p : M} {W B : Set Y} {A s : Set M}
    (hp : p ∈ c.source) (hW : IsOpen W) (hpW : c p ∈ W)
    (htarget : W ⊆ c.target)
    (hlocal : ∀ z ∈ W, c.symm z ∈ A ↔ z ∈ B)
    (hsub : W ⊆ c.symm ⁻¹' s)
    (hfinite : Finite (ConnectedComponents ((W \ B) : Set Y))) :
    IsOpen (c.symm '' W) ∧ p ∈ c.symm '' W ∧ c.symm '' W ⊆ s ∧
      Finite (ConnectedComponents (((c.symm '' W) \ A) : Set M)) := by
  have hdiff : c.symm '' (W \ B) = (c.symm '' W) \ A := by
    ext x
    constructor
    · rintro ⟨z, ⟨hzW, hzB⟩, rfl⟩
      exact ⟨⟨z, hzW, rfl⟩, fun h => hzB ((hlocal z hzW).mp h)⟩
    · rintro ⟨⟨z, hzW, rfl⟩, hzA⟩
      exact ⟨z, ⟨hzW, fun h => hzA ((hlocal z hzW).mpr h)⟩, rfl⟩
  refine ⟨c.isOpen_image_symm_of_subset_target hW htarget,
    ⟨c p, hpW, c.left_inv hp⟩, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hsub hz
  · have := hfinite
    rw [← hdiff]
    exact (c.continuousOn_symm.mono (sdiff_subset.trans htarget)).finite_connectedComponents_image

/-- A local finite-component bound on the complement of `B` transports through a chart to
the complement of the locally corresponding set `A`. -/
theorem exists_finite_connectedComponents_sdiff
    {Y : Type*} [TopologicalSpace Y] (c : OpenPartialHomeomorph M Y)
    {p : M} (hp : p ∈ c.source) {A s : Set M} {N B : Set Y}
    (hN : N ∈ 𝓝 (c p)) (hlocal : ∀ z ∈ N, c.symm z ∈ A ↔ z ∈ B)
    (hs : s ∈ 𝓝 p)
    (hfinite : ∀ t ∈ 𝓝 (c p), ∃ W, IsOpen W ∧ c p ∈ W ∧ W ⊆ t ∧
      Finite (ConnectedComponents (W \ B : Set Y))) :
    ∃ Z : Set M, IsOpen Z ∧ p ∈ Z ∧ Z ⊆ s ∧
      Finite (ConnectedComponents (Z \ A : Set M)) := by
  have htarget := c.map_source hp
  have hnbhd : N ∩ (c.target ∩ c.symm ⁻¹' s) ∈ 𝓝 (c p) := by
    refine Filter.inter_mem hN (Filter.inter_mem (c.open_target.mem_nhds htarget) ?_)
    apply (c.continuousAt_symm htarget).preimage_mem_nhds
    simpa only [c.left_inv hp] using hs
  obtain ⟨W, hW, hpW, hsub, hWfinite⟩ := hfinite _ hnbhd
  exact ⟨c.symm '' W, c.finite_connectedComponents_symm_image_sdiff hp hW hpW
    (fun z hz => (hsub hz).2.1) (fun z hz => hlocal z (hsub hz).1)
    (fun z hz => (hsub hz).2.2) hWfinite⟩

end OpenPartialHomeomorph
