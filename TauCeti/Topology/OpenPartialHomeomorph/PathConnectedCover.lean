/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import TauCeti.Data.Set.Image

/-!
# Chart transport of path-connected covers

An open partial homeomorphism transports local disjoint open path-connected covers of
complements when the removed sets agree in the chart.

Adapted from the sector constructions in [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
(revision `381ba51aca2ed7fbee89c3849cf635e6177b2298`).
-/

public section

open Set Topology Function

namespace OpenPartialHomeomorph

/-- If the complement of `B` has disjoint open path-connected covers in arbitrarily small
target neighborhoods, the complement of the locally corresponding set `A` has such covers
near the source point. -/
theorem exists_isOpen_isPathConnected_cover_sdiff
    {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : OpenPartialHomeomorph X Y) {p : X} (hp : p ∈ F.source)
    {s A : Set X} (hs : s ∈ 𝓝 p) {N B : Set Y} (hN : N ∈ 𝓝 (F p))
    (hlocal : ∀ z ∈ N ∩ F.target, F.symm z ∈ A ↔ z ∈ B)
    (hcover : ∀ t ∈ 𝓝 (F p), ∃ (W : Set Y) (Q : I → Set Y),
      IsOpen W ∧ F p ∈ W ∧ W ⊆ t ∧ (∀ i, IsOpen (Q i) ∧ IsPathConnected (Q i)) ∧
      Pairwise (Disjoint on Q) ∧ (⋃ i, Q i) = W \ B) :
    ∃ (Z : Set X) (U : I → Set X), IsOpen Z ∧ p ∈ Z ∧ Z ⊆ s ∧
      (∀ i, IsOpen (U i) ∧ IsPathConnected (U i)) ∧
      Pairwise (Disjoint on U) ∧ (⋃ i, U i) = Z \ A := by
  have ht : N ∩ F.target ∩ F.symm ⁻¹' s ∈ 𝓝 (F p) :=
    Filter.inter_mem (Filter.inter_mem hN (F.open_target.mem_nhds (F.map_source hp)))
      ((F.tendsto_symm hp).eventually_mem hs)
  obtain ⟨W, Q, hW, hpW, hsub, hQ, hdisj, hunion⟩ := hcover _ ht
  have htarget : W ⊆ F.target := fun _ hz ↦ (hsub hz).1.2
  have hQtarget (i : I) : Q i ⊆ F.target :=
    (subset_iUnion Q i).trans ((hunion ▸ sdiff_subset).trans htarget)
  refine ⟨F.symm '' W, fun i ↦ F.symm '' Q i,
    F.isOpen_image_symm_of_subset_target hW htarget,
    ⟨F p, hpW, F.left_inv hp⟩, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hsub hz).2
  · intro i
    exact ⟨F.isOpen_image_symm_of_subset_target (hQ i).1 (hQtarget i),
      (hQ i).2.image' (F.continuousOn_symm.mono (hQtarget i))⟩
  · intro i j hij
    exact (hdisj hij).image F.symm.injOn (hQtarget i) (hQtarget j)
  · rw [← image_iUnion, hunion]
    exact TauCeti.image_sdiff_of_mem_iff fun z hz ↦ hlocal z (hsub hz).1

end OpenPartialHomeomorph
