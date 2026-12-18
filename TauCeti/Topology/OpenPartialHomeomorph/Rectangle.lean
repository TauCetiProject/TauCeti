/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Rectangular neighborhoods in real product charts

Adapted from [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
(revision `381ba51aca2ed7fbee89c3849cf635e6177b2298`): `exists_rectangle_in_coordinates`.
-/

public section

open Set Topology

namespace OpenPartialHomeomorph

/-- A neighborhood of a source point contains the inverse image of a sufficiently small
open rectangle in the target around its image. -/
theorem exists_Ioo_prod_Ioo_subset_target_image_subset
    {X : Type*} [TopologicalSpace X] (F : OpenPartialHomeomorph X (ℝ × ℝ))
    {p : X} (hp : p ∈ F.source)
    {s : Set X} (hs : s ∈ 𝓝 p) :
    ∃ a b c d : ℝ,
      (F p).1 ∈ Ioo a b ∧ (F p).2 ∈ Ioo c d ∧
      (Ioo a b ×ˢ Ioo c d) ⊆ F.target ∧
      F.symm '' (Ioo a b ×ˢ Ioo c d) ⊆ s := by
  have htarget := F.map_source hp
  have hnbhd : F.target ∩ F.symm ⁻¹' s ∈ 𝓝 (F p) := by
    refine Filter.inter_mem (F.open_target.mem_nhds htarget) ?_
    apply (F.symm.continuousAt htarget).preimage_mem_nhds
    simpa only [F.left_inv hp] using hs
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hnbhd
  obtain ⟨a, b, hab, ha⟩ := mem_nhds_iff_exists_Ioo_subset.mp hA
  obtain ⟨c, d, hcd, hc⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  refine ⟨a, b, c, d, hab, hcd, ?_, ?_⟩
  · exact fun q hq => (hAB ⟨ha hq.1, hc hq.2⟩).1
  · rintro _ ⟨q, hq, rfl⟩
    exact (hAB ⟨ha hq.1, hc hq.2⟩).2

end OpenPartialHomeomorph
