/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousOn

/-!
# Compact sets read through a continuous inverse

If a map `G : X → Y` has an inverse `Φ` which is continuous on `S ⊆ Y` with values in `W ⊆ X`,
then for every compact `A ⊆ S` the part of `W` that `G` sends into `A` is the image `Φ '' A`, so
it is compact (`IsCompact.inter_preimage_of_continuousOn_inverse`). `G` itself need not be
continuous. A typical use reads compact subsets of a coordinate ball back on a manifold, where
`G` is a coordinate map and `Φ` the inverse chart.
-/

public section

open Set

/-- Let `Φ` be continuous on `S` with values in `W`, and let `G` and `Φ` be inverse to each other,
`G ∘ Φ = id` on `S` and `Φ ∘ G = id` on `W`. Then for every compact `A ⊆ S` the part of `W` that
`G` maps into `A` is compact, since it is the image `Φ '' A`. -/
theorem IsCompact.inter_preimage_of_continuousOn_inverse {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {G : X → Y} {W : Set X} {Φ : Y → X} {S A : Set Y} (hA : IsCompact A)
    (hAS : A ⊆ S) (hΦ : ContinuousOn Φ S) (hΦW : MapsTo Φ S W) (hGΦ : ∀ v ∈ S, G (Φ v) = v)
    (hΦG : ∀ x ∈ W, Φ (G x) = x) : IsCompact (W ∩ G ⁻¹' A) := by
  have heq : W ∩ G ⁻¹' A = Φ '' A := by
    ext x
    refine ⟨fun hx ↦ ⟨G x, hx.2, hΦG x hx.1⟩, ?_⟩
    rintro ⟨v, hv, rfl⟩
    exact ⟨hΦW (hAS hv), by simpa only [mem_preimage, hGΦ v (hAS hv)] using hv⟩
  rw [heq]
  exact hA.image_of_continuousOn (hΦ.mono hAS)
