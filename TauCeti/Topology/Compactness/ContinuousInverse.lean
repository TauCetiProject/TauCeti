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

If `A ⊆ Y` is compact and a map `G : X → Y` has an inverse `Φ` on `A` which is continuous on `A`
with values in `W ⊆ X`, then the part of `W` that `G` sends into `A` is the image `Φ '' A`, so it
is compact (`IsCompact.inter_preimage_of_continuousOn_inverse`). `G` itself need not be
continuous. A typical use reads compact subsets of a coordinate ball back on a manifold, where
`G` is a coordinate map and `Φ` the inverse chart.
-/

public section

open Set

/-- Let `A` be compact and `Φ` continuous on `A` with values in `W`, and let `G` and `Φ` be inverse
to each other, `G ∘ Φ = id` on `A` and `Φ ∘ G = id` on `W ∩ G ⁻¹' A`. Then the part of `W` that
`G` maps into `A` is compact, since it is the image `Φ '' A`. -/
theorem IsCompact.inter_preimage_of_continuousOn_inverse {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {G : X → Y} {W : Set X} {Φ : Y → X} {A : Set Y} (hA : IsCompact A)
    (hΦ : ContinuousOn Φ A) (hΦW : MapsTo Φ A W) (hGΦ : ∀ v ∈ A, G (Φ v) = v)
    (hΦG : ∀ x ∈ W, G x ∈ A → Φ (G x) = x) : IsCompact (W ∩ G ⁻¹' A) := by
  have heq : W ∩ G ⁻¹' A = Φ '' A := by
    ext x
    refine ⟨fun hx ↦ ⟨G x, hx.2, hΦG x hx.1 hx.2⟩, ?_⟩
    rintro ⟨v, hv, rfl⟩
    exact ⟨hΦW hv, by simpa only [mem_preimage, hGΦ v hv] using hv⟩
  rw [heq]
  exact hA.image_of_continuousOn hΦ
