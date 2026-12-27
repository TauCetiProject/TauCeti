/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Topology.Instances.AddCircle.PolarMap

/-!
# The boundary circle of an annulus

Let `Y` and `Z` be intervals of `ℝ` with least elements, given as linear orders with order
embeddings in `ℝ` with order-connected range, and suppose that `Y` has no greatest element. The
annulus `AddCircle ℓ × Y`, where `ℓ ≠ 0`, then has the single boundary circle `y = ⊥`. By invariance
of domain, an open embedding of `AddCircle ℓ × Z` in `AddCircle ℓ × Y` maps the boundary circle
`z = ⊥` into the boundary circle (`TauCeti.snd_apply_bot_of_isOpenEmbedding`). In particular every
homeomorphism of `AddCircle ℓ × Y` preserves the boundary circle. Without the condition on `Y` this
fails: the reflection of `AddCircle ℓ × [0, 1]` exchanges two boundary circles.
-/

public section

open Function Set Topology

namespace TauCeti

variable {Y Z : Type*} [LinearOrder Y] [TopologicalSpace Y] [OrderTopology Y] [OrderBot Y]
  [NoMaxOrder Y] [LinearOrder Z] [TopologicalSpace Z] [OrderTopology Z] [OrderBot Z]
  {i : Z ↪o ℝ} {j : Y ↪o ℝ} {ℓ : ℝ}

/-- **Invariance of the boundary circle.** Let `Y` and `Z` be intervals with least elements, `Y`
without a greatest element. An open embedding of the annulus `AddCircle ℓ × Z` in the annulus
`AddCircle ℓ × Y` maps the boundary circle `z = ⊥` into the boundary circle `y = ⊥`. -/
theorem snd_apply_bot_of_isOpenEmbedding (hi : (range i).OrdConnected)
    (hj : (range j).OrdConnected) (hℓ : ℓ ≠ 0) {f : AddCircle ℓ × Z → AddCircle ℓ × Y}
    (hf : IsOpenEmbedding f) (θ : AddCircle ℓ) : (f (θ, ⊥)).2 = ⊥ := by
  by_contra hne
  obtain ⟨b, hb⟩ := exists_gt (f (θ, ⊥)).2
  -- The polar maps embed the annuli in the plane, the source outside the open disc bounded by the
  -- image of its boundary circle.
  have hP : IsEmbedding (polarMap ℓ i) := isEmbedding_polarMap hℓ hi
  have hQ : IsEmbedding (polarMap ℓ j) := isEmbedding_polarMap hℓ hj
  have hQf : IsEmbedding (polarMap ℓ j ∘ f) := hQ.comp hf.isEmbedding
  -- The image of `f (θ, ⊥)` is an interior point of the image of `f`.
  have hint : polarMap ℓ j (f (θ, ⊥)) ∈ interior (range (polarMap ℓ j ∘ f)) := by
    rw [mem_interior_iff_mem_nhds, range_comp, ← hQ.map_nhds_of_mem _
      (range_polarMap_mem_nhds hℓ hj (bot_lt_iff_ne_bot.2 hne) hb)]
    exact Filter.image_mem_map (hf.isOpen_range.mem_nhds (mem_range_self _))
  -- So a point of the bounding circle is an interior point of the image of the source.
  let g : range (polarMap ℓ j ∘ f) ≃ₜ range (polarMap ℓ i) :=
    hQf.toHomeomorph.symm.trans hP.toHomeomorph
  let w : range (polarMap ℓ j ∘ f) := hQf.toHomeomorph (θ, ⊥)
  have hg : (g w : ℂ) = polarMap ℓ i (θ, ⊥) := by simp [g, w]
  have h := (g.coe_apply_mem_interior_iff (E := ℂ) (F := ℂ) rfl w).2 hint
  have hsub : range (polarMap ℓ i) ⊆ (Metric.ball (0 : ℂ) (Real.exp (i ⊥)))ᶜ := by
    rintro _ ⟨v, rfl⟩
    simp
  have h' := interior_mono hsub h
  rw [interior_compl, closure_ball _ (Real.exp_pos _).ne', hg] at h'
  simp at h'

end TauCeti
