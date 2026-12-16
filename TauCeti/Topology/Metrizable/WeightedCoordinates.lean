/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Topology.MetricSpace.Kuratowski

/-!
# Metrizability from weighted coordinates

For coordinates defined only where a weight is positive, scaling a bounded embedding by
the weight makes the coordinate continuous across the zero set. This gives a metrization
criterion for spaces with a countable family of such coordinates, including infinite joins.
-/

public section

open Topology TopologicalSpace

universe u v

namespace TauCeti

/-- A T₀ topology detected by countably many nonnegative continuous weights and metrizable
coordinates continuous on their positive sets is metrizable. The values of the coordinates
at zero weight are immaterial. -/
theorem metrizableSpace_of_weightedCoordinates {X : Type u} {Y : Type v}
    [t : TopologicalSpace X] [T0Space X] [TopologicalSpace Y] [MetrizableSpace Y]
    (w : ℕ → X → ℝ) (l : ℕ → X → Y) (hn : ∀ i x, 0 ≤ w i x)
    (hw : ∀ i, Continuous (w i)) (hl : ∀ i, ContinuousOn (l i) {x | 0 < w i x})
    (ht : ∀ {Z : Type u} [TopologicalSpace Z] (f : Z → X),
      (∀ i, Continuous fun z ↦ w i (f z)) →
      (∀ i, ContinuousOn (fun z ↦ l i (f z)) {z | 0 < w i (f z)}) → Continuous f) :
    MetrizableSpace X := by
  cases isEmpty_or_nonempty X with
  | inl => infer_instance
  | inr h =>
    let := metrizableSpaceMetric Y
    let e := fun y ↦ (Homeomorph.unitBall (kuratowskiEmbedding (l 0 h.some) y)).val
    have he : IsEmbedding e := IsEmbedding.subtypeVal.comp
      (Homeomorph.unitBall.isEmbedding.comp (isometry_kuratowskiEmbedding _).isEmbedding)
    let F := fun (x : X) (i : ℕ) ↦ (w i x, w i x • e (l i x))
    have hc : Continuous F := by
      refine continuous_pi fun i ↦ (hw i).prodMk (continuous_iff_continuousAt.mpr fun x ↦ ?_)
      rcases (hn i x).eq_or_lt with hx | hx
      · rw [ContinuousAt, ← hx, zero_smul]
        refine squeeze_zero_norm (a := w i) (fun y ↦ ?_) ((hw i).tendsto' x 0 hx.symm)
        have hb : ‖e (l i y)‖ < 1 := mem_ball_zero_iff.mp (Homeomorph.unitBall _).property
        rw [norm_smul, Real.norm_of_nonneg (hn i y)]
        exact mul_le_of_le_one_right (hn i y) hb.le
      · exact (hw i).continuousAt.smul (he.continuous.continuousAt.comp
          ((hl i).continuousAt ((isOpen_lt continuous_const (hw i)).mem_nhds hx)))
    have recover {Z : Type u} [TopologicalSpace Z] (f : Z → X) (hf : Continuous (F ∘ f)) :
        Continuous f := by
      have hp := continuous_pi_iff.mp hf
      refine ht f (fun i ↦ (hp i).fst) fun i ↦ ?_
      rw [he.isInducing.continuousOn_iff]
      exact (((hp i).fst.continuousOn.inv₀ (fun _ hx ↦ ne_of_gt hx)).smul
        (hp i).snd.continuousOn).congr fun z hz ↦
          (inv_smul_smul₀ (ne_of_gt (a := w i (f z)) hz) (e (l i (f z)))).symm
    have hi : IsInducing F := by
      refine ⟨le_antisymm (continuous_iff_le_induced.mp hc) (continuous_id_iff_le.mp ?_)⟩
      exact @recover X (induced F inferInstance) id continuous_induced_dom
    exact hi.isEmbedding.metrizableSpace

end TauCeti
