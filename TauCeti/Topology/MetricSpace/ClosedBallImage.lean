/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import TauCeti.Topology.Constructions.ClippedProjection
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# The images of closed balls under a family of maps

Let `f p` be a family of maps from a proper pseudometric space to a Hausdorff space, and let the
radius `b p` be an upper semicontinuous function of `p`. If `f` is jointly continuous on the pairs
`(p, z)` with `z` in the closed ball of radius `b p`, then the set of pairs `(p, y)` with `y` in the
image of that ball under `f p` is closed.

## Main results

* `ContinuousOn.isClosed_setOf_mem_image_closedBall`: the statement above.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199.
* Ported from `Novikov/Microbundle/Kister.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu,
  and generalised to maps from a proper pseudometric space to a Hausdorff space.
-/

public section

open Set Metric

/-- Let `E` be a proper pseudometric space, `F` a Hausdorff space and `b` an upper semicontinuous
radius. If `f : P → E → F` is jointly continuous where `dist z x ≤ b p`, then the set of pairs
`(p, y)` with `y` in the image under `f p` of the closed ball of radius `b p` about `x` is
closed. -/
theorem ContinuousOn.isClosed_setOf_mem_image_closedBall {P E F : Type*} [TopologicalSpace P]
    [PseudoMetricSpace E] [ProperSpace E] [TopologicalSpace F] [T2Space F] {f : P → E → F} {x : E}
    {b : P → ℝ} (hf : ContinuousOn (fun w : P × E => f w.1 w.2) {w | dist w.2 x ≤ b w.1})
    (hb : UpperSemicontinuous b) :
    IsClosed {w : P × F | w.2 ∈ f w.1 '' closedBall x (b w.1)} := by
  let H : Set ((P × F) × E) := {w | dist w.2 x ≤ b w.1.1}
  have hH : IsClosed H := (upperSemicontinuous_iff_isClosed_hypograph.mp hb).preimage
    ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.dist continuous_const))
  have hg : ContinuousOn (fun w : (P × F) × E => (f w.1.1 w.2, w.1.2)) H :=
    (hf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun _ hw => hw).prodMk (continuous_snd.comp continuous_fst).continuousOn
  have heq : {w : P × F | w.2 ∈ f w.1 '' closedBall x (b w.1)} =
      Prod.fst '' (H ∩ (fun w : (P × F) × E => (f w.1.1 w.2, w.1.2)) ⁻¹' diagonal F) := by
    ext ⟨p, y⟩
    constructor
    · rintro ⟨z, hz, hzy⟩
      exact ⟨((p, y), z), ⟨mem_closedBall.mp hz, hzy⟩, rfl⟩
    · rintro ⟨⟨w, z⟩, ⟨hz, hzy⟩, rfl⟩
      exact ⟨z, mem_closedBall.mpr hz, hzy⟩
  rw [heq]
  refine IsClosed.isClosed_image_fst_of_locally_subset_isCompact
    (hg.preimage_isClosed_of_isClosed hH isClosed_diagonal) fun q => ?_
  refine ⟨{w : P × F | b w.1 < b q.1 + 1}, ?_, closedBall x (b q.1 + 1), isCompact_closedBall _ _,
    fun w hw hwq => mem_closedBall.mpr (hw.1.trans (le_of_lt hwq))⟩
  exact ((hb.isOpen_preimage _).preimage continuous_fst).mem_nhds (lt_add_one (b q.1))
