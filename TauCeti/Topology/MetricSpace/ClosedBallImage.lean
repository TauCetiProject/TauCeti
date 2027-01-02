/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import TauCeti.Topology.Constructions.ClippedProjection

/-!
# The images of closed balls under a family of maps

For a jointly continuous family `f p` of maps from a proper pseudometric space to a Hausdorff
space, the set of pairs `(p, y)` with `y` in the image under `f p` of a closed ball, whose radius
depends continuously on `p`, is closed.

## Main results

* `TauCeti.isClosed_setOf_mem_image_closedBall`: the statement above.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199.
* Ported from `Novikov/Microbundle/Kister.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu,
  and generalised to maps from a proper pseudometric space to a Hausdorff space.
-/

public section

open Set Metric

namespace TauCeti

/-- Let `f : P → E → F` be jointly continuous, from a proper pseudometric space `E` to a Hausdorff
space `F`, and let the radius `b p` depend continuously on `p`. Then the set of pairs `(p, y)` with
`y` in the image of the closed ball of radius `b p` about `x` under `f p` is closed. -/
theorem isClosed_setOf_mem_image_closedBall {P E F : Type*} [TopologicalSpace P]
    [PseudoMetricSpace E] [ProperSpace E] [TopologicalSpace F] [T2Space F] {f : P → E → F}
    (hf : Continuous fun w : P × E => f w.1 w.2) (x : E) {b : P → ℝ} (hb : Continuous b) :
    IsClosed {w : P × F | w.2 ∈ f w.1 '' closedBall x (b w.1)} := by
  have heq : {w : P × F | w.2 ∈ f w.1 '' closedBall x (b w.1)} =
      Prod.fst '' {w : (P × F) × E | dist w.2 x ≤ b w.1.1 ∧ f w.1.1 w.2 = w.1.2} := by
    ext ⟨p, y⟩
    constructor
    · rintro ⟨z, hz, hzy⟩
      exact ⟨((p, y), z), ⟨mem_closedBall.mp hz, hzy⟩, rfl⟩
    · rintro ⟨⟨w, z⟩, ⟨hz, hzy⟩, rfl⟩
      exact ⟨z, mem_closedBall.mpr hz, hzy⟩
  rw [heq]
  have hbc : Continuous fun w : (P × F) × E => b w.1.1 :=
    hb.comp (continuous_fst.comp continuous_fst)
  refine IsClosed.isClosed_image_fst_of_locally_subset_isCompact
    ((isClosed_le (continuous_snd.dist continuous_const) hbc).inter (isClosed_eq
      (hf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      (continuous_snd.comp continuous_fst))) fun q => ?_
  exact ⟨{w : P × F | b w.1 < b q.1 + 1},
    (isOpen_lt (hb.comp continuous_fst) continuous_const).mem_nhds (lt_add_one _),
    closedBall x (b q.1 + 1), isCompact_closedBall _ _,
    fun w hw hwq => mem_closedBall.mpr (hw.1.trans (le_of_lt hwq))⟩

end TauCeti
