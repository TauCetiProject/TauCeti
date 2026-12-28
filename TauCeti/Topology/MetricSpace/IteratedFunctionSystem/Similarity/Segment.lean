/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Between
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Midpoint
import Mathlib.LinearAlgebra.AffineSpace.MidpointZero
import TauCeti.Analysis.Convex.Between

/-!
# Segments in attractors of midpoint systems

The midpoint system on two points has their closed segment as attractor. In a larger
midpoint system every pair of generators therefore spans a segment inside the attractor.
This also holds for their images under any common word, giving the straight edges of
the approximating graphs of a Sierpiński simplex.
-/

public section

open Set AffineMap

namespace TauCeti

variable {ι V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- A word of midpoint maps sends a segment onto the segment between the images. -/
@[simp] theorem image_affineSegment_wordMap_midpointIFS (a : ι → P) (w : List ι) (x y : P) :
    (midpointIFS a).wordMap w '' affineSegment ℝ x y =
      affineSegment ℝ ((midpointIFS a).wordMap w x) ((midpointIFS a).wordMap w y) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [IFS.wordMap_cons, image_comp, ih, midpointIFS_apply,
      ← funext (homothety_one_half (k := ℝ) (a i)), affineSegment_image]
    simp only [Function.comp_apply]

/-- The attractor of the two midpoint maps based at the endpoints is the closed segment,
including when the endpoints coincide. -/
theorem isAttractor_affineSegment (a : Bool → P) :
    (midpointIFS a).IsAttractor (affineSegment ℝ (a true) (a false)) where
  isCompact := isCompact_Icc.image lineMap_continuous
  nonempty := (nonempty_Icc.mpr zero_le_one).image _
  iUnion_image_eq := by
    have him (b : Bool) : midpointIFS a b '' affineSegment ℝ (a true) (a false) =
        affineSegment ℝ (midpoint ℝ (a b) (a true)) (midpoint ℝ (a b) (a false)) := by
      simpa only [IFS.wordMap_cons, IFS.wordMap_nil, Function.comp_id, midpointIFS_apply]
        using image_affineSegment_wordMap_midpointIFS a [b] (a true) (a false)
    simp only [him]
    refine Eq.trans ?_ (affineSegment_eq_union_of_mem_affineSegment
      (wbtw_midpoint ℝ (a true) (a false))).symm
    rw [union_eq_iUnion]
    refine iUnion_congr fun b ↦ ?_
    cases b <;> simp [midpoint_comm (R := ℝ) (a false) (a true)]

/-- Every cell of a midpoint attractor contains the segments between its generating points. -/
theorem IFS.IsAttractor.affineSegment_subset_wordMap_image {a : ι → P} {K : Set P}
    (hK : (midpointIFS a).IsAttractor K) (w : List ι) (i j : ι) :
    affineSegment ℝ ((midpointIFS a).wordMap w (a i)) ((midpointIFS a).wordMap w (a j)) ⊆
      (midpointIFS a).wordMap w '' K := by
  rw [← image_affineSegment_wordMap_midpointIFS]
  apply image_mono
  let b : Bool → ι := fun t ↦ cond t i j
  apply (isAttractor_affineSegment (a ∘ b)).subset_of_isClosed hK.isCompact.isClosed hK.nonempty
  intro t
  simpa only [midpointIFS_apply, Function.comp_apply] using hK.mapsTo (b t)

end TauCeti
