/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Distances to images under maps of two variables

Let `f` be `1`-Lipschitz in each of its two variables. The extended distance from `f x y` to
`Set.image2 f s t` is at most `infEDist x s + infEDist y t`, and the Hausdorff extended distance
between two such images is at most the sum of those of the factors. These are the two-variable
versions of `LipschitzWith.infEDist_image_le` and `LipschitzWith.hausdorffEDist_image_le`, in
`TauCeti.Topology.MetricSpace.HausdorffDistance`.

## Main results

* `Metric.infEDist_image2_le`: the bound for the distance from a point to an image.
* `Metric.hausdorffEDist_image2_le`: the bound for the Hausdorff distance between two images.
-/

public section

open Set

namespace Metric

variable {α β γ : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β] [PseudoEMetricSpace γ]
  {f : α → β → γ}

/-- If `f` is `1`-Lipschitz in each variable, the extended distance from `f x y` to the image of
`s × t` under `f` is at most the sum of the extended distances from `x` to `s` and from `y` to
`t`. -/
theorem infEDist_image2_le (hf₁ : ∀ b, LipschitzWith 1 (f · b)) (hf₂ : ∀ a, LipschitzWith 1 (f a))
    (x : α) (y : β) (s : Set α) (t : Set β) :
    infEDist (f x y) (image2 f s t) ≤ infEDist x s + infEDist y t := by
  simp only [infEDist]
  refine ENNReal.le_iInf₂_add_iInf₂ fun a ha b hb ↦ ?_
  refine (iInf₂_le (f a b) (mem_image2_of_mem ha hb)).trans ((edist_triangle _ (f a y) _).trans ?_)
  simpa only [ENNReal.coe_one, one_mul] using add_le_add (hf₁ y x a) (hf₂ a y b)

/-- If `f` is `1`-Lipschitz in each variable, the Hausdorff extended distance between the images of
`s₁ × s₂` and `t₁ × t₂` under `f` is at most the sum of the Hausdorff extended distances of the
factors. -/
theorem hausdorffEDist_image2_le (hf₁ : ∀ b, LipschitzWith 1 (f · b))
    (hf₂ : ∀ a, LipschitzWith 1 (f a)) (s₁ t₁ : Set α) (s₂ t₂ : Set β) :
    hausdorffEDist (image2 f s₁ s₂) (image2 f t₁ t₂) ≤
      hausdorffEDist s₁ t₁ + hausdorffEDist s₂ t₂ := by
  refine hausdorffEDist_le_of_infEDist ?_ ?_ <;> refine forall_mem_image2.2 fun x hx y hy ↦ ?_
  · exact (infEDist_image2_le hf₁ hf₂ x y t₁ t₂).trans
      (add_le_add (infEDist_le_hausdorffEDist_of_mem hx) (infEDist_le_hausdorffEDist_of_mem hy))
  · rw [hausdorffEDist_comm (s := s₁), hausdorffEDist_comm (s := s₂)]
    exact (infEDist_image2_le hf₁ hf₂ x y s₁ s₂).trans
      (add_le_add (infEDist_le_hausdorffEDist_of_mem hx) (infEDist_le_hausdorffEDist_of_mem hy))

end Metric
