/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance

import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Distances to images under maps of two variables

Let `f` be Lipschitz in each of its two variables, with constants `K₁` and `K₂`, on the sets
concerned. The extended distance from `f x y` to `Set.image2 f s t` is at most
`K₁ * infEDist x s + K₂ * infEDist y t`, and the Hausdorff extended distance between two such images
is at most the sum of those of the factors with the same weights. These are the two-variable
versions of `LipschitzWith.infEDist_image_le` and `LipschitzWith.hausdorffEDist_image_le`, in
`TauCeti.Topology.MetricSpace.HausdorffDistance`. As there, the constants are nonzero, so that the
bounds hold for all sets, also empty ones, where the distances are `∞`.

The real distance satisfies the same bound for all constants and all sets. Hence the distance to a
set closed under a binary operation `f` satisfies
`infDist (f x y) C ≤ K₁ * infDist x C + K₂ * infDist y C`.

## Main results

* `Metric.infEDist_image2_le`: the bound for the extended distance from a point to an image.
* `Metric.hausdorffEDist_image2_le`: the bound for the Hausdorff distance between two images.
* `Metric.infDist_image2_le`: the bound for the real distance from a point to an image.
* `Metric.infDist_le_of_image2_subset`: the bound for the real distance to a set closed under `f`.
-/

public section

open Set
open scoped NNReal

namespace Metric

section PseudoEMetricSpace

variable {α β γ : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β] [PseudoEMetricSpace γ]
  {f : α → β → γ} {K₁ K₂ : ℝ≥0}

/-- If `f · y` is `K₁`-Lipschitz on `insert x s` and `f a` is `K₂`-Lipschitz on `insert y t` for
every `a ∈ s`, with nonzero constants, the extended distance from `f x y` to the image of `s × t`
under `f` is at most `K₁ * infEDist x s + K₂ * infEDist y t`. -/
theorem infEDist_image2_le {x : α} {y : β} {s : Set α} {t : Set β}
    (hf₁ : LipschitzOnWith K₁ (f · y) (insert x s))
    (hf₂ : ∀ a ∈ s, LipschitzOnWith K₂ (f a) (insert y t)) (hK₁ : K₁ ≠ 0) (hK₂ : K₂ ≠ 0) :
    infEDist (f x y) (image2 f s t) ≤ K₁ * infEDist x s + K₂ * infEDist y t := by
  simp only [infEDist, ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.2 hK₁) ENNReal.coe_ne_top,
    ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.2 hK₂) ENNReal.coe_ne_top]
  refine ENNReal.le_iInf₂_add_iInf₂ fun a ha b hb ↦ ?_
  exact (iInf₂_le (f a b) (mem_image2_of_mem ha hb)).trans ((edist_triangle _ (f a y) _).trans
    (add_le_add (hf₁ (mem_insert _ _) (mem_insert_of_mem _ ha))
      (hf₂ a ha (mem_insert _ _) (mem_insert_of_mem _ hb))))

/-- If `f` is Lipschitz in each variable on the unions `s₁ ∪ t₁` and `s₂ ∪ t₂`, with nonzero
constants `K₁` and `K₂`, the Hausdorff extended distance between the images of `s₁ × s₂` and
`t₁ × t₂` under `f` is at most `K₁ * hausdorffEDist s₁ t₁ + K₂ * hausdorffEDist s₂ t₂`. -/
theorem hausdorffEDist_image2_le {s₁ t₁ : Set α} {s₂ t₂ : Set β}
    (hf₁ : ∀ b ∈ s₂ ∪ t₂, LipschitzOnWith K₁ (f · b) (s₁ ∪ t₁))
    (hf₂ : ∀ a ∈ s₁ ∪ t₁, LipschitzOnWith K₂ (f a) (s₂ ∪ t₂)) (hK₁ : K₁ ≠ 0) (hK₂ : K₂ ≠ 0) :
    hausdorffEDist (image2 f s₁ s₂) (image2 f t₁ t₂) ≤
      K₁ * hausdorffEDist s₁ t₁ + K₂ * hausdorffEDist s₂ t₂ := by
  refine hausdorffEDist_le_of_infEDist ?_ ?_ <;> refine forall_mem_image2.2 fun x hx y hy ↦ ?_
  · refine (infEDist_image2_le ((hf₁ y (.inl hy)).mono ?_)
      (fun a ha ↦ (hf₂ a (.inr ha)).mono ?_) hK₁ hK₂).trans ?_
    · exact insert_subset (.inl hx) subset_union_right
    · exact insert_subset (.inl hy) subset_union_right
    · gcongr <;> exact infEDist_le_hausdorffEDist_of_mem ‹_›
  · rw [hausdorffEDist_comm (s := s₁), hausdorffEDist_comm (s := s₂)]
    refine (infEDist_image2_le ((hf₁ y (.inr hy)).mono ?_)
      (fun a ha ↦ (hf₂ a (.inl ha)).mono ?_) hK₁ hK₂).trans ?_
    · exact insert_subset (.inr hx) subset_union_left
    · exact insert_subset (.inr hy) subset_union_left
    · gcongr <;> exact infEDist_le_hausdorffEDist_of_mem ‹_›

end PseudoEMetricSpace

section PseudoMetricSpace

variable {α β γ : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] [PseudoMetricSpace γ]
  {K₁ K₂ : ℝ≥0}

/-- The real form of `Metric.infEDist_image2_le`. It holds for all constants, and also when `s` or
`t` is empty, since `infDist x ∅ = 0`. -/
theorem infDist_image2_le {f : α → β → γ} {x : α} {y : β} {s : Set α} {t : Set β}
    (hf₁ : LipschitzOnWith K₁ (f · y) (insert x s))
    (hf₂ : ∀ a ∈ s, LipschitzOnWith K₂ (f a) (insert y t)) :
    infDist (f x y) (image2 f s t) ≤ K₁ * infDist x s + K₂ * infDist y t := by
  have h₀ : 0 ≤ K₁ * infDist x s + K₂ * infDist y t :=
    add_nonneg (mul_nonneg K₁.coe_nonneg infDist_nonneg) (mul_nonneg K₂.coe_nonneg infDist_nonneg)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rwa [image2_empty_left, infDist_empty]
  rcases t.eq_empty_or_nonempty with rfl | ht
  · rwa [image2_empty_right, infDist_empty]
  exact le_mul_infDist_add_mul_infDist hs ht fun a ha b hb ↦
    (infDist_le_dist_of_mem (mem_image2_of_mem ha hb)).trans ((dist_triangle _ (f a y) _).trans
      (add_le_add (hf₁.dist_le_mul _ (mem_insert _ _) _ (mem_insert_of_mem _ ha))
        ((hf₂ a ha).dist_le_mul _ (mem_insert _ _) _ (mem_insert_of_mem _ hb))))

/-- **The distance to a set closed under a binary operation.** If `f a b ∈ C` for `a, b ∈ C`, and
`f` is Lipschitz in each variable as in `Metric.infDist_image2_le`, then
`infDist (f x y) C ≤ K₁ * infDist x C + K₂ * infDist y C`. The set `C` may be empty. -/
theorem infDist_le_of_image2_subset {f : α → α → α} {C : Set α} (hC : image2 f C C ⊆ C) {x y : α}
    (hf₁ : LipschitzOnWith K₁ (f · y) (insert x C))
    (hf₂ : ∀ a ∈ C, LipschitzOnWith K₂ (f a) (insert y C)) :
    infDist (f x y) C ≤ K₁ * infDist x C + K₂ * infDist y C := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp only [infDist_empty, mul_zero, add_zero, le_refl]
  · exact (infDist_le_infDist_of_subset hC (hne.image2 hne)).trans (infDist_image2_le hf₁ hf₂)

end PseudoMetricSpace

end Metric
