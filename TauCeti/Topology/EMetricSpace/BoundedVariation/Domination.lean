/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Order.Cadlag

/-!
# Functions whose increments are dominated by those of another function

If the increments of `f` are bounded by those of `g`, then the variation of `f` is at most the
variation of `g`, so bounded variation and locally bounded variation pass from `g` to `f`. The most
useful case is that of a real function `g` with `dist (f x) (f y) ≤ g y - g x` for `x ≤ y`: such a
`g` is automatically monotone, so `f` has locally bounded variation, and `f` is right-continuous as
soon as `g` is.

## Main statements

* `eVariationOn.le_of_edist_le`: domination of the increments gives domination of the variations.
* `BoundedVariationOn.of_edist_le`, `LocallyBoundedVariationOn.of_edist_le`: bounded and locally
  bounded variation are inherited from a function with larger increments.
* `LocallyBoundedVariationOn.of_dist_le_sub`: a function whose increments are bounded by those of a
  real function has locally bounded variation.
* `IsRightContinuous.of_dist_le_sub`: it is right-continuous if the real function is.
-/

public section

open Filter Set
open scoped Topology

section EDist

variable {α E F : Type*} [LinearOrder α] [TopologicalSpace E] [WeakPseudoEMetricSpace E]
  [TopologicalSpace F] [WeakPseudoEMetricSpace F] {f : α → E} {g : α → F} {s : Set α}

/-- If the increments of `f` on `s` are bounded by those of `g`, then the variation of `f` on `s` is
at most that of `g`. -/
theorem eVariationOn.le_of_edist_le
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → edist (f x) (f y) ≤ edist (g x) (g y)) :
    eVariationOn f s ≤ eVariationOn g s := by
  refine iSup_mono fun p ↦ Finset.sum_le_sum fun i _ ↦ ?_
  rw [edist_comm (f _), edist_comm (g _)]
  exact h _ (p.2.property.2 _) _ (p.2.property.2 _) (p.2.property.1 i.le_succ)

/-- A function whose increments on `s` are bounded by those of a function of bounded variation on
`s` has bounded variation on `s`. -/
theorem BoundedVariationOn.of_edist_le (hg : BoundedVariationOn g s)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → edist (f x) (f y) ≤ edist (g x) (g y)) :
    BoundedVariationOn f s :=
  ne_top_of_le_ne_top hg (eVariationOn.le_of_edist_le h)

/-- A function whose increments on `s` are bounded by those of a function of locally bounded
variation on `s` has locally bounded variation on `s`. -/
theorem LocallyBoundedVariationOn.of_edist_le (hg : LocallyBoundedVariationOn g s)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → edist (f x) (f y) ≤ edist (g x) (g y)) :
    LocallyBoundedVariationOn f s :=
  fun a b ha hb ↦ (hg a b ha hb).of_edist_le fun x hx y hy ↦ h x hx.1 y hy.1

end EDist

section RealDomination

variable {α E : Type*} [PseudoMetricSpace E] {f : α → E} {g : α → ℝ}

/-- A function whose increments on `s` are bounded by those of a real function `g`, in the sense
that `dist (f x) (f y) ≤ g y - g x` for `x ≤ y`, has locally bounded variation on `s`. -/
theorem LocallyBoundedVariationOn.of_dist_le_sub [LinearOrder α] {s : Set α}
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → dist (f x) (f y) ≤ g y - g x) :
    LocallyBoundedVariationOn f s := by
  have hg : MonotoneOn g s := fun x hx y hy hxy ↦
    sub_nonneg.1 (dist_nonneg.trans (h x hx y hy hxy))
  refine hg.locallyBoundedVariationOn.of_edist_le fun x hx y hy hxy ↦ ?_
  rw [edist_dist, edist_dist, dist_comm (g x), Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal ((h x hx y hy hxy).trans (le_abs_self _))

/-- A function whose increments are bounded by those of a right-continuous real function `g`, in the
sense that `dist (f x) (f y) ≤ g y - g x` for `x ≤ y`, is right-continuous. -/
theorem IsRightContinuous.of_dist_le_sub [Preorder α] [TopologicalSpace α]
    (hg : IsRightContinuous g) (h : ∀ x y, x ≤ y → dist (f x) (f y) ≤ g y - g x) :
    IsRightContinuous f := by
  intro a
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (g := fun x ↦ g x - g a)
    (.of_forall fun x ↦ dist_nonneg) ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [dist_comm]
    exact h a x (le_of_lt hx)
  · simpa using (hg a).tendsto.sub_const (g a)

end RealDomination
