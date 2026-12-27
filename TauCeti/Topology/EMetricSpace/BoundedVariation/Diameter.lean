/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.EMetricSpace.Diam

/-!
# Diameter and variation of a closed path

For a map with equal endpoint values, the variation pays for the distance between any two
values twice, once between the two parameters and once via the endpoints. Applied to a
real-valued projection, this bounds twice the width of the trace by the projected variation.
-/

public section

open Metric Set

namespace TauCeti

/-- The variation of a map on a closed interval with equal endpoint values is at least twice
the diameter of its image. No regularity or finiteness assumption is needed. -/
theorem two_mul_ediam_image_Icc_le_eVariationOn {α X : Type*} [LinearOrder α]
    [TopologicalSpace X] [WeakPseudoEMetricSpace X] {f : α → X} {a b : α} (h : f a = f b) :
    2 * ediam (f '' Icc a b) ≤ eVariationOn f (Icc a b) := by
  simp only [ediam, ENNReal.mul_iSup, iSup_le_iff, forall_mem_image]
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · rw [edist_comm]
    exact this hy hx (le_of_not_ge hxy)
  have hsplit {r s t : α} (hrs : r ≤ s) (hst : s ≤ t) :
      eVariationOn f (Icc r s) + eVariationOn f (Icc s t) = eVariationOn f (Icc r t) := by
    simpa only [univ_inter] using eVariationOn.Icc_add_Icc f hrs hst (mem_univ s)
  have hend {r s : α} (hrs : r ≤ s) : edist (f r) (f s) ≤ eVariationOn f (Icc r s) :=
    eVariationOn.edist_le f (left_mem_Icc.mpr hrs) (right_mem_Icc.mpr hrs)
  have hout : edist (f x) (f y) ≤ edist (f a) (f x) + edist (f y) (f b) := by
    rw [h, edist_comm (f b) (f x), edist_comm (f y) (f b)]
    exact edist_triangle _ _ _
  rw [two_mul, ← hsplit hx.1 hx.2, ← hsplit hxy hy.2, ← add_assoc, add_right_comm]
  exact add_le_add (hout.trans (add_le_add (hend hx.1) (hend hy.2))) (hend hxy)

end TauCeti
