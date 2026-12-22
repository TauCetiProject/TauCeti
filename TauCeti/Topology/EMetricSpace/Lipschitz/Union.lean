/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Lipschitz functions on a union of two sets

A function that is Lipschitz on two sets `s` and `u` is Lipschitz on `s ∪ u` when the sets share a
point `b` lying between them, that is, with `d(x, b) + d(b, y) ≤ d(x, y)` for `x ∈ s` and `y ∈ u`
(`LipschitzOnWith.union_of_edist_add_edist_le`). On the real line this applies when `b` is the
greatest element of `s` and the least element of `u`
(`LipschitzOnWith.union_of_isGreatest_of_isLeast`), for instance to two adjacent closed intervals.
The file also records that a Lipschitz bound on `s` only depends on the values on `s`
(`LipschitzOnWith.congr`).
-/

public section

open Set
open scoped NNReal

namespace LipschitzOnWith

/-- A function equal on a set to a Lipschitz function is Lipschitz there. -/
protected theorem congr {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {f g : X → Y}
    {K : ℝ≥0} {s : Set X} (h : LipschitzOnWith K f s) (he : EqOn g f s) :
    LipschitzOnWith K g s := fun x hx y hy ↦ by
  rw [he hx, he hy]
  exact h hx hy

/-- A function that is Lipschitz on two sets with a common point `b` lying between them is Lipschitz
on the union, with the larger of the two constants. -/
theorem union_of_edist_add_edist_le {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {f : X → Y} {K L : ℝ≥0} {s u : Set X} {b : X} (hs : LipschitzOnWith K f s)
    (hu : LipschitzOnWith L f u) (hbs : b ∈ s) (hbu : b ∈ u)
    (hb : ∀ x ∈ s, ∀ y ∈ u, edist x b + edist b y ≤ edist x y) :
    LipschitzOnWith (max K L) f (s ∪ u) := by
  replace hs := hs.weaken (le_max_left K L)
  replace hu := hu.weaken (le_max_right K L)
  have key : ∀ x ∈ s, ∀ y ∈ u, edist (f x) (f y) ≤ (max K L : ℝ≥0) * edist x y := fun x hx y hy ↦
    calc edist (f x) (f y) ≤ edist (f x) (f b) + edist (f b) (f y) := edist_triangle _ _ _
      _ ≤ (max K L : ℝ≥0) * edist x b + (max K L : ℝ≥0) * edist b y :=
        add_le_add (hs hx hbs) (hu hbu hy)
      _ ≤ (max K L : ℝ≥0) * edist x y := by
        rw [← mul_add]
        gcongr
        exact hb x hx y hy
  rintro x (hx | hx) y (hy | hy)
  · exact hs hx hy
  · exact key x hx y hy
  · rw [edist_comm, edist_comm x]
    exact key y hy x hx
  · exact hu hx hy

/-- A function that is Lipschitz on two sets of real numbers lying on either side of a common point
is Lipschitz on the union, with the larger of the two constants. -/
theorem union_of_isGreatest_of_isLeast {Y : Type*} [PseudoEMetricSpace Y] {f : ℝ → Y} {K L : ℝ≥0}
    {s u : Set ℝ} {b : ℝ} (hs : LipschitzOnWith K f s) (hu : LipschitzOnWith L f u)
    (hbs : IsGreatest s b) (hbu : IsLeast u b) : LipschitzOnWith (max K L) f (s ∪ u) :=
  hs.union_of_edist_add_edist_le hu hbs.1 hbu.1 fun x hx y hy ↦ by
    have hxb := hbs.2 hx
    have hby := hbu.2 hy
    have hdist : dist x b + dist b y = dist x y := by
      simp only [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hxb), abs_of_nonpos (sub_nonpos.2 hby),
        abs_of_nonpos (sub_nonpos.2 (hxb.trans hby))]
      ring
    rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg, hdist]

end LipschitzOnWith
