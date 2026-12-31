/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval
import TauCeti.Topology.Connected.OrderTopology
import TauCeti.Topology.Instances.Real.Characterization

/-!
# Recognising the unit interval by its non-cut points

A point `x` of a connected space is a *cut point* if `{x}ᶜ` is not preconnected, and a *non-cut
point* if it is. The unit interval has exactly two non-cut points, its ends. This file proves the
converse for separable compact connected T₁ spaces: if `a ≠ b` and such a space has no non-cut
points other than `a` and `b`, then it is homeomorphic to the unit interval, by a homeomorphism that
sends `a` to `0` and `b` to `1`. In particular the space is Hausdorff and metrizable, which is not
assumed.

That `a` and `b` are themselves non-cut points is not assumed either: a compact connected space with
more than one point has at least two non-cut points
(`TauCeti.exists_ne_isPreconnected_compl_singleton`).

No hypothesis can be dropped.

* *Separable*: the square `[0, 1] × [0, 1]` with the topology of the lexicographic order is a
  compact connected Hausdorff space whose only non-cut points are its least and its greatest
  element, but it is not separable.
* *Compact*: `ℝ` has no non-cut points.
* *Connected*: take the discrete space with the two points `a` and `b`.
* *T₁*: on `{0, 1, 2}` let the open sets be the whole space and the sets that do not contain `1`.
  This space is compact and connected and its non-cut points are `0` and `2`.
* *Distinct points*: a one-point space has no non-cut points other than `a = b`.

## Main result

* `Ne.exists_homeomorph_unitInterval_of_forall_isPreconnected_compl_singleton`: a separable compact
  preconnected T₁ space without non-cut points other than two distinct points `a` and `b` has a
  homeomorphism onto the unit interval that sends `a` to `0` and `b` to `1`.

## References

* J. G. Hocking and G. S. Young, *Topology*, Addison-Wesley, 1961. Theorem 2-27.
* S. B. Nadler, *Continuum Theory: An Introduction*, Dekker, 1992. 6.17.
* S. Willard, *General Topology*, Addison-Wesley, 1970. Theorem 28.13.

These books state the theorem for metric spaces.
-/

public section

open TopologicalSpace

variable {X : Type*} [TopologicalSpace X] {a b : X}

/-- **The arc theorem.** If a separable compact preconnected T₁ space has no non-cut points other
than two distinct points `a` and `b`, then there is a homeomorphism from it onto the unit interval
that sends `a` to `0` and `b` to `1`. -/
theorem Ne.exists_homeomorph_unitInterval_of_forall_isPreconnected_compl_singleton
    [CompactSpace X] [PreconnectedSpace X] [T1Space X] [SeparableSpace X] (hab : a ≠ b)
    (h : ∀ x : X, IsPreconnected {x}ᶜ → x = a ∨ x = b) :
    ∃ e : X ≃ₜ unitInterval, e a = 0 ∧ e b = 1 := by
  obtain ⟨_, _, ha, hb⟩ :=
    TauCeti.exists_linearOrder_orderTopology_of_forall_isPreconnected_compl_singleton h
  have := nontrivial_of_ne a b hab
  obtain ⟨e⟩ := TauCeti.nonempty_orderIso_unitInterval_of_compactSpace (α := X)
  exact ⟨e.toHomeomorph, e.map_bot' ha fun _ ↦ bot_le, e.map_top' hb fun _ ↦ le_top⟩
