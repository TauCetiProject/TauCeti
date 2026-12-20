/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Topology.Semicontinuity.Regularization
import Mathlib.Topology.ContinuousOn

/-!
# Semicontinuous envelopes relative to a set

For `u : X → β` and a set `s ⊆ X`, the *upper semicontinuous envelope* of `u` on `s` is
`u*(x) = limsup_{y → x, y ∈ s} u(y)`, and the *lower semicontinuous envelope* is
`u_*(x) = liminf_{y → x, y ∈ s} u(y)`. On `s`, where `u` is locally bounded above, `u*` is the
least upper semicontinuous function above `u`; dually for `u_*`. They are the semicontinuous
envelopes of viscosity solution theory, where `s` is the domain `Ω` of the equation and `β = ℝ`.

The order `β` is only conditionally complete, so local boundedness of `u` is a hypothesis where it
is needed; the values at points of `s` make the limits automatically cobounded.

## Main definitions

* `TauCeti.upperEnvelope s u`: the upper semicontinuous envelope `x ↦ limsup u (𝓝[s] x)`.
* `TauCeti.lowerEnvelope s u`: the lower semicontinuous envelope `x ↦ liminf u (𝓝[s] x)`.

## Main statements

* `TauCeti.le_upperEnvelope`: `u ≤ u*` on `s`.
* `TauCeti.upperSemicontinuousOn_upperEnvelope`: `u*` is upper semicontinuous on `s`.
* `TauCeti.upperEnvelope_le`: `u* ≤ v` on `s` for every `v` upper semicontinuous on `s` with
  `u ≤ v` on `s`.
* `TauCeti.eqOn_upperEnvelope_iff`: `u* = u` on `s` exactly when `u` is upper semicontinuous on
  `s`.
* `TauCeti.lowerEnvelope_univ`: on the whole space, in a complete linear order, `u_*` is the
  regularization `TauCeti.lscRegularization`.
* The duals `TauCeti.lowerEnvelope_le`, `TauCeti.lowerSemicontinuousOn_lowerEnvelope`,
  `TauCeti.le_lowerEnvelope` and `TauCeti.eqOn_lowerEnvelope_iff`.

## References

* M. G. Crandall, H. Ishii and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*, Bull. Amer. Math. Soc. 27 (1992), §4, (4.1).
* G. Barles, *Solutions de viscosité des équations de Hamilton–Jacobi*, Springer, 1994, §4.1.
-/

public section

namespace TauCeti

open Filter Set
open scoped Topology

variable {X β : Type*} [TopologicalSpace X] [ConditionallyCompleteLinearOrder β]
  {s : Set X} {u v : X → β} {x : X}

/-- The **upper semicontinuous envelope** `u*(x) = limsup_{y → x, y ∈ s} u(y)` of `u` on `s`. It
is meaningful at points of `s` near which `u` is bounded above. -/
@[to_dual /-- The **lower semicontinuous envelope** `u_*(x) = liminf_{y → x, y ∈ s} u(y)` of `u`
on `s`. It is meaningful at points of `s` near which `u` is bounded below. -/]
noncomputable def upperEnvelope (s : Set X) (u : X → β) (x : X) : β :=
  limsup u (𝓝[s] x)

@[to_dual]
theorem upperEnvelope_def (s : Set X) (u : X → β) (x : X) :
    upperEnvelope s u x = limsup u (𝓝[s] x) := (rfl)

/-- At a point of `s`, the value of `u` makes its upper limit cobounded. -/
@[to_dual isCoboundedUnder_ge_nhdsWithin
  /-- At a point of `s`, the value of `u` makes its lower limit cobounded. -/]
private theorem isCoboundedUnder_le_nhdsWithin (hx : x ∈ s) :
    IsCoboundedUnder (· ≤ ·) (𝓝[s] x) u :=
  ⟨u x, fun _ h ↦ h.self_of_nhdsWithin hx⟩

/-- `u ≤ u*` at points of `s` near which `u` is bounded above. -/
@[to_dual lowerEnvelope_le /-- `u_* ≤ u` at points of `s` near which `u` is bounded below. -/]
theorem le_upperEnvelope (hx : x ∈ s) (hb : IsBoundedUnder (· ≤ ·) (𝓝[s] x) u) :
    u x ≤ upperEnvelope s u x :=
  le_limsup_of_frequently_le (fun h ↦ h.self_of_nhdsWithin hx le_rfl) hb

/-- Between `a < c` sit `d > a` and `e < c` such that everything below `d` is at most `e`: a
point strictly between when there is one, and `d = c`, `e = a` otherwise. This replaces density
of the order. -/
@[to_dual exists_lt_lt_forall_gt_imp_ge
  /-- Between `c < a` sit `d < a` and `e > c` such that everything above `d` is at least `e`. -/]
private theorem exists_gt_lt_forall_lt_imp_le {a c : β} (h : a < c) :
    ∃ d e, a < d ∧ e < c ∧ ∀ b, b < d → b ≤ e := by
  by_cases hm : ∃ m, a < m ∧ m < c
  · obtain ⟨m, ham, hmc⟩ := hm
    exact ⟨m, m, ham, hmc, fun _ ↦ le_of_lt⟩
  · exact ⟨c, a, h, h, fun b hb ↦ not_lt.1 fun hab ↦ hm ⟨b, hab, hb⟩⟩

/-- `u*` is at most every function `v` that is upper semicontinuous at `x` within `s` and lies
above `u` on `s`. -/
@[to_dual le_lowerEnvelope_of_lowerSemicontinuousWithinAt
  /-- `u_*` is at least every function `v` that is lower semicontinuous at `x` within `s` and lies
  below `u` on `s`. -/]
theorem upperEnvelope_le_of_upperSemicontinuousWithinAt (hx : x ∈ s)
    (hv : UpperSemicontinuousWithinAt v s x) (huv : ∀ y ∈ s, u y ≤ v y) :
    upperEnvelope s u x ≤ v x := by
  refine le_of_forall_gt fun c hc ↦ ?_
  obtain ⟨d, e, hvd, hec, hde⟩ := exists_gt_lt_forall_lt_imp_le hc
  refine (limsup_le_of_le (isCoboundedUnder_le_nhdsWithin hx) ?_).trans_lt hec
  filter_upwards [hv d hvd, eventually_mem_nhdsWithin] with y hy hys
  exact hde _ ((huv y hys).trans_lt hy)

/-- **Minimality.** `u* ≤ v` on `s` for every `v` that is upper semicontinuous on `s` and lies
above `u` on `s`. -/
@[to_dual le_lowerEnvelope
  /-- **Maximality.** `v ≤ u_*` on `s` for every `v` that is lower semicontinuous on `s` and lies
  below `u` on `s`. -/]
theorem upperEnvelope_le (hv : UpperSemicontinuousOn v s)
    (huv : ∀ y ∈ s, u y ≤ v y) : ∀ x ∈ s, upperEnvelope s u x ≤ v x :=
  fun x hx ↦ upperEnvelope_le_of_upperSemicontinuousWithinAt hx (hv x hx) huv

/-- The upper semicontinuous envelope of a function locally bounded above on `s` is upper
semicontinuous on `s`. -/
@[to_dual
  /-- The lower semicontinuous envelope of a function locally bounded below on `s` is lower
  semicontinuous on `s`. -/]
theorem upperSemicontinuousOn_upperEnvelope (hb : ∀ x ∈ s, IsBoundedUnder (· ≤ ·) (𝓝[s] x) u) :
    UpperSemicontinuousOn (upperEnvelope s u) s := by
  intro x hx c hc
  obtain ⟨d, e, hd, hec, hde⟩ := exists_gt_lt_forall_lt_imp_le hc
  have h := eventually_eventually_nhdsWithin.2 (eventually_lt_of_limsup_lt hd (hb x hx))
  filter_upwards [h, eventually_mem_nhdsWithin] with y hy hys
  exact (limsup_le_of_le (isCoboundedUnder_le_nhdsWithin hys) (hy.mono fun _ ↦ hde _)).trans_lt hec

/-- The upper semicontinuous envelope agrees with `u` on `s` exactly when `u` is upper
semicontinuous on `s`, for `u` locally bounded above on `s`. -/
@[to_dual
  /-- The lower semicontinuous envelope agrees with `u` on `s` exactly when `u` is lower
  semicontinuous on `s`, for `u` locally bounded below on `s`. -/]
theorem eqOn_upperEnvelope_iff (hb : ∀ x ∈ s, IsBoundedUnder (· ≤ ·) (𝓝[s] x) u) :
    EqOn (upperEnvelope s u) u s ↔ UpperSemicontinuousOn u s := by
  refine ⟨fun h x hx c hc ↦ ?_, fun hu x hx ↦ ?_⟩
  · have hc' : upperEnvelope s u x < c := (h hx).trans_lt hc
    filter_upwards [upperSemicontinuousOn_upperEnvelope hb x hx c hc', eventually_mem_nhdsWithin]
      with y hy hys
    exact (h hys).symm.trans_lt hy
  exact le_antisymm (upperEnvelope_le hu (fun _ _ ↦ le_rfl) x hx) (le_upperEnvelope hx (hb x hx))

/-- The upper semicontinuous envelope preserves `u ≤ v` on `s`, at points of `s` near which `v` is
bounded above. -/
@[to_dual
  /-- The lower semicontinuous envelope preserves `v ≤ u` on `s`, at points of `s` near which `v`
  is bounded below. -/]
theorem upperEnvelope_le_upperEnvelope (hx : x ∈ s) (huv : ∀ y ∈ s, u y ≤ v y)
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[s] x) v) : upperEnvelope s u x ≤ upperEnvelope s v x :=
  limsup_le_limsup (eventually_mem_nhdsWithin.mono huv) (isCoboundedUnder_le_nhdsWithin hx) hb

/-- On the whole space and in a complete linear order, the lower semicontinuous envelope is the
lower semicontinuous regularization `TauCeti.lscRegularization`. -/
theorem lowerEnvelope_univ {γ : Type*} [CompleteLinearOrder γ] (u : X → γ) :
    lowerEnvelope univ u = lscRegularization u := by
  ext x
  rw [lowerEnvelope_def, lscRegularization_def, nhdsWithin_univ]

end TauCeti
