/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Topology.Semicontinuity.Regularization
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Data.Real.Supremum
import TauCeti.Order.Filter.Basic

/-!
# Semicontinuous envelopes relative to a set

For `u : X → β` and a set `s ⊆ X`, the *upper semicontinuous envelope* of `u` on `s` is
`u*(x) = limsup_{y → x, y ∈ s} u(y)`, and the *lower semicontinuous envelope* is
`u_*(x) = liminf_{y → x, y ∈ s} u(y)`. On `s`, where `u` is locally bounded above, `u*` is the
least upper semicontinuous function above `u`; dually for `u_*`. They are the semicontinuous
envelopes of viscosity solution theory, where `s` is the domain `Ω` of the equation and `β = ℝ`.

The definitions and basic order comparisons hold in any conditionally complete lattice, and the
semicontinuity results hold in any conditionally complete linear order. Local boundedness of `u` is
a hypothesis where it is needed; the values at points of `s` make the limits automatically
cobounded.

## Main definitions

* `Set.upperEnvelope s u`: the upper semicontinuous envelope `x ↦ limsup u (𝓝[s] x)`.
* `Set.lowerEnvelope s u`: the lower semicontinuous envelope `x ↦ liminf u (𝓝[s] x)`.

## Main statements

* `TauCeti.le_upperEnvelope`: `u ≤ u*` on `s`.
* `TauCeti.upperSemicontinuousOn_upperEnvelope`: `u*` is upper semicontinuous on `s`.
* `UpperSemicontinuousOn.upperEnvelope_le`: `u* ≤ v` on `s` for every `v` upper semicontinuous on
  `s` with `u ≤ v` on `s`.
* `TauCeti.frequently_lt_of_lt_upperEnvelope`: for `c < u*(x)` at `x ∈ s`, frequently near `x`
  within `s`, `c < u`.
* `TauCeti.eqOn_upperEnvelope_iff`: `u* = u` on `s` exactly when `u` is upper semicontinuous on
  `s`.
* `Set.upperEnvelope_neg` and `Set.lowerEnvelope_neg`: for real functions, negation exchanges the
  two envelopes.
* `TauCeti.exists_seq_upperEnvelope_iSup_sub_lt` and its dual
  `TauCeti.exists_seq_lt_lowerEnvelope_iInf_add`: approximate maximizers (minimizers) for the
  envelope of a supremum (infimum) of real functions on a pseudometric space.
* `TauCeti.lowerEnvelope_univ`: on the whole space, in a complete linear order, `u_*` is the
  regularization `TauCeti.lscRegularization`.
* The duals `TauCeti.lowerEnvelope_le`, `TauCeti.lowerSemicontinuousOn_lowerEnvelope`,
  `TauCeti.frequently_lt_of_lowerEnvelope_lt`,
  `LowerSemicontinuousOn.le_lowerEnvelope` and `TauCeti.eqOn_lowerEnvelope_iff`.

## References

* M. G. Crandall, H. Ishii and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*, Bull. Amer. Math. Soc. 27 (1992), §4, (4.1).
* G. Barles, *Solutions de viscosité des équations de Hamilton–Jacobi*, Springer, 1994, §4.1.
-/

public section

open Filter Set
open scoped Topology

section ConditionallyCompleteLattice

variable {X β : Type*} [TopologicalSpace X] [ConditionallyCompleteLattice β]
  {s : Set X} {u v : X → β} {x : X}

/-- The **upper semicontinuous envelope** `u*(x) = limsup_{y → x, y ∈ s} u(y)` of `u` on `s`. It
is meaningful at points of `s` near which `u` is bounded above. -/
@[to_dual /-- The **lower semicontinuous envelope** `u_*(x) = liminf_{y → x, y ∈ s} u(y)` of `u`
on `s`. It is meaningful at points of `s` near which `u` is bounded below. -/]
noncomputable def Set.upperEnvelope (s : Set X) (u : X → β) (x : X) : β :=
  limsup u (𝓝[s] x)

@[to_dual]
theorem Set.upperEnvelope_def (s : Set X) (u : X → β) (x : X) :
    s.upperEnvelope u x = limsup u (𝓝[s] x) := (rfl)

namespace TauCeti

/-- `u ≤ u*` at points of `s` near which `u` is bounded above. -/
@[to_dual lowerEnvelope_le /-- `u_* ≤ u` at points of `s` near which `u` is bounded below. -/]
theorem le_upperEnvelope (hx : x ∈ s) (hb : IsBoundedUnder (· ≤ ·) (𝓝[s] x) u) :
    u x ≤ s.upperEnvelope u x :=
  le_limsup_of_frequently_le (fun h ↦ h.self_of_nhdsWithin hx le_rfl) hb

/-- At `x ∈ s`, `u*(x) ≤ v*(x)` whenever `u ≤ v` eventually near `x` within `s` and `v` is bounded
above near `x` within `s`. -/
@[to_dual
  /-- At `x ∈ s`, `v_*(x) ≤ u_*(x)` whenever `v ≤ u` eventually near `x` within `s` and `v` is
  bounded below near `x` within `s`. -/]
theorem upperEnvelope_le_upperEnvelope (hx : x ∈ s) (huv : u ≤ᶠ[𝓝[s] x] v)
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[s] x) v) : s.upperEnvelope u x ≤ s.upperEnvelope v x :=
  limsup_le_limsup huv (isCoboundedUnder_of_pure_le (pure_le_nhdsWithin hx)) hb

end TauCeti

end ConditionallyCompleteLattice

section ConditionallyCompleteLinearOrder

variable {X β : Type*} [TopologicalSpace X] [ConditionallyCompleteLinearOrder β]
  {s : Set X} {u v : X → β} {x : X}

namespace TauCeti

/-- At `x ∈ s`, `u*(x) ≤ v(x)` for every function `v` that is upper semicontinuous at `x` within
`s` and satisfies `u ≤ v` eventually near `x` within `s`. -/
@[to_dual le_lowerEnvelope_of_lowerSemicontinuousWithinAt
  /-- At `x ∈ s`, `v(x) ≤ u_*(x)` for every function `v` that is lower semicontinuous at `x` within
  `s` and satisfies `v ≤ u` eventually near `x` within `s`. -/]
theorem upperEnvelope_le_of_upperSemicontinuousWithinAt (hx : x ∈ s)
    (hv : UpperSemicontinuousWithinAt v s x) (huv : u ≤ᶠ[𝓝[s] x] v) :
    s.upperEnvelope u x ≤ v x := by
  refine le_of_forall_gt fun c hc ↦ ?_
  obtain ⟨d, hvd, e, hec, hsep⟩ := hc.exists_disjoint_Iio_Ioi
  refine (limsup_le_of_le (isCoboundedUnder_of_pure_le (pure_le_nhdsWithin hx)) ?_).trans_lt hec
  filter_upwards [hv d hvd, huv] with y hy hyuv
  exact le_of_forall_gt (hsep _ (hyuv.trans_lt hy))

end TauCeti

/-- **Minimality.** `u* ≤ v` on `s` for every `v` that is upper semicontinuous on `s` and lies
above `u` on `s`. -/
@[to_dual LowerSemicontinuousOn.le_lowerEnvelope
  /-- **Maximality.** `v ≤ u_*` on `s` for every `v` that is lower semicontinuous on `s` and lies
  below `u` on `s`. -/]
theorem UpperSemicontinuousOn.upperEnvelope_le (hv : UpperSemicontinuousOn v s)
    (huv : ∀ y ∈ s, u y ≤ v y) : ∀ x ∈ s, s.upperEnvelope u x ≤ v x :=
  fun x hx ↦ TauCeti.upperEnvelope_le_of_upperSemicontinuousWithinAt hx (hv x hx)
    (eventually_mem_nhdsWithin.mono huv)

namespace TauCeti

/-- At `x ∈ s`, for every `c < u*(x)`, frequently near `x` within `s`, `c < u y`. -/
@[to_dual frequently_lt_of_lowerEnvelope_lt
  /-- At `x ∈ s`, for every `c > u_*(x)`, frequently near `x` within `s`, `u y < c`. -/]
theorem frequently_lt_of_lt_upperEnvelope {c : β} (hx : x ∈ s) (hc : c < s.upperEnvelope u x) :
    ∃ᶠ y in 𝓝[s] x, c < u y :=
  frequently_lt_of_lt_limsup (isCoboundedUnder_of_pure_le (pure_le_nhdsWithin hx)) hc

/-- The upper semicontinuous envelope of a function locally bounded above on `s` is upper
semicontinuous on `s`. -/
@[to_dual
  /-- The lower semicontinuous envelope of a function locally bounded below on `s` is lower
  semicontinuous on `s`. -/]
theorem upperSemicontinuousOn_upperEnvelope (hb : ∀ x ∈ s, IsBoundedUnder (· ≤ ·) (𝓝[s] x) u) :
    UpperSemicontinuousOn (s.upperEnvelope u) s := by
  intro x hx c hc
  obtain ⟨d, hd, e, hec, hsep⟩ := hc.exists_disjoint_Iio_Ioi
  have h := eventually_eventually_nhdsWithin.2 (eventually_lt_of_limsup_lt hd (hb x hx))
  filter_upwards [h, eventually_mem_nhdsWithin] with y hy hys
  exact (limsup_le_of_le (isCoboundedUnder_of_pure_le (pure_le_nhdsWithin hys))
    (hy.mono fun _ hb' ↦ le_of_forall_gt (hsep _ hb'))).trans_lt hec

/-- The upper semicontinuous envelope agrees with `u` on `s` exactly when `u` is upper
semicontinuous on `s`, for `u` locally bounded above on `s`. -/
@[to_dual (attr := simp)
  /-- The lower semicontinuous envelope agrees with `u` on `s` exactly when `u` is lower
  semicontinuous on `s`, for `u` locally bounded below on `s`. -/]
theorem eqOn_upperEnvelope_iff (hb : ∀ x ∈ s, IsBoundedUnder (· ≤ ·) (𝓝[s] x) u) :
    EqOn (s.upperEnvelope u) u s ↔ UpperSemicontinuousOn u s := by
  refine ⟨fun h x hx ↦ UpperSemicontinuousWithinAt.congr_of_eventuallyEq
    (upperSemicontinuousOn_upperEnvelope hb x hx) hx h.eventuallyEq_nhdsWithin, fun hu x hx ↦ ?_⟩
  exact le_antisymm (hu.upperEnvelope_le (fun _ _ ↦ le_rfl) x hx) (le_upperEnvelope hx (hb x hx))

end TauCeti

end ConditionallyCompleteLinearOrder

section Real

variable {X : Type*} [TopologicalSpace X]

/-- For real functions, the upper semicontinuous envelope of `-u` is minus the lower semicontinuous
envelope of `u`, with no boundedness assumption. -/
@[simp]
theorem Set.upperEnvelope_neg (s : Set X) (u : X → ℝ) :
    s.upperEnvelope (-u) = -s.lowerEnvelope u := by
  ext x
  rw [Pi.neg_apply, Set.upperEnvelope_def, Set.lowerEnvelope_def, Real.limsup_neg]

/-- For real functions, the lower semicontinuous envelope of `-u` is minus the upper semicontinuous
envelope of `u`, with no boundedness assumption. -/
@[simp]
theorem Set.lowerEnvelope_neg (s : Set X) (u : X → ℝ) :
    s.lowerEnvelope (-u) = -s.upperEnvelope u := by
  ext x
  rw [Pi.neg_apply, Set.upperEnvelope_def, Set.lowerEnvelope_def, Real.liminf_neg]

namespace TauCeti

variable {Y : Type*} [PseudoMetricSpace Y] {ι : Sort*} [Nonempty ι] {s : Set Y} {v : ι → Y → ℝ}
  {x : Y}

/-- **Approximate maximizers** for the upper semicontinuous envelope `u` on `s` of a supremum
`y ↦ sup_i vᵢ(y)`: at `x ∈ s` there are points `zₙ → x` of `s` and indices `iₙ` such that, for
every `ε > 0`, eventually `u(x) - ε < vᵢₙ(zₙ)`. -/
theorem exists_seq_upperEnvelope_iSup_sub_lt (hx : x ∈ s) :
    ∃ z : ℕ → Y, ∃ i : ℕ → ι, Tendsto z atTop (𝓝[s] x) ∧ ∀ ε > 0, ∀ᶠ n in atTop,
      s.upperEnvelope (fun y ↦ ⨆ i, v i y) x - ε < v (i n) (z n) := by
  have h (n : ℕ) : ∃ z i, z ∈ s ∩ Metric.ball x (1 / ((n : ℝ) + 1)) ∧
      s.upperEnvelope (fun y ↦ ⨆ i, v i y) x - 1 / ((n : ℝ) + 1) < v i z := by
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    obtain ⟨z, hz, hzx⟩ := ((frequently_lt_of_lt_upperEnvelope hx (sub_lt_self _ hn)).and_eventually
      (inter_mem_nhdsWithin s (Metric.ball_mem_nhds x hn))).exists
    obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup (f := fun i ↦ v i z) hz
    exact ⟨z, i, hzx, hi⟩
  choose z i hzx hzi using h
  refine ⟨z, i, tendsto_nhdsWithin_iff.2 ⟨tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero
    (fun _ ↦ dist_nonneg) (fun n ↦ (hzx n).2.le) tendsto_one_div_add_atTop_nhds_zero_nat,
    .of_forall fun n ↦ (hzx n).1⟩, fun ε hε ↦ ?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn
  linarith [hzi n]

/-- **Approximate minimizers** for the lower semicontinuous envelope `u` on `s` of an infimum
`y ↦ inf_i vᵢ(y)`: at `x ∈ s` there are points `zₙ → x` of `s` and indices `iₙ` such that, for
every `ε > 0`, eventually `vᵢₙ(zₙ) < u(x) + ε`. -/
theorem exists_seq_lt_lowerEnvelope_iInf_add (hx : x ∈ s) :
    ∃ z : ℕ → Y, ∃ i : ℕ → ι, Tendsto z atTop (𝓝[s] x) ∧ ∀ ε > 0, ∀ᶠ n in atTop,
      v (i n) (z n) < s.lowerEnvelope (fun y ↦ ⨅ i, v i y) x + ε := by
  have h (n : ℕ) : ∃ z i, z ∈ s ∩ Metric.ball x (1 / ((n : ℝ) + 1)) ∧
      v i z < s.lowerEnvelope (fun y ↦ ⨅ i, v i y) x + 1 / ((n : ℝ) + 1) := by
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    obtain ⟨z, hz, hzx⟩ := ((frequently_lt_of_lowerEnvelope_lt hx
      (lt_add_of_pos_right _ hn)).and_eventually
      (inter_mem_nhdsWithin s (Metric.ball_mem_nhds x hn))).exists
    obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt (f := fun i ↦ v i z) hz
    exact ⟨z, i, hzx, hi⟩
  choose z i hzx hzi using h
  refine ⟨z, i, tendsto_nhdsWithin_iff.2 ⟨tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero
    (fun _ ↦ dist_nonneg) (fun n ↦ (hzx n).2.le) tendsto_one_div_add_atTop_nhds_zero_nat,
    .of_forall fun n ↦ (hzx n).1⟩, fun ε hε ↦ ?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn
  linarith [hzi n]

end TauCeti

end Real

namespace TauCeti

/-- On the whole space and in a complete linear order, the lower semicontinuous envelope is the
lower semicontinuous regularization `TauCeti.lscRegularization`. -/
@[simp]
theorem lowerEnvelope_univ {X γ : Type*} [TopologicalSpace X] [CompleteLinearOrder γ]
    (u : X → γ) : (univ : Set X).lowerEnvelope u = lscRegularization u := by
  ext x
  rw [Set.lowerEnvelope_def, lscRegularization_def, nhdsWithin_univ]

end TauCeti
