/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Topology.Algebra.Group.ContinuousInv
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Order.Rolle
import TauCeti.Order.Interval.Set.OrdConnected
import TauCeti.Topology.Algebra.Order.Group

/-!
# Intervals in order topologies

An unordered closed interval is a neighbourhood of each of its points other than its endpoints.
A point of a closed interval at which a property fails, while it holds at both endpoints, is an
interior point; at an interior point, continuity on the closed interval and properties holding on
it hold nearby.
The inclusions `Ioc a b → Icc a b` and `Ioo a b → Ioc a b` are open embeddings when the relevant
open ray is open.
The frontier of a closed or half-open interval avoids every set that misses both endpoints.
In `ℝ`, an interval with endpoints near a point lies in the ball about that point, and the
interval from a point of an order-connected set to a nearby point of that set stays in the ball
about the first point.
Two points of an order-connected set lie in a closed interval inside the set that is a
neighbourhood of the second point within the set, and an order-connected set is a neighbourhood of
every point strictly between two of its points.
Each point of the open interval between two endpoints that avoids a closed set lies in an open
interval `Ioo c d` avoiding that set, with `Icc c d` contained in the original closed interval.
A nonempty compact subset of an open interval lies in the interior of a smaller closed interval.
An open set containing a closed interval contains an open interval around it.
Every closed unbounded order-connected set in a conditionally complete linear order is
a left half-line, a right half-line, or the whole space.

A continuous function on a half-infinite interval, above `v`, tending to `v` at infinity and to `+∞`
at the finite endpoint, has image `Ioi v`.
The image of a half-infinite interval under a continuous strictly monotone map is determined
by its value at the finite endpoint and its limit at infinity.  The endpoint at infinity is omitted
when the limit is finite.
A continuous strictly increasing function on a compact interval has a continuous inverse on
its range, extended to the whole codomain by clamping.
A function continuous on every closed interval `[a, b]` with `b ≥ a` is continuous on `[a, ∞)`, and
one continuous on `[a, b]` for all `a < b` in a set `s` is continuous on `s`.
A path that starts in an open set and leaves it has a first exit time, and a path that ends in a
closed set has a last entry time.
A function continuous on `[a, b]` and strictly monotone or antitone on `(a, b)` is so on `[a, b]`.

## Main results

* `ContinuousOn.piecewise_Iic` — paste continuous maps across a closed cut on any set.
* `ContinuousOn.piecewise_Iic_Icc` — the adjacent-interval version, with a conditional join.

* `TauCeti.uIcc_mem_nhds_of_ne` — `uIcc a b` is a neighbourhood of each of its points other than
  `a` and `b`.
* `TauCeti.Icc_eventuallyEq_Ici`, `TauCeti.Icc_eventuallyEq_Iic` — `Icc a b` eventually agrees
  with `Ici a` around any `t < b`, and dually with `Iic b` around any `a < t`.
* `TauCeti.mem_Ioo_of_mem_Icc_of_not` — a point of `[a, b]` at which a property holding at `a`
  and `b` fails lies in `(a, b)`.
* `TauCeti.isOpenEmbedding_inclusion_Ioc_Icc`, `TauCeti.isOpenEmbedding_inclusion_Ioo_Ioc` — the
  inclusions `Ioc a b → Icc a b` and `Ioo a b → Ioc a b` are open embeddings when `Ioi a`,
  respectively `Iio b`, is open.
* `ContinuousOn.eventually_continuousAt_and_eventually_of_mem_Ioo` — near a point of `(a, b)`, a
  function continuous on `[a, b]` is continuous and a property holding on `[a, b]` holds.
* `TauCeti.disjoint_frontier_Icc`, `TauCeti.disjoint_frontier_Ioc` — the frontier of `[a, b]` or
  `(a, b]` avoids a set containing neither `a` nor `b`.
* `Real.Icc_subset_ball` — in `ℝ`, an interval whose endpoints lie within `ε` of `x` is
  contained in `ball x ε`.
* `Set.OrdConnected.uIcc_subset_ball_inter` — in `ℝ`, the interval between a point `x` of an
  order-connected set `s` and a point of `ball x ε ∩ s` lies in `ball x ε ∩ s`.
* `TauCeti.exists_mem_exists_mem_Icc_mem_nhdsWithin` — for points `a` and `b` of any set `I`, a
  closed interval with endpoints in `I` contains both and is a neighbourhood of `b` within `I`.
* `Set.OrdConnected.exists_Icc_mem_nhdsWithin` — for points `a` and `b` of an order-connected
  set `I`, a closed interval in `I` contains both and is a neighbourhood of `b` within `I`.
* `Set.OrdConnected.mem_nhds` — an order-connected set is a neighbourhood of every point strictly
  between two of its points.
* `Set.OrdConnected.isLocallyClosed` — an order-connected set in a linear order with closed rays
  is locally closed.
* `Set.OrdConnected.finite_sdiff_interior` — in a linear order with closed rays, an
  order-connected set has only finitely many points outside its interior.
* `TauCeti.continuousOn_Ici_of_forall_Icc` — continuity on `Ici a` from continuity on `Icc a b`
  for every `b ≥ a`.
* `TauCeti.continuousOn_of_forall_Icc` — continuity on `s` from continuity on `Icc a b` for all
  `a < b` in `s`.
* `TauCeti.exists_Icc_subset_uIcc_disjoint` — a point of the open interval between `a` and `b`
  outside a closed set `s` lies in an open interval `Ioo c d` disjoint from `s`, with
  `Icc c d ⊆ [[a, b]]`.
* `IsClosed.exists_Ioo_disjoint_and_lt_iff` — a point outside a closed set `s` lies in an open
  interval `Ioo a b` disjoint from `s` on which every element lies on the same side of every
  element of `s` as `x₀`.
* `TauCeti.exists_Icc_mem_subset_of_mem_nhdsWithin_Icc` — every neighbourhood of `t₀ ∈ [u, v]`
  (`u < v`) within `[u, v]` contains a nondegenerate closed subinterval `[p, q] ⊆ [u, v]` that is
  itself a neighbourhood of `t₀` within `[u, v]`.
* `Filter.Tendsto.eventually_Icc_mem_nhdsWithin_Icc_right` and
  `Filter.Tendsto.eventually_Icc_mem_nhdsWithin_Icc_left` — varying an endpoint of a closed
  interval gives eventual relative neighborhoods away from that endpoint.
* `TauCeti.tendsto_sub_nhdsGT_nhdsWithin_Icc` — the curve `δ ↦ b - δ` tends to `b` within `[a, b]`
  as `δ → 0⁺`.
* `TauCeti.tendsto_const_add_nhdsGT_nhdsWithin_Icc` — the curve `δ ↦ a + δ` tends to `a` within
  `[a, b]` as `δ → 0⁺`.
* `TauCeti.continuous_neg_Ioo` — negation maps the symmetric open interval `(-a, a)` continuously
  to itself.
* `TauCeti.homeomorphNegIoo`: negation as a homeomorphism of the symmetric open interval
  `(-a, a)`.
* `TauCeti.neg_preimage_Ioo_neg_neg`, `TauCeti.Ioo_neg_neg_subset_closure_range_neg` — `-c` takes
  values in `(-b, -a)` where `c` takes values in `(a, b)`, and its values are dense there when
  those of `c` are dense in `(a, b)`.
* `IsCompact.exists_Icc_between` — a nonempty compact subset of `Ioo a b` lies in the interior of
  a closed interval contained in `Ioo a b`.
* `IsOpen.exists_Ioo_subset_of_uIcc_subset` — an open set containing `[[a, b]]` contains an open
  interval around it.
* `IsOpen.exists_Ioo_subset_of_isLUB` — an open order-connected set contains an open interval
  around each of its points with right endpoint its least upper bound.
  `IsOpen.exists_Ioo_subset_of_isGLB` is the version with left endpoint its greatest lower bound.
* `Set.OrdConnected.eq_Ici_or_eq_Iic_or_eq_univ` — classification of closed unbounded
  order-connected sets.
* `Set.OrdConnected.injOn_of_forall_lt_or_lt` — a continuous function on an interval which at
  each point increases strictly across it or decreases strictly across it is injective.
* `ContinuousOn.apply_ne_apply_of_injOn_Ico` — a continuous function injective on `[a, b)` takes
  different values at `a` and `b`.
* `ContinuousOn.strictMonoOn_Icc_of_strictMonoOn_Ioo`,
  `ContinuousOn.strictAntiOn_Icc_of_strictAntiOn_Ioo` — a function continuous on `[a, b]` and
  strictly monotone (antitone) on `(a, b)` is strictly monotone (antitone) on `[a, b]`.
* `ContinuousOn.image_Ici_of_strictMonoOn_of_tendsto` — a continuous strictly increasing map on
  `Ici p` with a finite limit at `+∞` maps that interval to the half-open interval between its
  endpoint value and its limit.
* `ContinuousOn.image_Ioi_eq_Ioi_of_tendsto`, `ContinuousOn.image_Iio_eq_Ioi_of_tendsto` — a
  continuous function on a half-infinite interval that stays above `v`, tends to `v` at infinity
  and to `+∞` at the finite endpoint has image `Ioi v`.
* `TauCeti.exists_continuous_projIcc_inverse` — a continuous strictly increasing function on
  `[a, b]` has a continuous inverse on its range, clamped to be constant outside it.
* `IsOpen.exists_first_exit` — a path continuous on `[a, b]` that starts in an open set and leaves
  it has a first exit time.
* `IsClosed.exists_last_entry` — a path continuous on `[a, b]` that ends in a closed set has a last
  entry time.
-/

public section

open Filter Set Topology

/-- Paste two continuous maps across a closed cut. Agreement at the cut is needed only when
that point belongs to the set on which continuity is asserted. -/
theorem ContinuousOn.piecewise_Iic {α X : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [TopologicalSpace X] {s : Set α} {b : α} {l₁ l₂ : α → X}
    [∀ t, Decidable (t ∈ Iic b)] (h₁ : ContinuousOn l₁ (s ∩ Iic b))
    (h₂ : ContinuousOn l₂ (s ∩ Ici b)) (hjoin : b ∈ s → l₁ b = l₂ b) :
    ContinuousOn ((Iic b).piecewise l₁ l₂) s := by
  have hclosure : closure (Iic b)ᶜ ⊆ Ici b := by
    rw [compl_Iic]
    exact closure_minimal Ioi_subset_Ici_self isClosed_Ici
  apply ContinuousOn.piecewise
  · intro t ht
    have : t = b := frontier_Iic_subset b ht.2
    subst t
    exact hjoin ht.1
  · exact h₁.mono fun _ ht ↦ ⟨ht.1, isClosed_Iic.closure_subset ht.2⟩
  · exact h₂.mono fun _ ht ↦ ⟨ht.1, hclosure ht.2⟩

/-- Two maps continuous on adjacent closed intervals have a continuous pasting on the combined
interval. They need agree at the cut only when it lies in that combined interval; no ordering
of the three endpoints or separation assumption on the codomain is required. -/
theorem ContinuousOn.piecewise_Iic_Icc {α X : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [TopologicalSpace X] {a b d : α} {l₁ l₂ : α → X}
    [∀ t, Decidable (t ∈ Iic b)] (h₁ : ContinuousOn l₁ (Icc a b))
    (h₂ : ContinuousOn l₂ (Icc b d)) (hjoin : b ∈ Icc a d → l₁ b = l₂ b) :
    ContinuousOn ((Iic b).piecewise l₁ l₂) (Icc a d) :=
  ContinuousOn.piecewise_Iic (s := Icc a d)
    (h₁.mono fun _ ht ↦ ⟨ht.1.1, ht.2⟩)
    (h₂.mono fun _ ht ↦ ⟨ht.2, ht.1.2⟩) hjoin

namespace TauCeti

/-- **Functions strictly monotone at each point of an interval are injective.** A function `h`,
continuous on an order-connected set `I` of a densely ordered conditionally complete linear order,
which at each point `t` of `I` increases strictly across `t` or decreases strictly across `t`, is
injective on `I`: two points with the same value would leave a strict local extremum strictly
between them. -/
theorem _root_.Set.OrdConnected.injOn_of_forall_lt_or_lt {α β : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]
    [LinearOrder β] [TopologicalSpace β] [OrderTopology β] {h : α → β} {I : Set α}
    (hI : I.OrdConnected) (hc : ContinuousOn h I)
    (hloc : ∀ t ∈ I, ((∀ᶠ s in 𝓝[<] t, h s < h t) ∧ ∀ᶠ s in 𝓝[>] t, h t < h s) ∨
      ((∀ᶠ s in 𝓝[<] t, h t < h s) ∧ ∀ᶠ s in 𝓝[>] t, h s < h t)) :
    InjOn h I := by
  intro a ha b hb hab
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hb ha hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hsub : Icc a b ⊆ I := hI.out ha hb
  -- No point strictly between `a` and `b` is an extremum of `h` on `[a, b]`.
  have hmax : ∀ t ∈ Ioo a b, ¬IsMaxOn h (Icc a b) t := by
    intro t ht hmax
    have := nhdsGT_neBot_of_exists_gt ⟨b, ht.2⟩
    have := nhdsLT_neBot_of_exists_lt ⟨a, ht.1⟩
    rcases hloc t (hsub (Ioo_subset_Icc_self ht)) with ⟨-, hr⟩ | ⟨hl, -⟩
    · obtain ⟨s, hs, hsI⟩ := (hr.and (Ioo_mem_nhdsGT ht.2)).exists
      exact (isMaxOn_iff.1 hmax s ⟨(ht.1.trans hsI.1).le, hsI.2.le⟩).not_gt hs
    · obtain ⟨s, hs, hsI⟩ := (hl.and (Ioo_mem_nhdsLT ht.1)).exists
      exact (isMaxOn_iff.1 hmax s ⟨hsI.1.le, (hsI.2.trans ht.2).le⟩).not_gt hs
  have hmin : ∀ t ∈ Ioo a b, ¬IsMinOn h (Icc a b) t := by
    intro t ht hmin
    have := nhdsGT_neBot_of_exists_gt ⟨b, ht.2⟩
    have := nhdsLT_neBot_of_exists_lt ⟨a, ht.1⟩
    rcases hloc t (hsub (Ioo_subset_Icc_self ht)) with ⟨hl, -⟩ | ⟨-, hr⟩
    · obtain ⟨s, hs, hsI⟩ := (hl.and (Ioo_mem_nhdsLT ht.1)).exists
      exact (isMinOn_iff.1 hmin s ⟨hsI.1.le, (hsI.2.trans ht.2).le⟩).not_gt hs
    · obtain ⟨s, hs, hsI⟩ := (hr.and (Ioo_mem_nhdsGT ht.2)).exists
      exact (isMinOn_iff.1 hmin s ⟨(ht.1.trans hsI.1).le, hsI.2.le⟩).not_gt hs
  -- But by Rolle's theorem `h` has an extremum on `[a, b]` strictly between `a` and `b`.
  obtain ⟨t, ht, hext⟩ := exists_Ioo_extr_on_Icc hlt (hc.mono hsub) hab
  exact hext.elim (hmin t ht) (hmax t ht)

/-- Below the upper endpoint `b`, the closed interval `Icc a b` eventually agrees with the ray
`Ici a` around `t`. -/
@[to_dual (reorder := a b)
  /-- Above the lower endpoint `a`, the closed interval `Icc a b` eventually agrees with the ray
  `Iic b` around `t`. -/]
theorem Icc_eventuallyEq_Ici {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [ClosedIciTopology α] {a b t : α} (ht : t < b) :
    Icc a b =ᶠ[𝓝 t] Ici a := by
  rw [eventuallyEqSet_iff]
  filter_upwards [Iio_mem_nhds ht] with x hx
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx.le⟩⟩

/-- An unordered closed interval `uIcc a b` is a neighbourhood of each of its points other than
its endpoints `a` and `b`. -/
theorem uIcc_mem_nhds_of_ne {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderClosedTopology α] {a b t : α} (ht : t ∈ uIcc a b) (ha : t ≠ a) (hb : t ≠ b) :
    uIcc a b ∈ 𝓝 t := by
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at ht ⊢
    exact Icc_mem_nhds (lt_of_le_of_ne ht.1 ha.symm) (lt_of_le_of_ne ht.2 hb)
  · rw [uIcc_of_ge hab] at ht ⊢
    exact Icc_mem_nhds (lt_of_le_of_ne ht.1 hb.symm) (lt_of_le_of_ne ht.2 ha)

/-- A point of `[a, b]` at which a property fails, while it holds at both endpoints, lies in
`(a, b)`. -/
theorem mem_Ioo_of_mem_Icc_of_not {α : Type*} [PartialOrder α] (p : α → Prop) {a b t : α}
    (ha : p a) (hb : p b) (ht : t ∈ Icc a b) (hpt : ¬p t) : t ∈ Ioo a b :=
  ⟨lt_of_le_of_ne ht.1 fun h ↦ hpt (h ▸ ha), lt_of_le_of_ne ht.2 fun h ↦ hpt (h ▸ hb)⟩

/-- The canonical inclusion `Ioc a b → Icc a b` is an open embedding whenever `Set.Ioi a` is
open. -/
theorem isOpenEmbedding_inclusion_Ioc_Icc {α : Type*} [TopologicalSpace α] [Preorder α]
    {a b : α} (ha : IsOpen (Ioi a)) :
    IsOpenEmbedding (Set.inclusion (Ioc_subset_Icc_self : Ioc a b ⊆ Icc a b)) :=
  Topology.IsOpenEmbedding.inclusion Ioc_subset_Icc_self <| by
    convert ha.preimage continuous_subtypeVal using 1
    ext x
    simp [x.property.2]

/-- The canonical inclusion `Ioo a b → Ioc a b` is an open embedding whenever `Set.Iio b` is
open. -/
theorem isOpenEmbedding_inclusion_Ioo_Ioc {α : Type*} [TopologicalSpace α] [Preorder α]
    {a b : α} (hb : IsOpen (Iio b)) :
    IsOpenEmbedding (Set.inclusion (Ioo_subset_Ioc_self : Ioo a b ⊆ Ioc a b)) :=
  Topology.IsOpenEmbedding.inclusion Ioo_subset_Ioc_self <| by
    convert hb.preimage continuous_subtypeVal using 1
    ext x
    simp [x.property.1]

/-- At a point `t₀` of `(a, b)`, a function continuous on `[a, b]` is continuous at every point
near `t₀`, and a property holding on `[a, b]` holds at every point near `t₀`. -/
theorem _root_.ContinuousOn.eventually_continuousAt_and_eventually_of_mem_Ioo {α X : Type*}
    [TopologicalSpace α] [LinearOrder α] [OrderClosedTopology α] [TopologicalSpace X] {f : α → X}
    {p : α → Prop} {a b t₀ : α} (hf : ContinuousOn f (Icc a b)) (hp : ∀ t ∈ Icc a b, p t)
    (ht₀ : t₀ ∈ Ioo a b) : (∀ᶠ t in 𝓝 t₀, ContinuousAt f t) ∧ ∀ᶠ t in 𝓝 t₀, p t :=
  ⟨eventually_of_mem (Ioo_mem_nhds ht₀.1 ht₀.2) fun _ ht ↦
      hf.continuousAt (Icc_mem_nhds ht.1 ht.2),
    eventually_of_mem (Icc_mem_nhds ht₀.1 ht₀.2) hp⟩

/-- The frontier of `[a, b]` avoids a set containing neither `a` nor `b`. -/
theorem disjoint_frontier_Icc {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderClosedTopology α] {a b : α} {s : Set α} (ha : a ∉ s) (hb : b ∉ s) :
    Disjoint (frontier (Icc a b)) s := by
  refine disjoint_left.2 fun x hx hxs ↦ ?_
  -- The frontier lies in `[a, b]`, but not in the interior, which contains `(a, b)`.
  have hx' : x ∈ Icc a b \ Ioo a b := ⟨isClosed_Icc.frontier_subset hx, fun h ↦
    disjoint_left.1 disjoint_interior_frontier (interior_maximal Ioo_subset_Icc_self isOpen_Ioo h)
      hx⟩
  rw [Icc_sdiff_Ioo_same (hx'.1.1.trans hx'.1.2)] at hx'
  rcases hx' with rfl | rfl
  exacts [ha hxs, hb hxs]

/-- The frontier of `(a, b]` avoids a set containing neither `a` nor `b`. -/
theorem disjoint_frontier_Ioc {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderClosedTopology α] {a b : α} {s : Set α} (ha : a ∉ s) (hb : b ∉ s) :
    Disjoint (frontier (Ioc a b)) s := by
  refine disjoint_left.2 fun x hx hxs ↦ ?_
  -- The frontier lies in the closure, inside `[a, b]`, but not in the interior, which contains
  -- `(a, b)`.
  have hx' : x ∈ Icc a b \ Ioo a b :=
    ⟨closure_minimal Ioc_subset_Icc_self isClosed_Icc (frontier_subset_closure hx), fun h ↦
      disjoint_left.1 disjoint_interior_frontier (interior_maximal Ioo_subset_Ioc_self isOpen_Ioo h)
        hx⟩
  rw [Icc_sdiff_Ioo_same (hx'.1.1.trans hx'.1.2)] at hx'
  rcases hx' with rfl | rfl
  exacts [ha hxs, hb hxs]

/-- If `u` tends to `b`, then for any `x < b`, the intervals `Icc a (u n)` are eventually
neighborhoods of `x` within `Icc a b`. -/
@[to_dual eventually_Icc_mem_nhdsWithin_Icc_left
  /-- If `u` tends to `b`, then for any `b < x`, the intervals `Icc (u n) a` are eventually
  neighborhoods of `x` within `Icc b a`. -/]
theorem _root_.Filter.Tendsto.eventually_Icc_mem_nhdsWithin_Icc_right {α ι : Type*}
    [LinearOrder α] [TopologicalSpace α] [ClosedIicTopology α] [ClosedIciTopology α]
    {l : Filter ι} {u : ι → α} {a b x : α} (hu : Tendsto u l (𝓝 b)) (hx : x < b) :
    ∀ᶠ n in l, Icc a (u n) ∈ 𝓝[Icc a b] x := by
  have ha : Ici a ∈ 𝓝[Icc a b] x := mem_of_superset self_mem_nhdsWithin Icc_subset_Ici_self
  filter_upwards [hu.eventually_const_lt hx] with n hn
  rw [← Ici_inter_Iic]
  exact inter_mem ha (nhdsWithin_le_nhds (Iic_mem_nhds hn))

@[to_dual self (reorder := u v, hu hv)]
private theorem eventually_Icc_subset_of_tendsto_same {α ι : Type*}
    [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    {l : Filter ι} {u v : ι → α} {a : α} {s : Set α}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 a)) (ha : s ∈ 𝓝 a) :
    ∀ᶠ i in l, Icc (u i) (v i) ⊆ s :=
  tendsto_smallSets_iff.1 (hu.Icc hv) s ha

@[to_dual self (reorder := a c, hab hbc)]
private theorem Icc_subset_of_adjacent {α : Type*} [LinearOrder α] {a b c : α} {s : Set α}
    (hab : Icc a b ⊆ s) (hbc : Icc b c ⊆ s) : Icc a c ⊆ s :=
  Icc_subset_Icc_union_Icc.trans (union_subset hab hbc)

/-- Perturbing the left endpoint keeps a closed interval in a set that contains the
original interval and is a neighborhood of its left endpoint. -/
@[to_dual eventually_Icc_subset_of_mem_nhds_right
  /-- Perturbing the right endpoint keeps a closed interval in a set that contains the
  original interval and is a neighborhood of its right endpoint. -/]
theorem _root_.Filter.Tendsto.eventually_Icc_subset_of_mem_nhds_left {α ι : Type*}
    [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    {l : Filter ι} {u : ι → α} {a b : α} {s : Set α} (hu : Tendsto u l (𝓝 a))
    (ha : s ∈ 𝓝 a) (hab : Icc a b ⊆ s) : ∀ᶠ i in l, Icc (u i) b ⊆ s := by
  filter_upwards [eventually_Icc_subset_of_tendsto_same hu tendsto_const_nhds ha] with i hi
  exact Icc_subset_of_adjacent hi hab

/-- In `ℝ`, an interval whose endpoints lie within `ε` of `x` is contained in the ball of radius
`ε` about `x`. -/
theorem _root_.Real.Icc_subset_ball {x ε s t : ℝ} (hs : x - ε < s) (ht : t < x + ε) :
    Icc s t ⊆ Metric.ball x ε := by
  rw [Real.ball_eq_Ioo]
  exact Icc_subset_Ioo hs ht

/-- In `ℝ`, the interval between a point `x` of an order-connected set `s` and a point `y` of
`ball x ε ∩ s` lies in `ball x ε ∩ s`. -/
theorem _root_.Set.OrdConnected.uIcc_subset_ball_inter {s : Set ℝ} (hs : s.OrdConnected)
    {x y ε : ℝ} (hx : x ∈ s) (hy : y ∈ Metric.ball x ε ∩ s) :
    uIcc x y ⊆ Metric.ball x ε ∩ s := by
  have hball : (Metric.ball x ε).OrdConnected := by
    rw [Real.ball_eq_Ioo]
    exact ordConnected_Ioo
  exact (hball.inter hs).uIcc_subset ⟨Metric.mem_ball_self (Metric.pos_of_mem_ball hy.1), hx⟩ hy

/-- For points `a` and `b` of a set `I`, some closed interval with endpoints in `I` contains `a` and
`b` and is a neighbourhood of `b` within `I`. The set need not be an interval. -/
theorem exists_mem_exists_mem_Icc_mem_nhdsWithin {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [ClosedIicTopology α] [ClosedIciTopology α] {I : Set α} {a b : α}
    (ha : a ∈ I) (hb : b ∈ I) :
    ∃ c ∈ I, ∃ d ∈ I, a ∈ Icc c d ∧ b ∈ Icc c d ∧ Icc c d ∈ 𝓝[I] b := by
  obtain ⟨c, hcI, hc, hbc⟩ : ∃ c ∈ I, c ≤ min a b ∧ (c < b ∨ ∀ y ∈ I, c ≤ y) := by
    by_cases h : ∃ c ∈ I, c < min a b
    · obtain ⟨c, hcI, hc⟩ := h
      exact ⟨c, hcI, hc.le, Or.inl (hc.trans_le (min_le_right _ _))⟩
    · exact ⟨_, min_rec' (· ∈ I) ha hb, le_rfl, Or.inr fun y hy ↦ not_lt.mp fun h' ↦ h ⟨y, hy, h'⟩⟩
  obtain ⟨d, hdI, hd, hbd⟩ : ∃ d ∈ I, max a b ≤ d ∧ (b < d ∨ ∀ y ∈ I, y ≤ d) := by
    by_cases h : ∃ d ∈ I, max a b < d
    · obtain ⟨d, hdI, hd⟩ := h
      exact ⟨d, hdI, hd.le, Or.inl ((le_max_right _ _).trans_lt hd)⟩
    · exact ⟨_, max_rec' (· ∈ I) ha hb, le_rfl, Or.inr fun y hy ↦ not_lt.mp fun h' ↦ h ⟨y, hy, h'⟩⟩
  have hleft : ∀ᶠ y in 𝓝 b, y ∈ I → c ≤ y := by
    rcases hbc with hbc | hbc
    · exact (eventually_gt_nhds hbc).mono fun y hy _ ↦ hy.le
    · exact Eventually.of_forall hbc
  have hright : ∀ᶠ y in 𝓝 b, y ∈ I → y ≤ d := by
    rcases hbd with hbd | hbd
    · exact (eventually_lt_nhds hbd).mono fun y hy _ ↦ hy.le
    · exact Eventually.of_forall hbd
  exact ⟨c, hcI, d, hdI, ⟨hc.trans (min_le_left _ _), (le_max_left _ _).trans hd⟩,
    ⟨hc.trans (min_le_right _ _), (le_max_right _ _).trans hd⟩,
    mem_nhdsWithin_iff_eventually.mpr
      ((hleft.and hright).mono fun y hy hyI ↦ ⟨hy.1 hyI, hy.2 hyI⟩)⟩

/-- For points `a` and `b` of an order-connected set `I`, some closed interval contained in `I`
contains `a` and `b` and is a neighbourhood of `b` within `I`. -/
theorem _root_.Set.OrdConnected.exists_Icc_mem_nhdsWithin {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [ClosedIicTopology α] [ClosedIciTopology α] {I : Set α}
    (hI : I.OrdConnected) {a b : α}
    (ha : a ∈ I) (hb : b ∈ I) :
    ∃ c d, Icc c d ⊆ I ∧ a ∈ Icc c d ∧ b ∈ Icc c d ∧ Icc c d ∈ 𝓝[I] b :=
  let ⟨c, hc, d, hd, h⟩ := exists_mem_exists_mem_Icc_mem_nhdsWithin ha hb
  ⟨c, d, hI.out hc hd, h⟩

/-- An order-connected set `S` is a neighbourhood of every point strictly between two points of
`S`. This is the two-sided analogue of `Set.OrdConnected.mem_nhdsGE` and
`Set.OrdConnected.mem_nhdsLE`, and assumes the closed-ray classes of both. -/
theorem _root_.Set.OrdConnected.mem_nhds {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [ClosedIicTopology α] [ClosedIciTopology α] {S : Set α} (hS : S.OrdConnected) {x y z : α}
    (hx : x ∈ S) (hz : z ∈ S) (hxy : x < y) (hyz : y < z) : S ∈ 𝓝 y :=
  mem_of_superset ((isOpen_Ioi.inter isOpen_Iio).mem_nhds ⟨hxy, hyz⟩) fun _ hw ↦
    hS.out hx hz ⟨hw.1.le, hw.2.le⟩

/-- An order-connected set in a linear order with closed rays is locally closed. -/
theorem _root_.Set.OrdConnected.isLocallyClosed {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [ClosedIicTopology α] [ClosedIciTopology α] {s : Set α}
    (hs : s.OrdConnected) : IsLocallyClosed s := by
  refine isLocallyClosed_iff_isLocallyClosedAt.mpr fun x hx ↦ ?_
  obtain ⟨c, d, hsub, -, -, hnhds⟩ := hs.exists_Icc_mem_nhdsWithin hx hx
  refine isLocallyClosedAt_iff_exists_isClosed_eventuallyEqSet.mpr
    ⟨Icc c d, isClosed_Ici.inter isClosed_Iic, ?_⟩
  simpa only [inter_eq_self_of_subset_right hsub] using
    mem_nhdsWithin_iff_eventuallyEqSet.mp hnhds

/-- A function into a topological space that is continuous on `[a, b]` for all `a < b` in a set `s`
is continuous on `s`. The set need not be an interval. -/
theorem continuousOn_of_forall_Icc {α X : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [TopologicalSpace X] {f : α → X} {s : Set α}
    (h : ∀ a ∈ s, ∀ b ∈ s, a < b → ContinuousOn f (Icc a b)) : ContinuousOn f s := fun x hx ↦ by
  have hleft : ContinuousWithinAt f (s ∩ Iic x) x := by
    by_cases ha : ∃ a ∈ s, a < x
    · obtain ⟨a, ha, hax⟩ := ha
      exact ((h a ha x hx hax x (right_mem_Icc.2 hax.le)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE hax)).mono inter_subset_right
    · exact continuousWithinAt_singleton.mono fun y hy ↦
        hy.2.antisymm (not_lt.1 fun hyx ↦ ha ⟨y, hy.1, hyx⟩)
  have hright : ContinuousWithinAt f (s ∩ Ici x) x := by
    by_cases hb : ∃ b ∈ s, x < b
    · obtain ⟨b, hb, hxb⟩ := hb
      exact ((h x hx b hb hxb x (left_mem_Icc.2 hxb.le)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE hxb)).mono inter_subset_right
    · exact continuousWithinAt_singleton.mono fun y hy ↦
        (not_lt.1 fun hxy ↦ hb ⟨y, hy.1, hxy⟩).antisymm hy.2
  simpa [← inter_union_distrib_left] using hleft.union hright

/-- In a linear order with closed rays, an order-connected set has only finitely many
points outside its interior. -/
theorem _root_.Set.OrdConnected.finite_sdiff_interior {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [ClosedIicTopology α] [ClosedIciTopology α] {S : Set α}
    (hS : S.OrdConnected) : (S \ interior S).Finite := by
  have hl : {x | IsLeast S x}.Subsingleton := fun _ hx _ hy ↦ IsLeast.unique hx hy
  have hu : {x | IsGreatest S x}.Subsingleton := fun _ hx _ hy ↦ IsGreatest.unique hx hy
  refine (hl.finite.union hu.finite).subset ?_
  rintro x ⟨hx, hn⟩
  by_cases h : ∀ y ∈ S, x ≤ y
  · exact Or.inl ⟨hx, fun _ hy ↦ h _ hy⟩
  push Not at h
  obtain ⟨l, hl, hlx⟩ := h
  exact Or.inr ⟨hx, fun _ hy ↦ le_of_not_gt fun hxy ↦
    hn (mem_interior_iff_mem_nhds.mpr (hS.mem_nhds hl hy hlx hxy))⟩

/-- A function into a topological space that is continuous on `[a, b]` for every `b ≥ a` is
continuous on `[a, ∞)`. -/
theorem continuousOn_Ici_of_forall_Icc {α X : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [TopologicalSpace X] {f : α → X} {a : α}
    (h : ∀ b ≥ a, ContinuousOn f (Icc a b)) : ContinuousOn f (Ici a) :=
  continuousOn_of_forall_Icc fun _ hc d hd _ ↦ (h d hd).mono (Icc_subset_Icc_left hc)

/-- Around any point `t` of the open interval between `a` and `b` outside a closed set `s` there
are `c < t < d` with `Icc c d ⊆ [[a, b]]` and the open interval `Ioo c d` disjoint from `s`. -/
theorem exists_Icc_subset_uIcc_disjoint {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] {a b t : α} {s : Set α}
    (hs : IsClosed s) (ht : t ∈ Ioo (min a b) (max a b)) (hts : t ∉ s) :
    ∃ c d : α, t ∈ Ioo c d ∧ Icc c d ⊆ uIcc a b ∧ Disjoint s (Ioo c d) := by
  have hmem : Ioo (min a b) (max a b) \ s ∈ 𝓝 t := (isOpen_Ioo.sdiff hs).mem_nhds ⟨ht, hts⟩
  obtain ⟨l, u, ⟨hlt, htu⟩, hsub⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨_, ht.1⟩ ⟨_, ht.2⟩).mp hmem
  have hl : min a b ≤ l := le_of_not_gt fun h ↦
    lt_irrefl _ (hsub ⟨h, ht.1.trans htu⟩).1.1
  have hu : u ≤ max a b := le_of_not_gt fun h ↦
    lt_irrefl _ (hsub ⟨hlt.trans ht.2, h⟩).1.2
  exact ⟨l, u, ⟨hlt, htu⟩, fun x hx ↦ ⟨hl.trans hx.1, hx.2.trans hu⟩,
    disjoint_right.mpr fun x hx ↦ (hsub hx).2⟩

/-- Around any point `x₀` outside a closed set `s` in a linearly ordered space with order topology
and no endpoints, there is an open interval `Ioo a b` containing `x₀` and disjoint from `s` on
which every element lies on the same side of every `y ∈ s` as `x₀` does (`y < x₀ ↔ y < x`). -/
theorem _root_.IsClosed.exists_Ioo_disjoint_and_lt_iff {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [NoMinOrder α] [NoMaxOrder α]
    {s : Set α} (hs : IsClosed s) {x₀ : α} (hx₀ : x₀ ∉ s) :
    ∃ a b : α, x₀ ∈ Ioo a b ∧ ∀ x ∈ Ioo a b, x ∉ s ∧ ∀ y ∈ s, y < x₀ ↔ y < x := by
  obtain ⟨a, b, hx₀_mem, hsub⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' (exists_lt x₀) (exists_gt x₀)).mp
      (hs.isOpen_compl.mem_nhds hx₀)
  refine ⟨a, b, hx₀_mem, fun x hx => ⟨hsub hx, fun y hy => ?_⟩⟩
  have hy_not : y ∉ Ioo a b := fun h => hsub h hy
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hy_not
  rcases hy_not with hya | hby
  · exact iff_of_true (hya.trans_lt hx₀_mem.1) (hya.trans_lt hx.1)
  · exact iff_of_false (hx₀_mem.2.trans_le hby).not_gt (hx.2.trans_le hby).not_gt

/-- Every neighbourhood of `t₀ ∈ [u, v]` (with `u < v`) within `[u, v]` contains a nondegenerate
closed subinterval `[p, q] ⊆ [u, v]` around `t₀` that is itself a neighbourhood of `t₀` within
`[u, v]`. -/
theorem exists_Icc_mem_subset_of_mem_nhdsWithin_Icc {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α] {u v t₀ : α} {s : Set α}
    (huv : u < v) (ht₀ : t₀ ∈ Icc u v) (hs : s ∈ 𝓝[Icc u v] t₀) :
    ∃ p q, u ≤ p ∧ p < q ∧ q ≤ v ∧ t₀ ∈ Icc p q ∧
      Icc p q ∈ 𝓝[Icc u v] t₀ ∧ Icc p q ⊆ s := by
  rcases ht₀.1.eq_or_lt with rfl | hut
  · rw [nhdsWithin_Icc_eq_nhdsGE huv] at hs ⊢
    obtain ⟨r, hur, hrs⟩ := (nhdsGE_basis_of_exists_gt ⟨v, huv⟩).mem_iff.1
      (inter_mem hs (Ico_mem_nhdsGE huv))
    obtain ⟨q, huq, hqr⟩ := exists_between hur
    exact ⟨u, q, le_rfl, huq, (hrs ⟨huq.le, hqr⟩).2.2.le, ⟨le_rfl, huq.le⟩, Icc_mem_nhdsGE huq,
      fun x hx ↦ (hrs ⟨hx.1, hx.2.trans_lt hqr⟩).1⟩
  · rcases ht₀.2.eq_or_lt with rfl | htv
    · rw [nhdsWithin_Icc_eq_nhdsLE huv] at hs ⊢
      obtain ⟨l, hlt, hls⟩ := (nhdsLE_basis_of_exists_lt ⟨u, huv⟩).mem_iff.1
        (inter_mem hs (Ioc_mem_nhdsLE huv))
      obtain ⟨p, hlp, hpt⟩ := exists_between hlt
      exact ⟨p, t₀, (hls ⟨hlp, hpt.le⟩).2.1.le, hpt, le_rfl, ⟨hpt.le, le_rfl⟩, Icc_mem_nhdsLE hpt,
        fun x hx ↦ (hls ⟨hlp.trans_le hx.1, hx.2⟩).1⟩
    · have hmem : s ∩ Ioo u v ∈ 𝓝 t₀ :=
        inter_mem (nhdsWithin_eq_nhds.2 (Icc_mem_nhds hut htv) ▸ hs) (Ioo_mem_nhds hut htv)
      obtain ⟨l, r, ⟨hlt, htr⟩, hlr⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨u, hut⟩ ⟨v, htv⟩).1 hmem
      obtain ⟨p, hlp, hpt⟩ := exists_between hlt
      obtain ⟨q, htq, hqr⟩ := exists_between htr
      have hsub : Icc p q ⊆ s ∩ Ioo u v := fun x hx ↦ hlr ⟨hlp.trans_le hx.1, hx.2.trans_lt hqr⟩
      exact ⟨p, q, (hsub ⟨le_rfl, hpt.le.trans htq.le⟩).2.1.le, hpt.trans htq,
        (hsub ⟨hpt.le.trans htq.le, le_rfl⟩).2.2.le, ⟨hpt.le, htq.le⟩,
        nhdsWithin_le_nhds (Icc_mem_nhds hpt htq), hsub.trans inter_subset_left⟩

/-- A nonempty compact subset `K` of an open interval `Ioo a b` lies in the interior `Ioo c d` of
a closed interval `Icc c d ⊆ Ioo a b`. This is the interval form of `exists_compact_between`. -/
theorem _root_.IsCompact.exists_Icc_between {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [DenselyOrdered α] {K : Set α} {a b : α} (hK : IsCompact K)
    (hne : K.Nonempty) (hKs : K ⊆ Ioo a b) :
    ∃ c d, K ⊆ Ioo c d ∧ Icc c d ⊆ Ioo a b := by
  obtain ⟨m, hmK, hm⟩ := hK.exists_isLeast hne
  obtain ⟨M, hMK, hM⟩ := hK.exists_isGreatest hne
  obtain ⟨c, hac, hcm⟩ := exists_between (hKs hmK).1
  obtain ⟨d, hMd, hdb⟩ := exists_between (hKs hMK).2
  exact ⟨c, d, fun x hx ↦ ⟨hcm.trans_le (hm hx), (hM hx).trans_lt hMd⟩,
    fun x hx ↦ ⟨hac.trans_le hx.1, hx.2.trans_lt hdb⟩⟩

/-- An open set `s` containing the unordered closed interval `[[a, b]]` contains an open interval
`Ioo c d` around `[[a, b]]`. -/
theorem _root_.IsOpen.exists_Ioo_subset_of_uIcc_subset {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [NoMinOrder α] [NoMaxOrder α] {s : Set α}
    (hs : IsOpen s) {a b : α} (h : uIcc a b ⊆ s) :
    ∃ c d, uIcc a b ⊆ Ioo c d ∧ Ioo c d ⊆ s := by
  obtain ⟨c, hc, hcs⟩ := exists_Ioc_subset_of_mem_nhds
    (hs.mem_nhds (h ⟨le_rfl, inf_le_sup⟩)) (exists_lt (a ⊓ b))
  obtain ⟨d, hd, hds⟩ := exists_Ico_subset_of_mem_nhds
    (hs.mem_nhds (h ⟨inf_le_sup, le_rfl⟩)) (exists_gt (a ⊔ b))
  refine ⟨c, d, fun u hu ↦ ⟨hc.trans_le hu.1, hu.2.trans_lt hd⟩, fun u hu ↦ ?_⟩
  rcases le_or_gt u (a ⊓ b) with hu₁ | hu₁
  · exact hcs ⟨hu.1, hu₁⟩
  rcases le_or_gt (a ⊔ b) u with hu₂ | hu₂
  · exact hds ⟨hu₂, hu.2⟩
  exact h ⟨hu₁.le, hu₂.le⟩

/-- An open order-connected set `s` in a densely ordered space, with least upper bound `b`,
contains an open interval around any of its points `x` with right endpoint `b`. -/
theorem _root_.IsOpen.exists_Ioo_subset_of_isLUB {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] {s : Set α} (hs : IsOpen s)
    (hc : s.OrdConnected) {x b : α} (hx : x ∈ s) (hb : IsLUB s b) :
    ∃ a < x, x < b ∧ Ioo a b ⊆ s := by
  have hn : ∀ᶠ y in 𝓝 x, y ∈ s := hs.mem_nhds hx
  obtain ⟨a, hax, ha⟩ := hn.exists_lt
  obtain ⟨c, hxc, hc'⟩ := hn.exists_gt
  exact ⟨a, hax, hxc.trans_le (hb.1 hc'), Ioo_subset_Ico_self.trans (hc.Ico_subset_of_isLUB ha hb)⟩

/-- An open order-connected set `s` in a densely ordered space, with greatest lower bound `a`,
contains an open interval around any of its points `x` with left endpoint `a`. -/
theorem _root_.IsOpen.exists_Ioo_subset_of_isGLB {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] {s : Set α} (hs : IsOpen s)
    (hc : s.OrdConnected) {x a : α} (hx : x ∈ s) (ha : IsGLB s a) :
    ∃ b > x, a < x ∧ Ioo a b ⊆ s := by
  have hn : ∀ᶠ y in 𝓝 x, y ∈ s := hs.mem_nhds hx
  obtain ⟨b, hxb, hb⟩ := hn.exists_gt
  obtain ⟨c, hcx, hc'⟩ := hn.exists_lt
  exact ⟨b, hxb, (ha.1 hc').trans_lt hcx, Ioo_subset_Ioc_self.trans (hc.Ioc_subset_of_isGLB hb ha)⟩

/-- A closed order-connected set which is not bounded on both sides is a right half-line, a left
half-line, or the whole space. -/
theorem _root_.Set.OrdConnected.eq_Ici_or_eq_Iic_or_eq_univ
    {α : Type*} [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
    {s : Set α} (hs : s.OrdConnected) (hclosed : IsClosed s)
    (hunbounded : ¬(BddBelow s ∧ BddAbove s)) :
    (∃ a, s = Ici a) ∨ (∃ b, s = Iic b) ∨ s = univ := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rcases isEmpty_or_nonempty α with _ | _
    · exact Or.inr (Or.inr (eq_univ_of_forall fun x ↦ (IsEmpty.false x).elim))
    · exact (hunbounded ⟨bddBelow_empty, bddAbove_empty⟩).elim
  by_cases hbelow : BddBelow s
  · have habove : ¬BddAbove s := fun h ↦ hunbounded ⟨hbelow, h⟩
    refine Or.inl ⟨sInf s, ?_⟩
    rw [← upperClosure_eq_Ici_csInf hne hbelow hclosed]
    apply Subset.antisymm subset_upperClosure
    rintro x ⟨y, hy, hyx⟩
    obtain ⟨z, hz, hxz⟩ := not_bddAbove_iff.1 habove x
    exact hs.out hy hz ⟨hyx, hxz.le⟩
  · by_cases habove : BddAbove s
    · refine Or.inr <| Or.inl ⟨sSup s, ?_⟩
      rw [← lowerClosure_eq_Iic_csSup hne habove hclosed]
      apply Subset.antisymm subset_lowerClosure
      rintro x ⟨y, hy, hxy⟩
      obtain ⟨z, hz, hzx⟩ := not_bddBelow_iff.1 hbelow x
      exact hs.out hz hy ⟨hzx.le, hxy⟩
    · refine Or.inr <| Or.inr <| eq_univ_of_forall fun x ↦ ?_
      obtain ⟨y, hy, hyx⟩ := not_bddBelow_iff.1 hbelow x
      obtain ⟨z, hz, hxz⟩ := not_bddAbove_iff.1 habove x
      exact hs.out hy hz ⟨hyx.le, hxz.le⟩

/-- **A continuous strictly increasing map sends a half-line to a half-open interval.** The finite
limit at `+∞` is approached but is not attained. -/
theorem _root_.ContinuousOn.image_Ici_of_strictMonoOn_of_tendsto
    {α β : Type*} [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
    [DenselyOrdered α] [NoMaxOrder α]
    [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β] {d : α → β} {p : α} {D : β}
    (hdcont : ContinuousOn d (Ici p))
    (hdmono : StrictMonoOn d (Ici p)) (hdl : Tendsto d atTop (𝓝 D)) :
    d '' Ici p = Ico (d p) D := by
  refine Subset.antisymm ?_ <| isPreconnected_Ici.intermediate_value_Ico self_mem_Ici
    (le_principal_iff.mpr (Ici_mem_atTop p)) hdcont hdl
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hxy⟩ := exists_gt x
  have hy : y ∈ Ici p := hx.trans hxy.le
  have hyD : d y ≤ D := ge_of_tendsto hdl <|
    eventually_atTop.2 ⟨y, fun z hz ↦ hdmono.monotoneOn hy (hy.trans hz) hz⟩
  exact ⟨hdmono.monotoneOn self_mem_Ici hx hx, (hdmono hx hy hxy).trans_le hyD⟩

/-- A continuous strictly increasing function `f` on `[a, b]` has a continuous inverse `τ` on its
range `[c, d]`, extended to the whole codomain by being constant outside `[c, d]` (that is, `τ` is
the inverse composed with the clamp `projIcc c d`, whose value is `max c (min d r)`). -/
theorem exists_continuous_projIcc_inverse {α β : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α] [LinearOrder β] [TopologicalSpace β]
    [OrderTopology β] {f : α → β} {a b : α} {c d : β} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) (hc : f a = c) (hd : f b = d) :
    ∃ τ : β → α, Continuous τ ∧ (∀ r, τ r ∈ Icc a b) ∧
      (∀ r, f (τ r) = max c (min d r)) ∧ ∀ s ∈ Icc a b, τ (f s) = s := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  have hcd : c ≤ d := hc ▸ hd ▸ hm.monotoneOn ha hb hab
  subst hc hd
  let g : Icc a b → Icc (f a) (f b) := fun s ↦
    ⟨f s, hm.monotoneOn ha s.property s.property.1, hm.monotoneOn s.property hb s.property.2⟩
  have hg_cont : Continuous g :=
    Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hf) _
  have hg_bij : Function.Bijective g := by
    refine ⟨fun s s' h ↦ Subtype.ext (hm.injOn s.property s'.property (congrArg Subtype.val h)),
        fun r ↦ ?_⟩
    obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc hab hf r.property
    exact ⟨⟨s, hs⟩, Subtype.ext hsr⟩
  -- `homeoOfEquivCompactToT2` only adds continuity data to the equivalence `Equiv.ofBijective g`,
  -- and Mathlib states no lemma for its coercion.
  let F : Icc a b ≃ₜ Icc (f a) (f b) :=
    hg_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg_bij)
  have hF (s : Icc a b) : (F s : β) = f s := rfl
  refine ⟨fun r ↦ F.symm (projIcc (f a) (f b) hcd r),
    continuous_subtypeVal.comp (F.symm.continuous.comp continuous_projIcc), fun r ↦
        (F.symm _).property,
    fun r ↦ ?_, fun s hs ↦ ?_⟩
  · rw [← hF, Homeomorph.apply_symm_apply, coe_projIcc, min_comm]
  · have : projIcc (f a) (f b) hcd (f s) = F ⟨s, hs⟩ :=
      Subtype.ext (by rw [hF, projIcc_of_mem]; exact (F ⟨s, hs⟩).property)
    simp only [this, Homeomorph.symm_apply_apply]

/-- **First exit from an open set.** A path continuous on `[a, b]` that starts in an open set `V`
and leaves it has a first exit time `T > a`: the path stays in `V` on `[a, T)`, and `γ T` lies in
the closure of `V` but not in `V`. -/
theorem _root_.IsOpen.exists_first_exit {α X : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α] [TopologicalSpace X] {V : Set X}
    (hV : IsOpen V) {γ : α → X} {a b : α} (hγ : ContinuousOn γ (Icc a b)) (ha : γ a ∈ V)
    (hex : ∃ t ∈ Icc a b, γ t ∉ V) :
    ∃ T ∈ Icc a b, a < T ∧ γ T ∉ V ∧ γ T ∈ closure V ∧ ∀ t ∈ Ico a T, γ t ∈ V := by
  obtain ⟨t₀, ht₀, ht₀V⟩ := hex
  have hA_closed : IsClosed (Icc a b ∩ γ ⁻¹' Vᶜ) :=
    hγ.preimage_isClosed_of_isClosed isClosed_Icc hV.isClosed_compl
  obtain ⟨T, hTA, hT⟩ := (isCompact_Icc.of_isClosed_subset hA_closed fun t ht ↦ ht.1).exists_isLeast
    ⟨t₀, ht₀, ht₀V⟩
  have hbefore : ∀ t ∈ Ico a T, γ t ∈ V := by
    intro t ht
    by_contra hnot
    exact (not_le.mpr ht.2) (hT ⟨⟨ht.1, ht.2.le.trans hTA.1.2⟩, hnot⟩)
  have hTpos : a < T := lt_of_le_of_ne hTA.1.1 fun h ↦ hTA.2 (h ▸ ha)
  have := right_nhdsWithin_Ioo_neBot hTpos
  have htend : Tendsto γ (𝓝[Ioo a T] T) (𝓝 (γ T)) :=
    ((hγ T hTA.1).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hTA.1.2))).tendsto
  exact ⟨T, hTA.1, hTpos, hTA.2, mem_closure_of_tendsto htend
    (eventually_nhdsWithin_of_forall fun t ht ↦ hbefore t ⟨ht.1.le, ht.2⟩), hbefore⟩

/-- **Last entry into a closed set.** A path continuous on `[a, b]` that ends in a closed set `K`
has a last entry time `σ`, the first time from which on it stays in `K`. If `σ` is not the starting
time, then `K` is not a neighbourhood of `γ σ` within the image of the path. -/
theorem _root_.IsClosed.exists_last_entry {α X : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α] [TopologicalSpace X] {K : Set X}
    (hK : IsClosed K) {γ : α → X} {a b : α} (hγ : ContinuousOn γ (Icc a b)) (hab : a ≤ b)
    (hb : γ b ∈ K) :
    ∃ σ ∈ Icc a b, (∀ r ∈ Icc σ b, γ r ∈ K) ∧
      (∀ s ∈ Icc a b, (∀ r ∈ Icc s b, γ r ∈ K) → σ ≤ s) ∧
        (a < σ → K ∉ 𝓝[γ '' Icc a b] (γ σ)) := by
  set T : Set α := {s ∈ Icc a b | ∀ r ∈ Icc s b, γ r ∈ K}
  have hbT : b ∈ T := ⟨⟨hab, le_rfl⟩, fun r hr ↦ le_antisymm hr.2 hr.1 ▸ hb⟩
  have hbdd : BddBelow T := ⟨a, fun s hs ↦ hs.1.1⟩
  have hσ : sInf T ∈ Icc a b := ⟨le_csInf ⟨b, hbT⟩ fun s hs ↦ hs.1.1, csInf_le hbdd hbT⟩
  have hgt (r : α) (hr : sInf T < r) (hrb : r ≤ b) : γ r ∈ K := by
    obtain ⟨s, hs, hsr⟩ := exists_lt_of_csInf_lt ⟨b, hbT⟩ hr
    exact hs.2 r ⟨hsr.le, hrb⟩
  have hmem : ∀ r ∈ Icc (sInf T) b, γ r ∈ K := by
    rcases hσ.2.eq_or_lt with h | h
    · rw [h]
      exact hbT.2
    · have hcl := hγ.preimage_isClosed_of_isClosed isClosed_Icc hK
      have hsub : Ioc (sInf T) b ⊆ Icc a b ∩ γ ⁻¹' K := fun r hr ↦
        ⟨⟨hσ.1.trans hr.1.le, hr.2⟩, hgt r hr.1 hr.2⟩
      rw [← closure_Ioc h.ne]
      exact fun r hr ↦ (closure_minimal hsub hcl hr).2
  refine ⟨sInf T, hσ, hmem, fun s hs h ↦ csInf_le hbdd ⟨hs, h⟩, fun haσ hσK ↦ ?_⟩
  -- Otherwise the path is in `K` for a short time before `sInf T`.
  have hev : {r | γ r ∈ K} ∈ 𝓝[≤] (sInf T) :=
    nhdsWithin_le_of_mem (mem_of_superset (Icc_mem_nhdsLE haσ) (Icc_subset_Icc_right hσ.2))
      ((hγ _ hσ).tendsto_nhdsWithin_image hσK)
  obtain ⟨l, hl, hlK⟩ := (mem_nhdsLE_iff_exists_mem_Ico_Ioc_subset haσ).1 hev
  obtain ⟨s, hls, hsσ⟩ := exists_between hl.2
  refine hsσ.not_ge (csInf_le hbdd ⟨⟨hl.1.trans hls.le, hsσ.le.trans hσ.2⟩, fun r hr ↦ ?_⟩)
  rcases le_or_gt r (sInf T) with h | h
  · exact hlK ⟨hls.trans_le hr.1, h⟩
  · exact hgt r h hr.2

/-- The curve `δ ↦ b - δ` tends to `b` within `[a, b]` as `δ → 0⁺`. -/
theorem tendsto_sub_nhdsGT_nhdsWithin_Icc {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] [TopologicalSpace G] [OrderTopology G] {a b : G} (hab : a < b) :
    Tendsto (fun δ : G ↦ b - δ) (𝓝[>] 0) (𝓝[Icc a b] b) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact ((continuous_const.sub continuous_id).tendsto' 0 b (sub_zero b)).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hab)] with δ hδ
    exact ⟨le_sub_comm.1 hδ.2.le, sub_le_self _ hδ.1.le⟩

/-- The curve `δ ↦ a + δ` tends to `a` within `[a, b]` as `δ → 0⁺`. No subtraction is needed, so
this applies to `ℝ≥0`. -/
theorem tendsto_const_add_nhdsGT_nhdsWithin_Icc {G : Type*} [AddZeroClass G] [LinearOrder G]
    [AddLeftStrictMono G] [TopologicalSpace G] [ContinuousAdd G] [ClosedIciTopology G] {a b : G}
    (hab : a < b) :
    Tendsto (fun δ : G ↦ a + δ) (𝓝[>] 0) (𝓝[Icc a b] a) :=
  (tendsto_const_add_nhdsGT_zero a).mono_right (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hab))

/-- Negation `v ↦ -v` maps the symmetric open interval `(-a, a)` continuously to itself. -/
theorem continuous_neg_Ioo {G : Type*} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]
    [TopologicalSpace G] [ContinuousNeg G] (a : G) :
    Continuous fun v : Ioo (-a) a ↦
      (⟨-v, neg_lt_neg v.property.2, neg_lt.1 v.property.1⟩ : Ioo (-a) a) :=
  continuous_subtypeVal.neg.subtype_mk _

/-- Negation `v ↦ -v` as an involutive homeomorphism of the symmetric open interval `(-a, a)`. -/
def homeomorphNegIoo {G : Type*} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]
    [TopologicalSpace G] [ContinuousNeg G] (a : G) : Ioo (-a) a ≃ₜ Ioo (-a) a where
  toFun v := ⟨-v, neg_lt_neg v.property.2, neg_lt.1 v.property.1⟩
  invFun v := ⟨-v, neg_lt_neg v.property.2, neg_lt.1 v.property.1⟩
  left_inv v := Subtype.ext (neg_neg (v : G))
  right_inv v := Subtype.ext (neg_neg (v : G))
  continuous_toFun := continuous_neg_Ioo a
  continuous_invFun := continuous_neg_Ioo a

/-- `TauCeti.homeomorphNegIoo` negates the underlying point. -/
@[simp] theorem coe_homeomorphNegIoo_apply {G : Type*} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] [TopologicalSpace G] [ContinuousNeg G] (a : G) (v : Ioo (-a) a) :
    (homeomorphNegIoo a v : G) = -(v : G) := (rfl)

/-- `TauCeti.homeomorphNegIoo` is its own inverse. -/
@[simp] theorem homeomorphNegIoo_symm {G : Type*} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] [TopologicalSpace G] [ContinuousNeg G] (a : G) :
    (homeomorphNegIoo a).symm = homeomorphNegIoo a := (rfl)

/-- The indices at which `-c` lies in `(-b, -a)` are those at which `c` lies in `(a, b)`. -/
theorem neg_preimage_Ioo_neg_neg {ι G : Type*} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] (c : ι → G) (a b : G) :
    (-c) ⁻¹' Ioo (-b) (-a) = c ⁻¹' Ioo a b := by
  ext i
  simp only [mem_preimage, mem_Ioo, Pi.neg_apply, neg_lt_neg_iff]
  exact and_comm

/-- If the values of `c` are dense in `(a, b)`, the values of `-c` are dense in `(-b, -a)`. -/
theorem Ioo_neg_neg_subset_closure_range_neg {ι G : Type*} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] [TopologicalSpace G] [ContinuousNeg G] {c : ι → G} {a b : G}
    (h : Ioo a b ⊆ closure (range c)) : Ioo (-b) (-a) ⊆ closure (range (-c)) := by
  have h' := neg_subset_neg.2 h
  rwa [neg_Ioo, neg_closure, neg_range] at h'

/-- A continuous function on `[a, b]` that is injective on `[a, b)` takes different values at the
two endpoints. -/
theorem _root_.ContinuousOn.apply_ne_apply_of_injOn_Ico {α δ : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]
    [LinearOrder δ] [TopologicalSpace δ] [OrderClosedTopology δ] {f : α → δ}
    {a b : α} (hf : ContinuousOn f (Icc a b)) (hab : a < b) (hinj : InjOn f (Ico a b)) :
    f a ≠ f b := by
  have ha : a ∈ Ico a b := ⟨le_rfl, hab⟩
  intro hab'
  obtain ⟨m, hm⟩ := exists_between hab
  -- A value strictly between `f a` and `f m` would be attained on both `[a, m]` and `[m, b]`.
  obtain ⟨v, hv, hva, hvm⟩ : ∃ v ∈ uIcc (f a) (f m), v ≠ f a ∧ v ≠ f m := by
    obtain ⟨m', hm'⟩ := exists_between hm.1
    have ham' : a ∈ Icc a m := ⟨le_rfl, hm.1.le⟩
    have hm'm : m' ∈ Icc a m := ⟨hm'.1.le, hm'.2.le⟩
    have hmm : m ∈ Icc a m := ⟨hm.1.le, le_rfl⟩
    rcases (hf.mono (Icc_subset_Icc le_rfl hm.2.le)).strictMonoOn_of_injOn_Icc' hm.1.le
      (hinj.mono (Icc_subset_Ico_right hm.2)) with h | h
    · exact ⟨f m', mem_uIcc.2 (Or.inl ⟨(h ham' hm'm hm'.1).le, (h hm'm hmm hm'.2).le⟩),
        (h ham' hm'm hm'.1).ne', (h hm'm hmm hm'.2).ne⟩
    · exact ⟨f m', mem_uIcc.2 (Or.inr ⟨(h hm'm hmm hm'.2).le, (h ham' hm'm hm'.1).le⟩),
        (h ham' hm'm hm'.1).ne, (h hm'm hmm hm'.2).ne'⟩
  obtain ⟨s, hs, hsv⟩ := intermediate_value_uIcc
    (hf.mono (by rw [uIcc_of_le hm.1.le]; exact Icc_subset_Icc le_rfl hm.2.le)) hv
  obtain ⟨t, ht, htv⟩ := intermediate_value_uIcc
    (hf.mono (by rw [uIcc_of_le hm.2.le]; exact Icc_subset_Icc hm.1.le le_rfl))
    (by simpa only [← hab', uIcc_comm] using hv)
  rw [uIcc_of_le hm.1.le] at hs
  rw [uIcc_of_le hm.2.le] at ht
  have htb : t ≠ b := by rintro rfl; exact hva (htv.symm.trans hab'.symm)
  have hst : s = t := hinj ⟨hs.1, hs.2.trans_lt hm.2⟩ ⟨hm.1.le.trans ht.1, ht.2.lt_of_ne htb⟩
    (hsv.trans htv.symm)
  have hsm : s = m := le_antisymm hs.2 (hst ▸ ht.1)
  exact hvm (hsv.symm.trans (congrArg f hsm))

/-- A function continuous on `[a, b]` and strictly monotone on `(a, b)` is strictly monotone on
`[a, b]`. -/
theorem _root_.ContinuousOn.strictMonoOn_Icc_of_strictMonoOn_Ioo {α β : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α] [LinearOrder β]
    [TopologicalSpace β] [OrderClosedTopology β] {f : α → β} {a b : α}
    (hf : ContinuousOn f (Icc a b)) (h : StrictMonoOn f (Ioo a b)) :
    StrictMonoOn f (Icc a b) := by
  rcases le_or_gt b a with hba | hab
  · exact (subsingleton_Icc_of_ge hba).strictMonoOn f
  -- By continuity, `f` stays monotone when the two endpoints are added.
  have hmono : MonotoneOn f (Icc a b) := by
    have hIco : MonotoneOn f (Ico a b) := by
      rw [← insert_left_Ioo hab]
      exact h.monotoneOn.insert_of_continuousWithinAt (left_nhdsWithin_Ioo_neBot hab)
        ((hf a (left_mem_Icc.2 hab.le)).mono Ioo_subset_Icc_self)
    rw [← insert_right_Ico hab.le]
    exact hIco.insert_of_continuousWithinAt (right_nhdsWithin_Ico_neBot hab)
      ((hf b (right_mem_Icc.2 hab.le)).mono Ico_subset_Icc_self)
  -- Between `x < y` lie two points of `(a, b)`, where `f` increases strictly.
  intro x hx y hy hxy
  obtain ⟨s, hxs, hsy⟩ := exists_between hxy
  obtain ⟨t, hst, hty⟩ := exists_between hsy
  have hs : s ∈ Ioo a b := ⟨hx.1.trans_lt hxs, (hst.trans hty).trans_le hy.2⟩
  have ht : t ∈ Ioo a b := ⟨hs.1.trans hst, hty.trans_le hy.2⟩
  exact (hmono hx (Ioo_subset_Icc_self hs) hxs.le).trans_lt
    ((h hs ht hst).trans_le (hmono (Ioo_subset_Icc_self ht) hy hty.le))

/-- A function continuous on `[a, b]` and strictly antitone on `(a, b)` is strictly antitone on
`[a, b]`. -/
theorem _root_.ContinuousOn.strictAntiOn_Icc_of_strictAntiOn_Ioo {α β : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α] [LinearOrder β]
    [TopologicalSpace β] [OrderClosedTopology β] {f : α → β} {a b : α}
    (hf : ContinuousOn f (Icc a b)) (h : StrictAntiOn f (Ioo a b)) :
    StrictAntiOn f (Icc a b) :=
  ContinuousOn.strictMonoOn_Icc_of_strictMonoOn_Ioo (β := βᵒᵈ) hf h

/-- A continuous function on `Ioi p` that is above `v`, tends to `v` at `+∞` and to `+∞` at `p⁺`
has image `Ioi v`. -/
theorem _root_.ContinuousOn.image_Ioi_eq_Ioi_of_tendsto {α β : Type*}
    [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α] [NoMaxOrder α]
    [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β] {d : α → β} {p : α} {v : β}
    (hcont : ContinuousOn d (Ioi p)) (hpos : ∀ x ∈ Ioi p, v < d x)
    (htop : Tendsto d atTop (𝓝 v)) (hp : Tendsto d (𝓝[>] p) atTop) : d '' Ioi p = Ioi v :=
  Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hpos x hx)
    (isPreconnected_Ioi.intermediate_value_Ioi (le_principal_iff.mpr (Ioi_mem_atTop p))
      (le_principal_iff.mpr self_mem_nhdsWithin) hcont htop hp)

/-- A continuous function on `Iio p` that is above `v`, tends to `v` at `-∞` and to `+∞` at `p⁻`
has image `Ioi v`. -/
theorem _root_.ContinuousOn.image_Iio_eq_Ioi_of_tendsto {α β : Type*}
    [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α] [NoMinOrder α]
    [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β] {d : α → β} {p : α} {v : β}
    (hcont : ContinuousOn d (Iio p)) (hpos : ∀ x ∈ Iio p, v < d x)
    (hbot : Tendsto d atBot (𝓝 v)) (hp : Tendsto d (𝓝[<] p) atTop) : d '' Iio p = Ioi v :=
  ContinuousOn.image_Ioi_eq_Ioi_of_tendsto (α := αᵒᵈ) hcont hpos hbot hp

end TauCeti
