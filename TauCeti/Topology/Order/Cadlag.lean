/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Order.SuccPred.Limit
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Order.SuccPred.LinearLocallyFinite
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Topology.Order.Interval.Compact
import TauCeti.Topology.Order.LeftRightLim
import TauCeti.Topology.Order.ProjIcc

/-!
# Path properties of càdlàg and monotone functions

A step function taking its right-hand value at its jump time is càdlàg
(`TauCeti.isCadlag_ite_le`), restricting a process to a set of sample points preserves the càdlàg
property of its paths (`TauCeti.isCadlag_indicator`), and stopping any càdlàg path at a
deterministic horizon preserves the càdlàg property (`IsCadlag.comp_min_const`), as does
precomposition with any continuous monotone map (`IsCadlag.comp_monotone`), with any càdlàg monotone
map (`IsCadlag.comp_isCadlag_of_monotone`) and, for preorders, with a continuous strictly increasing
one (`IsCadlag.comp_strictMono`). A càdlàg path on a closed interval stays càdlàg when extended by
its endpoint values (`IsCadlag.IccExtend`). Two càdlàg functions on a canonically ordered
domain with continuous truncated subtraction, such as the half-line `ℝ≥0`, can be concatenated at
a time `s`, following the first one before `s` and the second one restarted at `s`
(`IsCadlag.ite_lt_tsub`). Precomposition with a right-continuous monotone map
also preserves right continuity (`IsRightContinuous.comp_monotone`). A right-continuous function is
equal to its right limit (`IsRightContinuous.rightLim_eq`), and a function whose increments
are bounded by those of a right-continuous real function is right-continuous
(`IsRightContinuous.of_dist_le_sub`). A function that agrees on every
lower ray `(-∞, b]` with some càdlàg function is càdlàg
(`TauCeti.isCadlag_of_forall_exists_eqOn_Iic`), and likewise for right continuity
(`TauCeti.isRightContinuous_of_forall_exists_eqOn_Iic`). Every monotone right-continuous
function into a conditionally complete linear order with the order topology is càdlàg
(`Monotone.isCadlag`), right-continuity at a bottom element of a partial order is full continuity
there (`ContinuousWithinAt.continuousAt_of_isBot`), and at any discontinuity where a natural-valued
monotone path is right-continuous and exceeds some strictly earlier value by at most one, its left
limit is one less than its current value (`Monotone.leftLim_add_one_eq_of_not_continuousAt`).
Conversely, a function into a discrete space is right-continuous exactly when it is constant on a
right neighbourhood of each point (`TauCeti.isRightContinuous_iff_eventually_eq`,
`IsRightContinuous.eventually_eq`), as for counting paths. Right continuity only needs to be checked
at the points which are not maximal (`TauCeti.isRightContinuous_of_forall_lt`). On a locally finite
linear order with its order topology, such as `ℕ`, every function is càdlàg
(`TauCeti.isCadlag_of_locallyFiniteOrder`). A function whose squared increments are bounded by the
products of the increments of two right-continuous real functions is right-continuous
(`IsRightContinuous.of_sq_dist_le`).

Stopping a right-continuous path at a deterministic horizon preserves right continuity
(`IsRightContinuous.comp_min_const`).

A function is càdlàg iff it is right-continuous and has a left limit at every point
(`TauCeti.isCadlag_iff_forall`), and this condition at a given point only depends on the values of
the function on some lower ray `(-∞, k]`
(`TauCeti.exists_forall_eqOn_Iic_continuousWithinAt_and_tendsto_nhdsLT`). It can be tested after
composing with a map of closed range that induces the topology of its domain, for instance a closed
embedding (`Topology.IsInducing.isCadlag_comp_iff`). For functions into a product, it can be tested
on each coordinate (`TauCeti.isCadlag_pi_iff`), and a pair of càdlàg functions is càdlàg
(`IsCadlag.prodMk`).

A càdlàg path into a seminormed group is bounded in norm on compact sets
(`IsCadlag.exists_norm_le_of_isCompact`). In particular its norm is bounded on every `[⊥, t]`, on a
domain with a bottom element and compact intervals (`IsCadlag.bddAbove_norm_image_Iic`), where the
running supremum of its extended norm is finite (`IsCadlag.biSup_eNorm_lt_top`).

A càdlàg function into a preregular (R₁) space is continuous at `t` exactly when its left limit
there is inseparable from its value (`IsCadlag.inseparable_leftLim_iff`). A uniform bound on the
distance between two càdlàg functions on `(-∞, T]` also bounds the distance between their left
limits there (`IsCadlag.edist_leftLim_le`, `IsCadlag.dist_leftLim_le`).
Left limits commute with continuous functions of two càdlàg functions into a Hausdorff space, such
as their difference (`IsCadlag.leftLim_continuous_comp₂`).
Near `t`, a càdlàg function takes its values in every common neighbourhood of its value and of its
strict left limit at `t` (`IsCadlag.eventually_mem`).
For a càdlàg path into a regular space, its strict left limit converges from the right to `f x`
(`IsCadlag.tendsto_nhdsGT_leftLim`). Consequently, the first time at which a path or its left
limit enters a closed set is attained whenever the path is right-continuous at that infimum and the
entry set is nonempty and bounded below
(`IsClosed.csInf_mem_or_leftLim_mem_of_continuousWithinAt`). On a compact lower ray `(-∞, T]`, no
value or left limit of a càdlàg function into a linear order with closed upper and lower rays
reaches `ε` if and only if its values on `(-∞, T]` admit a uniform upper bound strictly below `ε`
(`IsCadlag.forall_lt_and_leftLim_lt_iff_exists_le`), yielding the conditionally complete supremum
criterion `IsCadlag.exists_le_or_le_leftLim_iff_le_sSup` and its complete-order form
`IsCadlag.exists_le_or_le_leftLim_iff_le_biSup`.

On a linear order which may have gaps, the left value of a function `f` at `s` is its limit along
`atTop` on `Iio s`. It lies in every closed set containing the values of `f` on some `[a, s)` with
`a < s` (`IsClosed.mem_of_tendsto_coe_Iio_atTop`), and the function of left values on `(a, b]`,
extended by zero, is left-continuous when `f` takes its values in a regular space
(`TauCeti.isLeftContinuous_indicator_Ioc_of_tendsto_coe_Iio_atTop`). A càdlàg path has a left value
at every time `s` (`IsCadlag.exists_forall_tendsto_coe_Iio_atTop`). `Function.leftLim` is a left
value when `s` has no predecessor (`IsCadlag.tendsto_coe_Iio_atTop_leftLim`), and the value of the
path at the predecessor of `s` is one otherwise. In a Hausdorff space there is no other left value,
unless there is no time before `s`.

A function which is bounded above on `(-∞, t]` and near `t` on the right is bounded above on
`(-∞, u]` for `u` near `t` on the right (`TauCeti.eventually_sup_mem_upperBounds_image_Iic`), so
this holds for a right-continuous function which is bounded above on `(-∞, t]`
(`IsRightContinuous.eventually_bddAbove_image_Iic`). The running supremum of a right-continuous
function is right-continuous (`IsRightContinuous.sSup_image_Iic`, and `IsRightContinuous.biSup_le`
for complete linear orders).

## Provenance

The following results come from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, by Rémy
Degenne:

* `IsRightContinuous.rightLim_eq` is adapted from the declaration of the same name in
  `BrownianMotion/FiniteVariation/StieltjesIntegral.lean`;
* `TauCeti.isCadlag_of_locallyFiniteOrder` is adapted from
  `BrownianMotion/FiniteVariation/Process.lean`.
-/

public section

open Filter Function Set TopologicalSpace
open scoped ENNReal Topology

/-- Right continuity at a bottom element of a partial order implies continuity there. -/
theorem ContinuousWithinAt.continuousAt_of_isBot {α β : Type*} [PartialOrder α]
    [TopologicalSpace α] [TopologicalSpace β] {f : α → β} {a : α}
    (hf : ContinuousWithinAt f (Ioi a) a) (ha : IsBot a) : ContinuousAt f a := by
  simpa [ha.Ici_eq, continuousWithinAt_univ] using continuousWithinAt_Ioi_iff_Ici.mp hf

namespace Monotone

/-- Every monotone right-continuous function from a linear order into a conditionally complete
linear order (both with the order topology) is càdlàg. -/
theorem isCadlag {α β : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    {f : α → β} (hf : Monotone f) (hrc : IsRightContinuous f) : IsCadlag f :=
  ⟨hrc, fun x ↦ ⟨_, hf.tendsto_nhdsLT x⟩⟩

/-- At a discontinuity `x` where a monotone natural-valued function is right-continuous and exceeds
some strictly earlier value by at most one, its left limit is one below its value at `x`. -/
theorem leftLim_add_one_eq_of_not_continuousAt {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] {f : α → ℕ} (hf : Monotone f)
    {x : α} (hrc : ContinuousWithinAt f (Ioi x) x) (hx : ¬ ContinuousAt f x)
    (hjump : ∃ s < x, f x ≤ f s + 1) :
    leftLim f x + 1 = f x := by
  obtain ⟨s, hsx, hfs⟩ := hjump
  have hr : rightLim f x = f x := (hf.continuousWithinAt_Ioi_iff_rightLim_eq).mp hrc
  have hne : leftLim f x ≠ f x := fun h ↦
    hx (hf.continuousAt_iff_leftLim_eq_rightLim.mpr (h.trans hr.symm))
  have hlt : leftLim f x < f x := lt_of_le_of_ne (hf.leftLim_le le_rfl) hne
  exact le_antisymm hlt (hfs.trans (Nat.add_le_add_right (hf.le_leftLim hsx) 1))

end Monotone

/-- If `f` is at most `b` on `Iic t` and at most `d` near `t` on the right, then `f` is at most
`b ⊔ d` on `Iic u` for every `u` near `t` on the right. -/
theorem TauCeti.eventually_sup_mem_upperBounds_image_Iic {α β : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [SemilatticeSup β] {f : α → β} {t : α} {b d : β}
    (hb : b ∈ upperBounds (f '' Iic t)) (hd : ∀ᶠ s in 𝓝[≥] t, f s ≤ d) :
    ∀ᶠ u in 𝓝[≥] t, b ⊔ d ∈ upperBounds (f '' Iic u) := by
  filter_upwards [((tendsto_const_pure.mono_right (pure_le_nhdsWithin self_mem_Ici)).Icc
    (tendsto_id (x := 𝓝[≥] t))).eventually hd.smallSets] with u hu
  refine forall_mem_image.2 fun s hs ↦ ?_
  rcases le_total s t with h | h
  · exact le_sup_of_le_left (hb (mem_image_of_mem f h))
  · exact le_sup_of_le_right (hu s ⟨h, hs⟩)

/-- If a right-continuous function is bounded above on `Iic t`, it is bounded above on `Iic u` for
every `u` near `t` on the right. -/
theorem IsRightContinuous.eventually_bddAbove_image_Iic {α β : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [SemilatticeSup β] [TopologicalSpace β]
    [BoundedLENhdsClass β] {f : α → β} (hf : IsRightContinuous f) {t : α}
    (hbdd : BddAbove (f '' Iic t)) :
    ∀ᶠ u in 𝓝[≥] t, BddAbove (f '' Iic u) := by
  obtain ⟨d, hd⟩ := (isRightContinuous_iff_continuousWithinAt_Ici.1 hf t).tendsto
    |>.isBoundedUnder_le.eventually_le
  obtain ⟨b, hb⟩ := hbdd
  exact (TauCeti.eventually_sup_mem_upperBounds_image_Iic hb hd).mono fun _ h ↦ ⟨_, h⟩

/-- The running supremum `t ↦ sSup (f '' Iic t)` of a right-continuous function is
right-continuous. No boundedness is needed: where `f` is unbounded above on `Iic t`, the supremum
takes the same junk value at all later times. -/
theorem IsRightContinuous.sSup_image_Iic {α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    {f : α → β} (hf : IsRightContinuous f) : IsRightContinuous fun t ↦ sSup (f '' Iic t) := by
  refine isRightContinuous_iff_continuousWithinAt_Ici.2 fun t ↦ ?_
  by_cases hbdd : BddAbove (f '' Iic t)
  swap
  · refine (continuousWithinAt_const (b := sSup (f '' Iic t))).congr_of_mem (fun u hu ↦ ?_)
      self_mem_Ici
    have hu' : ¬BddAbove (f '' Iic u) := fun h ↦
      hbdd (h.mono (image_mono (Iic_subset_Iic.2 hu)))
    rw [csSup_of_not_bddAbove hu', csSup_of_not_bddAbove hbdd]
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin, hf.eventually_bddAbove_image_Iic hbdd] with u hu hbu
    exact hc.trans_le <| csSup_le_csSup hbu (nonempty_Iic.image _)
      (image_mono (Iic_subset_Iic.2 hu))
  have hle : f t ≤ sSup (f '' Iic t) := le_csSup hbdd (mem_image_of_mem f self_mem_Iic)
  -- Near `t` on the right, `f` stays below a bound `d < c`: take `d` to be the upper end of a
  -- closed interval neighbourhood of `f t` below `c`.
  obtain ⟨x, d, -, hnhds, hsub⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (Iio_mem_nhds (hle.trans_lt hc))
  have hft := mem_of_mem_nhds hnhds
  have hdc : d < c := hsub (right_mem_Icc.2 (hft.1.trans hft.2))
  have hd : ∀ᶠ s in 𝓝[≥] t, f s ≤ d :=
    ((isRightContinuous_iff_continuousWithinAt_Ici.1 hf t).eventually hnhds).mono fun _ h ↦ h.2
  filter_upwards [TauCeti.eventually_sup_mem_upperBounds_image_Iic
    (fun _ h ↦ le_csSup hbdd h) hd] with u hu
  exact (csSup_le (nonempty_Iic.image _) hu).trans_lt (sup_lt_iff.2 ⟨hc, hdc⟩)

/-- The running supremum `t ↦ ⨆ s ≤ t, f s` of a right-continuous function with values in a
complete linear order is right-continuous. -/
theorem IsRightContinuous.biSup_le {α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β] {f : α → β}
    (hf : IsRightContinuous f) : IsRightContinuous fun t ↦ ⨆ s ≤ t, f s := by
  simpa only [sSup_image, mem_Iic] using hf.sSup_image_Iic

/-- The left value of a function at `s` lies in every closed set which contains the values of the
function on some `[a, s)` with `a < s`. -/
theorem IsClosed.mem_of_tendsto_coe_Iio_atTop {X Y : Type*} [LinearOrder X] [TopologicalSpace Y]
    {C : Set Y} (hC : IsClosed C) {f : X → Y} {a s : X} {y : Y} (has : a < s)
    (hf : Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 y)) (hfC : ∀ x ∈ Ico a s, f x ∈ C) : y ∈ C := by
  have : Nonempty (Iio s) := ⟨⟨a, has⟩⟩
  refine hC.mem_of_tendsto hf ?_
  filter_upwards [eventually_ge_atTop (⟨a, has⟩ : Iio s)] with x hx
  exact hfC x ⟨hx, x.property⟩

namespace TauCeti

/-- If `f'` is a function of left values on `(a, b]` of a function `f` into a regular space, then
`f'`, extended by zero, is left-continuous. -/
theorem isLeftContinuous_indicator_Ioc_of_tendsto_coe_Iio_atTop {X Y : Type*} [LinearOrder X]
    [TopologicalSpace X] [ClosedIicTopology X] [TopologicalSpace Y] [RegularSpace Y] [Zero Y]
    {f f' : X → Y} {a b : X}
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) :
    IsLeftContinuous ((Ioc a b).indicator f') := by
  intro s
  have hzero {x : X} (hx : x ∉ Ioc a b) : (Ioc a b).indicator f' x = 0 := indicator_of_notMem hx _
  obtain hsa | has := le_or_gt s a
  · refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (hzero fun h ↦ h.1.not_ge hsa)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hzero fun h ↦ (h.1.trans hx).not_ge hsa
  obtain hbs | hsb := lt_or_ge b s
  · refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (hzero fun h ↦ h.2.not_gt hbs)
    filter_upwards [Ioo_mem_nhdsLT hbs] with x hx
    exact hzero fun h ↦ h.2.not_gt hx.1
  have hs : s ∈ Ioc a b := ⟨has, hsb⟩
  have : Nonempty (Iio s) := ⟨⟨a, has⟩⟩
  rw [ContinuousWithinAt, indicator_of_mem hs]
  refine (closed_nhds_basis (f' s)).tendsto_right_iff.2 fun V ⟨hV, hVc⟩ ↦ ?_
  -- On `(c, s)` the path stays in the closed set `V`, hence so do its left values.
  obtain ⟨c, hc⟩ := mem_atTop_sets.1 (hf' s hs hV)
  filter_upwards [Ioo_mem_nhdsLT (max_lt has c.property)] with x hx
  have hxab : x ∈ Ioc a b := ⟨(le_max_left _ _).trans_lt hx.1, hx.2.le.trans hsb⟩
  rw [indicator_of_mem hxab]
  exact hVc.mem_of_tendsto_coe_Iio_atTop ((le_max_right _ _).trans_lt hx.1) (hf' x hxab)
    fun y hy ↦ hc ⟨y, hy.2.trans hx.2⟩ hy.1

/-- A single step, with the right-hand value at the jump, is càdlàg. -/
theorem isCadlag_ite_le {ι E : Type*} [LinearOrder ι] [TopologicalSpace ι]
    [OrderClosedTopology ι] [TopologicalSpace E] (a : ι) (x y : E) :
    IsCadlag (fun t => if a ≤ t then x else y) := by
  constructor
  · intro t
    by_cases hat : a ≤ t
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [hat.trans (le_of_lt hs), hat]
    · apply tendsto_const_nhds.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge hat))] with s hs
      simp [not_le.mpr hs, hat]
  · intro t
    by_cases hat : a < t
    · refine ⟨x, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hat)] with s hs
      simp [hs.le]
    · refine ⟨y, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [not_le.mpr (hs.trans_le (le_of_not_gt hat))]

/-- Restricting a process to a set `s` of sample points preserves the càdlàg property of the path at
`ω`, which only needs to be known if `ω ∈ s`: outside `s` the restricted path is zero. -/
theorem isCadlag_indicator {ι Ω E : Type*} [Preorder ι] [TopologicalSpace ι] [TopologicalSpace E]
    [Zero E] {X : ι → Ω → E} {s : Set Ω} {ω : Ω} (hX : ω ∈ s → IsCadlag (X · ω)) :
    IsCadlag (fun t ↦ s.indicator (X t) ω) := by
  by_cases hω : ω ∈ s
  · simpa only [indicator_of_mem hω] using hX hω
  · simpa only [indicator_of_notMem hω] using IsCadlag.const

/-- A function is càdlàg iff at every point it is right-continuous and has a left limit. -/
theorem isCadlag_iff_forall {X Y : Type*} [Preorder X] [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} :
    IsCadlag f ↔ ∀ a, ContinuousWithinAt f (Ioi a) a ∧ ∃ l, Tendsto f (𝓝[<] a) (𝓝 l) :=
  ⟨fun hf a ↦ ⟨hf.isRightContinuous a, hf.tendsto_nhdsLT a⟩,
    fun hf ↦ ⟨fun a ↦ (hf a).1, fun a ↦ (hf a).2⟩⟩

/-- A function into a product, of any number of factors, is càdlàg iff all its coordinates are. -/
theorem isCadlag_pi_iff {X ι : Type*} {Y : ι → Type*} [Preorder X] [TopologicalSpace X]
    [∀ i, TopologicalSpace (Y i)] {f : X → ∀ i, Y i} :
    IsCadlag f ↔ ∀ i, IsCadlag fun a ↦ f a i := by
  refine ⟨fun h i ↦ h.continuous_comp (continuous_apply i), fun h ↦
    ⟨fun a ↦ continuousWithinAt_pi.2 fun i ↦ (h i).isRightContinuous a, fun a ↦ ?_⟩⟩
  choose l hl using fun i ↦ (h i).tendsto_nhdsLT a
  exact ⟨l, tendsto_pi_nhds.2 hl⟩

/-- Right continuity and the existence of a left limit at `a` only depend on the values of the
function on some lower ray `(-∞, k]`, which does not depend on the function. -/
theorem exists_forall_eqOn_Iic_continuousWithinAt_and_tendsto_nhdsLT {X Y : Type*} [Preorder X]
    [TopologicalSpace X] [BoundedLENhdsClass X] [TopologicalSpace Y] (a : X) :
    ∃ k, ∀ f g : X → Y, EqOn f g (Iic k) →
      (ContinuousWithinAt f (Ioi a) a ∧ ∃ l, Tendsto f (𝓝[<] a) (𝓝 l)) →
        ContinuousWithinAt g (Ioi a) a ∧ ∃ l, Tendsto g (𝓝[<] a) (𝓝 l) := by
  refine (isBounded_le_nhds a).imp fun k hk f g hfg ⟨hr, l, hl⟩ ↦ ?_
  have h : f =ᶠ[𝓝 a] g := eventuallyEq_of_mem hk hfg
  exact ⟨hr.congr_of_eventuallyEq (nhdsWithin_le_nhds h.symm) h.symm.eq_of_nhds,
    l, hl.congr' (nhdsWithin_le_nhds h)⟩

/-- A function into a discrete space is right-continuous exactly when, at each point, it
eventually takes its value there on the right. -/
theorem isRightContinuous_iff_eventually_eq {X Y : Type*} [TopologicalSpace X] [Preorder X]
    [TopologicalSpace Y] [DiscreteTopology Y] {f : X → Y} :
    IsRightContinuous f ↔ ∀ a, ∀ᶠ x in 𝓝[>] a, f x = f a := by
  simp only [IsRightContinuous, ContinuousWithinAt, nhds_discrete, tendsto_pure]

/-- On a locally finite linear order with its order topology, such as `ℕ`, every function is
càdlàg. -/
theorem isCadlag_of_locallyFiniteOrder {ι E : Type*} [LinearOrder ι] [LocallyFiniteOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] [TopologicalSpace E] (f : ι → E) : IsCadlag f := by
  let := LinearLocallyFiniteOrder.succOrder ι
  let := LinearLocallyFiniteOrder.predOrder ι
  have : DiscreteTopology ι := .of_predOrder_succOrder
  exact continuous_of_discreteTopology.isCadlag

/-- A function is right-continuous if it is right-continuous at every point `t` which has a point
`T` after it. -/
theorem isRightContinuous_of_forall_lt {X Y : Type*} [TopologicalSpace X] [Preorder X]
    [TopologicalSpace Y] {f : X → Y} (h : ∀ ⦃t T⦄, t < T → ContinuousWithinAt f (Ioi t) t) :
    IsRightContinuous f := by
  intro t
  by_cases ht : IsMax t
  · simp [ht.Ioi_eq, ContinuousWithinAt]
  · obtain ⟨T, hT⟩ := not_isMax_iff.1 ht
    exact h hT

/-- A function that agrees on every lower ray `(-∞, b]` with some right-continuous function, which
may depend on `b`, is right-continuous. -/
theorem isRightContinuous_of_forall_exists_eqOn_Iic {X Y : Type*} [LinearOrder X]
    [TopologicalSpace X] [ClosedIciTopology X] [TopologicalSpace Y] {f : X → Y}
    (h : ∀ b, ∃ g, IsRightContinuous g ∧ EqOn f g (Iic b)) : IsRightContinuous f :=
  isRightContinuous_of_forall_lt fun a b hab ↦ by
    obtain ⟨g, hg, hfg⟩ := h b
    exact (hg a).congr_of_eventuallyEq
      (mem_nhdsWithin_of_mem_nhds (mem_of_superset (Iic_mem_nhds hab) hfg)) (hfg hab.le)

/-- A function that agrees on every lower ray `(-∞, b]` with some càdlàg function, which may depend
on `b`, is càdlàg. -/
theorem isCadlag_of_forall_exists_eqOn_Iic {X Y : Type*} [LinearOrder X] [TopologicalSpace X]
    [ClosedIciTopology X] [TopologicalSpace Y] {f : X → Y}
    (h : ∀ b, ∃ g, IsCadlag g ∧ EqOn f g (Iic b)) : IsCadlag f where
  isRightContinuous := isRightContinuous_of_forall_exists_eqOn_Iic fun b ↦
    (h b).imp fun _ hg ↦ hg.imp_left IsCadlag.isRightContinuous
  tendsto_nhdsLT a := by
    obtain ⟨g, hg, hfg⟩ := h a
    obtain ⟨l, hl⟩ := hg.tendsto_nhdsLT a
    exact ⟨l, hl.congr' (eventually_nhdsWithin_of_forall fun x hx ↦
      (hfg (mem_Iio.mp hx).le).symm)⟩

end TauCeti

/-- If `f` induces the topology of its domain and has closed range, for instance if `f` is a closed
embedding, then a function is càdlàg exactly when its composition with `f` is. -/
theorem Topology.IsInducing.isCadlag_comp_iff {X Y Z : Type*} [TopologicalSpace X]
    [Preorder X] [TopologicalSpace Y] [TopologicalSpace Z] {f : Y → Z} (hf : IsInducing f)
    (hr : IsClosed (range f)) {x : X → Y} : IsCadlag (f ∘ x) ↔ IsCadlag x := by
  refine ⟨fun h ↦ ⟨fun a ↦ hf.continuousWithinAt_iff.2 (h.isRightContinuous a),
    fun a ↦ ?_⟩, fun h ↦ h.continuous_comp hf.continuous⟩
  obtain ⟨l, hl⟩ := h.tendsto_nhdsLT a
  rcases (𝓝[<] a).eq_or_neBot with ha | ha
  · exact ⟨x a, by simp [ha]⟩
  -- The left limit of `f ∘ x` lies in the closed range of `f`.
  obtain ⟨y, rfl⟩ := hr.mem_of_tendsto hl (.of_forall fun t ↦ mem_range_self (x t))
  exact ⟨y, hf.tendsto_nhds_iff.2 hl⟩

/-- A right-continuous function into a discrete space is constant on a right neighbourhood of
each point. -/
theorem IsRightContinuous.eventually_eq {X Y : Type*} [TopologicalSpace X] [Preorder X]
    [TopologicalSpace Y] [DiscreteTopology Y] {f : X → Y} (hf : IsRightContinuous f) (a : X) :
    ∀ᶠ x in 𝓝[>] a, f x = f a :=
  TauCeti.isRightContinuous_iff_eventually_eq.1 hf a

/-- Precomposing a right-continuous function with a right-continuous monotone time change preserves
right continuity. -/
theorem IsRightContinuous.comp_monotone {α β Y : Type*} [Preorder α] [TopologicalSpace α]
    [PartialOrder β] [TopologicalSpace β] [TopologicalSpace Y]
    {f : β → Y} {g : α → β} (hf : IsRightContinuous f) (hg : Monotone g)
    (hgc : IsRightContinuous g) : IsRightContinuous (f ∘ g) := by
  intro a
  exact (continuousWithinAt_Ioi_iff_Ici.mp (hf (g a))).comp (hgc a)
    (fun _ h ↦ hg h.le)

/-- A right-continuous function is equal to its right limit. -/
theorem IsRightContinuous.rightLim_eq {X Y : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : IsRightContinuous f) :
    f.rightLim = f :=
  funext fun x ↦ (continuousWithinAt_Ioi_iff_Ici.1 (hf x)).rightLim_eq

/-- A function `g` with `d(g a, g b) ^ 2 ≤ (f b - f a) (h b - h a)` for `a ≤ b`, with `f` and `h`
right-continuous, is right-continuous. -/
theorem IsRightContinuous.of_sq_dist_le {ι E : Type*} [Preorder ι] [TopologicalSpace ι]
    [PseudoMetricSpace E] {f h : ι → ℝ} {g : ι → E} (hf : IsRightContinuous f)
    (hh : IsRightContinuous h)
    (hg : ∀ a b, a ≤ b → dist (g a) (g b) ^ 2 ≤ (f b - f a) * (h b - h a)) :
    IsRightContinuous g := by
  intro a
  have h0 : Tendsto (fun x ↦ (f x - f a) * (h x - h a)) (𝓝[>] a) (𝓝 0) := by
    simpa using ((hf a).sub_const (f a)).mul ((hh a).sub_const (h a))
  refine TauCeti.tendsto_of_dist_pow_le_of_tendsto_zero (n := 2) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [dist_comm]
  exact hg a x (le_of_lt hx)

/-- Stopping a right-continuous path at a deterministic horizon preserves right continuity. -/
theorem IsRightContinuous.comp_min_const {X Y : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderClosedTopology X] [TopologicalSpace Y] {f : X → Y} (hf : IsRightContinuous f) (u : X) :
    IsRightContinuous fun t ↦ f (min t u) :=
  hf.comp_monotone (monotone_id.min monotone_const)
    (continuous_id.min continuous_const).isRightContinuous

/-- A function whose increments are bounded by those of a right-continuous real function `g`, in the
sense that `dist (f x) (f y) ≤ g y - g x` for `x ≤ y`, is right-continuous. -/
theorem IsRightContinuous.of_dist_le_sub {α E : Type*} [Preorder α] [TopologicalSpace α]
    [PseudoMetricSpace E] {f : α → E} {g : α → ℝ} (hg : IsRightContinuous g)
    (h : ∀ x y, x ≤ y → dist (f x) (f y) ≤ g y - g x) : IsRightContinuous f := by
  intro a
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (g := fun x ↦ g x - g a)
    (.of_forall fun x ↦ dist_nonneg) ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [dist_comm]
    exact h a x (le_of_lt hx)
  · simpa using (hg a).tendsto.sub_const (g a)

namespace IsCadlag

/-- A pair of càdlàg functions is càdlàg. -/
theorem prodMk {X Y Z : Type*} [Preorder X] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} {g : X → Z} (hf : IsCadlag f) (hg : IsCadlag g) :
    IsCadlag fun a ↦ (f a, g a) :=
  hf.continuous_comp₂ hg (φ := Prod.mk) (by fun_prop)

/-- The left limit of a càdlàg function at `t` is inseparable from its value there exactly when the
function is continuous at `t`. -/
theorem inseparable_leftLim_iff {X Y : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] [TopologicalSpace Y] [R1Space Y] {f : X → Y} (hf : IsCadlag f) {t : X} :
    Inseparable (f.leftLim t) (f t) ↔ ContinuousAt f t := by
  rw [continuousAt_iff_continuous_left'_right', and_iff_left (hf.isRightContinuous t),
    ContinuousWithinAt]
  rcases eq_or_neBot (𝓝[<] t) with hbot | hbot
  · simp [hbot, leftLim_eq_of_eq_bot _ hbot, Inseparable.refl]
  · exact ⟨fun h ↦ h.nhds_eq ▸ hf.tendsto_nhdsLT_leftLim t, fun h ↦ h.inseparable_leftLim⟩

/-- A uniform bound on the extended distance also bounds the extended distance between
corresponding left limits. -/
theorem edist_leftLim_le {X E : Type*} [LinearOrder X] [TopologicalSpace X] [OrderTopology X]
    [PseudoEMetricSpace E] {f g : X → E} (hf : IsCadlag f) (hg : IsCadlag g) {T : X} {C : ℝ≥0∞}
    (h : ∀ s ≤ T, edist (f s) (g s) ≤ C) {t : X} (ht : t ≤ T) :
    edist (f.leftLim t) (g.leftLim t) ≤ C :=
  TauCeti.edist_leftLim_le (hf.tendsto_nhdsLT t) (hg.tendsto_nhdsLT t)
    (eventually_nhdsWithin_of_forall fun s hs ↦ h s (le_trans hs ht))

/-- A uniform distance bound also bounds the distance between corresponding left limits. -/
theorem dist_leftLim_le {X E : Type*} [LinearOrder X] [TopologicalSpace X] [OrderTopology X]
    [PseudoMetricSpace E] {f g : X → E} (hf : IsCadlag f) (hg : IsCadlag g) {T : X} {C : ℝ}
    (h : ∀ s ≤ T, dist (f s) (g s) ≤ C) {t : X} (ht : t ≤ T) :
    dist (f.leftLim t) (g.leftLim t) ≤ C :=
  TauCeti.dist_leftLim_le (hf.tendsto_nhdsLT t) (hg.tendsto_nhdsLT t)
    (eventually_nhdsWithin_of_forall fun s hs ↦ h s (le_trans hs ht))

/-- The left limits of a continuous function of two càdlàg functions, with values in a Hausdorff
space, are its values at their left limits. -/
theorem leftLim_continuous_comp₂ {X Y Z T : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace T] [T2Space T]
    {f : X → Y} {g : X → Z} (hf : IsCadlag f) (hg : IsCadlag g) {φ : Y → Z → T}
    (hφ : Continuous fun p : Y × Z ↦ φ p.1 p.2) (t : X) :
    leftLim (fun s ↦ φ (f s) (g s)) t = φ (f.leftLim t) (g.leftLim t) := by
  rcases eq_or_neBot (𝓝[<] t) with hbot | hbot
  · simp only [leftLim_eq_of_eq_bot _ hbot]
  · exact leftLim_eq_of_tendsto ((hφ.tendsto (f.leftLim t, g.leftLim t)).comp
      ((hf.tendsto_nhdsLT_leftLim t).prodMk_nhds (hg.tendsto_nhdsLT_leftLim t)))

/-- Along times approaching `x` strictly from the right, the strict left limit of a càdlàg
function into a regular space converges to `f x`. -/
theorem tendsto_nhdsGT_leftLim {X Y : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] [TopologicalSpace Y] [RegularSpace Y] {f : X → Y} (hf : IsCadlag f)
    (x : X) : Tendsto f.leftLim (𝓝[>] x) (𝓝 (f x)) :=
  (hf.isRightContinuous x).tendsto.leftLim_nhdsGT

/-- At a time `s` without predecessor, for instance at any time of a densely ordered time set, the
limit of a càdlàg path along the times strictly before `s` is its limit from the left. -/
theorem tendsto_coe_Iio_atTop_leftLim {X Y : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] [TopologicalSpace Y] {f : X → Y} (hf : IsCadlag f) (s : X)
    (hs : Order.IsSuccPrelimit s := by exact .of_dense _) :
    Tendsto (fun v : Iio s ↦ f v) atTop (𝓝 (f.leftLim s)) :=
  (tendsto_comp_coe_Iio_atTop hs).2 (hf.tendsto_nhdsLT_leftLim s)

/-- A càdlàg function into a seminormed group is bounded in norm on every compact set. -/
theorem exists_norm_le_of_isCompact {X E : Type*} [LinearOrder X] [TopologicalSpace X]
    [SeminormedAddGroup E] {f : X → E} (hf : IsCadlag f) {s : Set X} (hs : IsCompact s) :
    ∃ C, ∀ x ∈ s, ‖f x‖ ≤ C := by
  simpa only [forall_mem_image] using
    (isBounded_image_of_isCadlag_of_isCompact hf hs).exists_norm_le

/-- A càdlàg path has a left value `f' s` at every time `s`, that is, a limit along `atTop` on
`Iio s`, and `f'` can be chosen so that at every `s` Mathlib's `Function.leftLim` is `f s` or `f'
s`. The statement does not say which of the two it is, nor that `f' s` is the value at the
predecessor of `s` when there is one. The latter holds in a Hausdorff space, where that value is the
only limit.
-/
theorem exists_forall_tendsto_coe_Iio_atTop {X Y : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] [TopologicalSpace Y] {f : X → Y} (hf : IsCadlag f) :
    ∃ f' : X → Y, (∀ s, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) ∧
      ∀ s, f.leftLim s = f s ∨ f.leftLim s = f' s := by
  suffices ∀ s, ∃ y, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 y) ∧
      (f.leftLim s = f s ∨ f.leftLim s = y) by
    choose f' h using this
    exact ⟨f', fun s ↦ (h s).1, fun s ↦ (h s).2⟩
  intro s
  by_cases hs : Order.IsSuccPrelimit s
  · exact ⟨f.leftLim s, hf.tendsto_coe_Iio_atTop_leftLim s hs, .inr rfl⟩
  · obtain ⟨x, hx⟩ := Order.not_isSuccPrelimit_iff.1 hs
    exact ⟨f x, hx.tendsto_coe_Iio_atTop f,
      .inl (leftLim_eq_of_eq_bot f (nhdsLT_eq_bot_iff.2 (.inr ⟨x, hx⟩)))⟩

/-- Precomposing a càdlàg function with a continuous monotone map gives a càdlàg function. -/
theorem comp_monotone {α β Y : Type*} [LinearOrder α] [TopologicalSpace α] [ClosedIicTopology α]
    [PartialOrder β] [TopologicalSpace β] [TopologicalSpace Y]
    {f : β → Y} {g : α → β} (hf : IsCadlag f) (hg : Monotone g) (hgc : Continuous g) :
    IsCadlag (f ∘ g) where
  isRightContinuous := hf.isRightContinuous.comp_monotone hg hgc.isRightContinuous
  tendsto_nhdsLT t := hg.exists_tendsto_comp_nhdsLT hgc.continuousWithinAt.tendsto
    (fun _ hs ↦ hg hs.le) (hf.tendsto_nhdsLT (g t))

/-- Precomposing a càdlàg function with a càdlàg monotone map gives a càdlàg function. The map may
jump, but it must be monotone: a continuous map oscillating around a jump time of the function can
destroy the left limits. -/
theorem comp_isCadlag_of_monotone {α β Y : Type*} [LinearOrder α] [TopologicalSpace α]
    [ClosedIicTopology α] [PartialOrder β] [TopologicalSpace β] [ClosedIciTopology β]
    [TopologicalSpace Y] {f : β → Y} {g : α → β} (hf : IsCadlag f) (hg : Monotone g)
    (hgc : IsCadlag g) : IsCadlag (f ∘ g) where
  isRightContinuous := hf.isRightContinuous.comp_monotone hg hgc.isRightContinuous
  tendsto_nhdsLT t := by
    obtain ⟨a, ha⟩ := hgc.tendsto_nhdsLT t
    rcases (𝓝[<] t).eq_or_neBot with ht | _
    · exact ⟨f a, by simp [ht]⟩
    refine hg.exists_tendsto_comp_nhdsLT ha (fun s hs ↦ ?_) (hf.tendsto_nhdsLT a)
    exact ge_of_tendsto ha (by filter_upwards [Ioo_mem_nhdsLT hs] with u hu using hg hu.1.le)

/-- Stopping a càdlàg path at a deterministic horizon preserves the càdlàg property. -/
theorem comp_min_const {X Y : Type*} [LinearOrder X] [TopologicalSpace X] [OrderClosedTopology X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsCadlag f) (u : X) :
    IsCadlag (fun t => f (min t u)) :=
  hf.comp_monotone (monotone_id.min monotone_const) (continuous_id.min continuous_const)

/-- Extending a càdlàg function on a closed interval by its endpoint values gives a càdlàg
function. -/
protected theorem IccExtend {X Y : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderClosedTopology X] [TopologicalSpace Y] {a b : X} (h : a ≤ b) {f : Icc a b → Y}
    (hf : IsCadlag f) : IsCadlag (IccExtend h f) :=
  hf.comp_monotone (monotone_projIcc h) TauCeti.continuous_projIcc'

/-- The norm of a càdlàg function is bounded on every `[⊥, t]`, if these intervals are compact. -/
theorem bddAbove_norm_image_Iic {X E : Type*} [LinearOrder X] [OrderBot X] [TopologicalSpace X]
    [CompactIccSpace X] [SeminormedAddCommGroup E] {f : X → E} (hf : IsCadlag f) (t : X) :
    BddAbove ((fun s ↦ ‖f s‖) '' Iic t) :=
  let ⟨C, hC⟩ := hf.exists_norm_le_of_isCompact TauCeti.isCompact_Iic
  ⟨C, forall_mem_image.2 hC⟩

/-- The running supremum of the extended norm of a càdlàg function is finite, if the intervals
`[⊥, t]` are compact. -/
theorem biSup_eNorm_lt_top {X E : Type*} [LinearOrder X] [OrderBot X] [TopologicalSpace X]
    [CompactIccSpace X] [SeminormedAddGroup E] {f : X → E} (hf : IsCadlag f) (t : X) :
    ⨆ s ≤ t, ‖f s‖ₑ < ⊤ := by
  obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hf
    (TauCeti.isCompact_Iic (a := t))).exists_norm_le
  refine (iSup₂_le fun s hs ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := C))
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC _ (mem_image_of_mem f hs))

/-- Precomposing a càdlàg function with a continuous strictly increasing map gives a càdlàg
function. The proof is adapted from `BGW.Skorokhod.isCadlag_comp_timeChange` of
random-trees-lean. -/
theorem comp_strictMono {α β Y : Type*} [Preorder α] [TopologicalSpace α]
    [Preorder β] [TopologicalSpace β] [TopologicalSpace Y]
    {f : β → Y} {g : α → β} (hf : IsCadlag f) (hg : StrictMono g) (hgc : Continuous g) :
    IsCadlag (f ∘ g) where
  isRightContinuous t :=
    (hf.isRightContinuous (g t)).comp hgc.continuousWithinAt hg.mapsTo_Ioi
  tendsto_nhdsLT t := by
    obtain ⟨a, ha⟩ := hf.tendsto_nhdsLT (g t)
    exact ⟨a, ha.comp (hgc.continuousWithinAt.tendsto_nhdsWithin hg.mapsTo_Iio)⟩

/-- Concatenation at `s` of two càdlàg functions on a canonically ordered domain with continuous
truncated subtraction (such as the half-line `ℝ≥0`) is càdlàg: following `f` before `s` and `g`
restarted at `s` gives a càdlàg function. -/
theorem ite_lt_tsub {α E : Type*} [AddCommMonoid α] [LinearOrder α] [CanonicallyOrderedAdd α]
    [Sub α] [OrderedSub α] [AddLeftReflectLE α] [TopologicalSpace α] [OrderTopology α]
    [ContinuousSub α] [TopologicalSpace E] {f g : α → E} (hf : IsCadlag f) (hg : IsCadlag g)
    (s : α) : IsCadlag fun t ↦ if t < s then f t else g (t - s) where
  isRightContinuous t := by
    by_cases hts : t < s
    · refine (hf.isRightContinuous t).congr_of_eventuallyEq ?_ (by simp [hts])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hts)] with w hw
      simp [mem_Iio.1 hw]
    · have hst : s ≤ t := not_lt.1 hts
      have hmaps : MapsTo (· - s) (Ioi t) (Ioi (t - s)) := fun w hw ↦
        tsub_lt_tsub_right_of_le hst hw
      have hc : Continuous fun w : α ↦ w - s := continuous_id.sub continuous_const
      have h := ContinuousWithinAt.comp (g := g) (f := fun w : α ↦ w - s)
        (hg.isRightContinuous (t - s)) hc.continuousWithinAt hmaps
      refine h.congr (fun w hw ↦ ?_) (by simp [hts])
      simp [not_lt.2 (hst.trans (le_of_lt hw))]
  tendsto_nhdsLT t := by
    by_cases hts : t ≤ s
    · obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT t
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      simp [(mem_Iio.1 hw).trans_le hts]
    · have hst : s < t := not_le.1 hts
      obtain ⟨l, hl⟩ := hg.tendsto_nhdsLT (t - s)
      have hmaps : MapsTo (· - s) (Iio t) (Iio (t - s)) := fun w hw ↦ by
        rcases le_total w s with hws | hsw
        · simpa [tsub_eq_zero_of_le hws] using tsub_pos_of_lt hst
        · exact tsub_lt_tsub_right_of_le hsw hw
      have hc : Continuous fun w : α ↦ w - s := continuous_id.sub continuous_const
      refine ⟨l, (hl.comp (hc.continuousWithinAt.tendsto_nhdsWithin hmaps)).congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hst] with w hw
      simp [not_lt.2 hw.1.le]

/-- On a compact lower ray `(-∞, T]`, no value or strict left limit of a càdlàg function into a
linear order with closed upper and lower rays reaches `ε` if and only if its values on `(-∞, T]`
admit a uniform upper bound strictly below `ε`. -/
theorem forall_lt_and_leftLim_lt_iff_exists_le {X α : Type*}
    [LinearOrder X] [TopologicalSpace X] [OrderTopology X]
    [LinearOrder α] [TopologicalSpace α] [ClosedIciTopology α] [ClosedIicTopology α]
    {g : X → α} (hg : IsCadlag g) {T : X} (hT : IsCompact (Iic T)) (ε : α) :
    (∀ t ≤ T, g t < ε ∧ g.leftLim t < ε) ↔ ∃ c < ε, ∀ t ≤ T, g t ≤ c := by
  constructor
  · intro hlt
    have hc_ex (t : Iic T) :
        ∃ c < ε, Iic c ∈ 𝓝 (g t.val) ∧ Iic c ∈ 𝓝 (g.leftLim t.val) := by
      have hm_lt : max (g t.val) (g.leftLim t.val) < ε :=
        max_lt (hlt t.val t.property).1 (hlt t.val t.property).2
      by_cases hbet : ∃ c, max (g t.val) (g.leftLim t.val) < c ∧ c < ε
      · obtain ⟨c, hc_gt, hc_lt⟩ := hbet
        exact ⟨c, hc_lt,
          mem_of_superset (Iio_mem_nhds ((le_max_left _ _).trans_lt hc_gt)) Iio_subset_Iic_self,
          mem_of_superset (Iio_mem_nhds ((le_max_right _ _).trans_lt hc_gt)) Iio_subset_Iic_self⟩
      · have hsub : Iio ε ⊆ Iic (max (g t.val) (g.leftLim t.val)) := fun y hy =>
          not_lt.mp fun hy_gt => hbet ⟨y, hy_gt, hy⟩
        exact ⟨max (g t.val) (g.leftLim t.val), hm_lt,
          mem_of_superset (Iio_mem_nhds (hlt t.val t.property).1) hsub,
          mem_of_superset (Iio_mem_nhds (hlt t.val t.property).2) hsub⟩
    choose c hc_lt hc_val hc_lim using hc_ex
    have hnhds (t : Iic T) : {x | g x ≤ c t} ∈ 𝓝 t.val := by
      rw [← nhdsLT_sup_nhdsGE t.val, mem_sup]
      refine ⟨(hg.tendsto_nhdsLT_leftLim t.val).eventually (hc_lim t),
        (isRightContinuous_iff_continuousWithinAt_Ici.mp hg.isRightContinuous t.val).eventually
          (hc_val t)⟩
    choose U hU_sub hU_open htU using fun t => mem_nhds_iff.mp (hnhds t)
    obtain ⟨F, hF⟩ := hT.elim_finite_subcover U hU_open fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, htU ⟨x, hx⟩⟩
    let i₀ : Iic T := ⟨T, le_rfl⟩
    let F' : Finset (Iic T) := insert i₀ F
    have hF'_ne : F'.Nonempty := Finset.insert_nonempty i₀ F
    refine ⟨F'.sup' hF'_ne c, (Finset.sup'_lt_iff hF'_ne).mpr fun i _ => hc_lt i,
      fun x hx => ?_⟩
    obtain ⟨i, hiF, hxi⟩ := mem_iUnion₂.mp (hF hx)
    exact (hU_sub i hxi).trans (Finset.le_sup' c (Finset.mem_insert_of_mem hiF))
  · rintro ⟨c, hc_lt, hg_le⟩ t ht
    exact ⟨(hg_le t ht).trans_lt hc_lt,
      (TauCeti.leftLim_le_of_forall_le fun s hs => hg_le s (hs.trans ht)).trans_lt hc_lt⟩

/-- On a compact lower ray `(-∞, T]`, a càdlàg function into a conditionally complete linear order
with closed upper and lower rays whose values on `(-∞, T]` are bounded above reaches `ε` in value
or left limit at some time `t ≤ T` if and only if the supremum of its values up to `T` is at
least `ε`. -/
theorem exists_le_or_le_leftLim_iff_le_sSup {X α : Type*}
    [LinearOrder X] [TopologicalSpace X] [OrderTopology X]
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α]
    [ClosedIciTopology α] [ClosedIicTopology α]
    {g : X → α} (hg : IsCadlag g) {T : X} (hT : IsCompact (Iic T))
    (hbdd : BddAbove (g '' Iic T)) (ε : α) :
    (∃ t ≤ T, ε ≤ g t ∨ ε ≤ g.leftLim t) ↔ ε ≤ sSup (g '' Iic T) := by
  rw [← not_iff_not]
  push Not
  rw [hg.forall_lt_and_leftLim_lt_iff_exists_le hT]
  refine ⟨fun ⟨c, hc, hle⟩ => (csSup_le (nonempty_Iic.image g) ?_).trans_lt hc,
    fun h => ⟨sSup (g '' Iic T), h, fun t ht => le_csSup hbdd ⟨t, ht, rfl⟩⟩⟩
  rintro _ ⟨t, ht, rfl⟩
  exact hle t ht

/-- On a compact lower ray `(-∞, T]`, a càdlàg function into a complete linear order with closed
upper and lower rays reaches `ε` in value or left limit at some time `t ≤ T` if and only if the
supremum of its values up to `T` is at least `ε`. -/
theorem exists_le_or_le_leftLim_iff_le_biSup {X α : Type*}
    [LinearOrder X] [TopologicalSpace X] [OrderTopology X]
    [CompleteLinearOrder α] [TopologicalSpace α] [ClosedIciTopology α] [ClosedIicTopology α]
    {g : X → α} (hg : IsCadlag g) {T : X} (hT : IsCompact (Iic T)) (ε : α) :
    (∃ t ≤ T, ε ≤ g t ∨ ε ≤ g.leftLim t) ↔ ε ≤ ⨆ t ≤ T, g t := by
  simpa only [sSup_image, mem_Iic] using
    hg.exists_le_or_le_leftLim_iff_le_sSup hT (OrderTop.bddAbove _) ε

/-- Near `t`, a càdlàg function takes its values in every common neighbourhood of its value and of
its strict left limit at `t`. -/
theorem eventually_mem {X Y : Type*} [LinearOrder X] [TopologicalSpace X] [OrderTopology X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsCadlag f) {t : X} {U : Set Y}
    (hl : U ∈ 𝓝 (f.leftLim t)) (hr : U ∈ 𝓝 (f t)) : ∀ᶠ s in 𝓝 t, f s ∈ U := by
  rw [← nhdsLT_sup_nhdsGE, eventually_sup]
  exact ⟨hf.tendsto_nhdsLT_leftLim t hl,
    continuousWithinAt_Ioi_iff_Ici.1 (hf.isRightContinuous t) hr⟩

end IsCadlag

/-- For a path into a regular space that is right-continuous at the infimum `s` of times at which
either the path or its strict left limit lies in a closed set `C`, `s` itself belongs to that entry
set whenever it is nonempty and bounded below. -/
theorem IsClosed.csInf_mem_or_leftLim_mem_of_continuousWithinAt {X Y : Type*}
    [ConditionallyCompleteLinearOrder X] [TopologicalSpace X] [OrderTopology X]
    [TopologicalSpace Y] [RegularSpace Y] {C : Set Y} (hC : IsClosed C) {f : X → Y}
    (hf : ContinuousWithinAt f (Ioi (sInf {t | f t ∈ C ∨ f.leftLim t ∈ C}))
      (sInf {t | f t ∈ C ∨ f.leftLim t ∈ C}))
    (hne : {t | f t ∈ C ∨ f.leftLim t ∈ C}.Nonempty)
    (hbdd : BddBelow {t | f t ∈ C ∨ f.leftLim t ∈ C}) :
    f (sInf {t | f t ∈ C ∨ f.leftLim t ∈ C}) ∈ C ∨
      f.leftLim (sInf {t | f t ∈ C ∨ f.leftLim t ∈ C}) ∈ C := by
  let A := {t | f t ∈ C ∨ f.leftLim t ∈ C}
  let s := sInf A
  by_contra hs
  have hfs : f s ∈ Cᶜ := fun h => hs (Or.inl h)
  have hlt_all {x : X} (hx : x ∈ A) : s < x :=
    lt_of_le_of_ne (csInf_le hbdd hx) fun heq => hs (by rwa [← heq] at hx)
  have ⟨x₀, hx₀⟩ := hne
  have hsx₀ : s < x₀ := hlt_all hx₀
  rcases eq_or_neBot (𝓝[>] s) with hbot | _
  · have hemp : (∅ : Set X) ∈ 𝓝[>] s := by simp [hbot]
    obtain ⟨u, hsu, hu⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hsx₀).mp hemp
    have hub : ∀ x ∈ A, u ≤ x := fun x hx =>
      le_of_not_gt fun hxu => hu ⟨hlt_all hx, hxu⟩
    exact not_le_of_gt hsu (le_csInf hne hub)
  · have hmem : {r | r ∉ A} ∈ 𝓝[>] s := by
      have h1 := hf.eventually (hC.isOpen_compl.mem_nhds hfs)
      have h2 := hf.tendsto.leftLim_nhdsGT.eventually (hC.isOpen_compl.mem_nhds hfs)
      filter_upwards [h1, h2] with r hr1 hr2 hrA
      exact hrA.elim hr1 hr2
    obtain ⟨u, hsu, hu⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hsx₀).mp hmem
    have hub : ∀ x ∈ A, u ≤ x := fun x hx =>
      le_of_not_gt fun hxu => hu ⟨hlt_all hx, hxu⟩ hx
    exact not_le_of_gt hsu (le_csInf hne hub)
