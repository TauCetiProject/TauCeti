/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Order.Cofinal
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Bounds in ordered topological spaces

An estimate proved by a limiting argument typically arrives with an error term attached: one shows
`v ≤ K + e i` for every `i` far enough along a filter, where `e i` vanishes in the limit.  The
result below discharges that error term in one step, turning the eventual approximate bound into
the exact bound `v ≤ K`, so that a proof need not repeat the limit argument at each estimate it
establishes.

In a linearly ordered space with closed lower (or upper) rays, clamping a convergent family `g → a`
against a family escaping to `atBot` via `max` (or to `atTop` via `min`) leaves the limit
unchanged, since the escaping branch is eventually dominated by the convergent one.

The upper closure of a compact set is closed when the order relation is closed.

## Main results

* `IsCompact.isClosed_upperClosure`: the upper closure of a compact set is closed when the
  order relation is closed.
* `Filter.Tendsto.le_of_eventually_le_add`: if `v ≤ K + e i` eventually along `l` and `e` tends to
  `0` along `l`, then `v ≤ K`.
* `TauCeti.le_of_forall_pos_le_add_smul`: `a ≤ u + δ • z` for every scalar `δ > 0` forces
  `a ≤ u`, when scalar multiplication is continuous and `0` is approached from the right.
* `ContinuousWithinAt.le_of_forall_gt_le`: a lower bound `X ≤ g ζ` holding for every `ζ > a`
  passes to `ζ = a` when `g` is continuous from the right at `a`.
* `Filter.Tendsto.finite_setOf_le`: a family converging along `cofinite` reaches any level above
  its limit at only finitely many indices.
* `Filter.Tendsto.exists_forall_le_of_le`: a function tending to `b` along `cofinite` that is at
  least `b` somewhere attains its supremum.
* `Filter.Tendsto.atBot_max` and `Filter.Tendsto.max_atBot`: if one branch tends to `atBot` and the
  other tends to `𝓝 a`, their pointwise `max` tends to `𝓝 a` (with dual versions
  `Filter.Tendsto.atTop_min` and `Filter.Tendsto.min_atTop`).
* `Filter.Tendsto.eventually_le_iff_le_of_min`: if `min t (b i)` tends to `min t a` from above, then
  eventually `t ≤ b i` if and only if `t ≤ a`.
* `MapClusterPt.ge_of_monotone_atTop` and `MapClusterPt.le_of_monotone_atBot`: a monotone family
  is bounded above by its cluster points at `atTop` and below by its cluster points at `atBot`.
* `MapClusterPt.isGLB_range_of_antitone`: a cluster point of an antitone family at `atTop` is the
  greatest lower bound of its values.
* `ContinuousAt.mem_interior_strict_epigraph`: above a point where `g` is continuous, the strict
  epigraph `{p | g p.1 < p.2}` is a neighbourhood.
* `TauCeti.eq_of_tendsto_section`, `TauCeti.monotone_of_tendsto_section`: uniqueness and
  monotonicity of an index map matching boundary limits of sections on `C` along a set `B`
  meeting `closure C` to pointwise distinct or strictly monotone boundary sections on `B`.
* `TauCeti.exists_mem_Ioo_of_Ioo_subset_closure_range`: a family whose values are dense in a
  nonempty open interval of a densely ordered space takes a value in it.
* `TauCeti.not_tendsto_nhds_of_forall_exists_le`: an unbounded-above sequence `ℕ → α` converges to
  no limit in `α`.
* `TauCeti.not_tendsto_nhds_of_continuousAt_comp_eq`: a sequence `ℕ → β` whose image under a
  continuous map `β → α` is unbounded above converges to no limit in `β`.
* `TauCeti.isOpen_setOf_mem_Ioo_add`: the window `{(a, b) | a < b < a + c}` is open.
* `TauCeti.inter_closure_subset_setOf_le`: if, inside an open set `U`, a set `Ω` is the strict
  sublevel set `{z | f z < g z}` of two functions continuous on `U`, then inside `U` the closure of
  `Ω` lies in `{z | f z ≤ g z}`. This is the local form of Mathlib's `closure_lt_subset_le`.
* `TauCeti.frontier_iInter_lt_subset_iUnion_eq`: the frontier of a finite intersection of strict
  sublevel sets `{x | f j x < g j x}` of continuous functions lies in the union of the level sets
  `{x | f j x = g j x}`. This is the finite-intersection form of Mathlib's
  `frontier_lt_subset_eq`.
* `TauCeti.isOpen_lt_add_const`, `TauCeti.isClosed_le_add_const`: in a linearly ordered additive
  group with an order-closed topology, `{p | p.1 < p.2 + d}` is open and `{p | p.1 ≤ p.2 + d}` is
  closed, without continuity of translation.
* `TauCeti.exists_countable_Ioi_eq_biUnion_Ici`: in a separable linear order with an order-closed
  topology, an open ray `(a, ∞)` is a countable union of closed rays `[b, ∞)`.
* `TauCeti.continuousOn_of_forall_lt_eq`: a function continuous away from `a` is continuous on a
  set with no points below some `ε > a` other than `a`.
-/

public section

open Filter Topology

/-- **A bound holding up to a vanishing correction holds outright.**  If `v ≤ K + e i` for all `i`
in some set of the filter `l`, and `e` tends to `0` along `l`, then `v ≤ K`.

No sign condition on `v`, `K` or `e` is required, and addition need only be continuous in each
argument separately. -/
theorem Filter.Tendsto.le_of_eventually_le_add {ι α : Type*} [TopologicalSpace α] [Preorder α]
    [ClosedIciTopology α] [AddZeroClass α] [SeparatelyContinuousAdd α] {l : Filter ι} [l.NeBot]
    {e : ι → α}
    (he : Tendsto e l (𝓝 0)) {v K : α} (h : ∀ᶠ i in l, v ≤ K + e i) : v ≤ K :=
  ge_of_tendsto (by simpa using he.const_add K) h

/-- A lower bound `X ≤ g ζ` holding for every `ζ > a` passes to `ζ = a` when `g` is continuous
from the right at `a` and `a` is approached from the right. -/
theorem ContinuousWithinAt.le_of_forall_gt_le {α β : Type*} [TopologicalSpace α] [Preorder α]
    [ClosedIciTopology α] [TopologicalSpace β] [Preorder β] {a : β} [(𝓝[>] a).NeBot] {X : α}
    {g : β → α} (hg : ContinuousWithinAt g (Set.Ioi a) a) (h : ∀ ζ, a < ζ → X ≤ g ζ) :
    X ≤ g a :=
  ge_of_tendsto hg (eventually_nhdsWithin_of_forall h)

/-- A family converging along the cofinite filter, for instance a summable one, reaches any level
above its limit at only finitely many indices. -/
theorem Filter.Tendsto.finite_setOf_le {ι α : Type*} [LinearOrder α] [TopologicalSpace α]
    [ClosedIciTopology α] {r : ι → α} {l a : α} (hr : Tendsto r cofinite (𝓝 l)) (ha : l < a) :
    {i | a ≤ r i}.Finite := by
  simpa only [eventually_cofinite, not_lt] using hr.eventually_lt_const ha

/-- A function to a linearly ordered topological space that tends to `b` along `cofinite` and
is at least `b` somewhere attains its supremum. -/
theorem Filter.Tendsto.exists_forall_le_of_le {α β : Type*} [LinearOrder β] [TopologicalSpace β]
    [ClosedIciTopology β] {v : α → β} {b : β} (hv : Tendsto v cofinite (𝓝 b)) {a : α}
    (ha : b ≤ v a) : ∃ t, ∀ s, v s ≤ v t := by
  by_cases h : ∀ s, v s ≤ v a
  · exact ⟨a, h⟩
  obtain ⟨s₁, hs₁⟩ := not_forall.mp h
  have hfin := hv.finite_setOf_le (ha.trans_lt (not_le.mp hs₁))
  obtain ⟨t, ht, htmax⟩ := hfin.toFinset.exists_max_image v ⟨s₁, by simp⟩
  refine ⟨t, fun s ↦ ?_⟩
  by_cases hs : v s₁ ≤ v s
  · exact htmax s (by simpa using hs)
  · exact (not_le.mp hs).le.trans (by simpa using ht)

/-- If `f` tends to `atBot` and `g` tends to `𝓝 a`, then `fun i ↦ max (f i) (g i)` tends to
`𝓝 a`. -/
@[to_dual /-- If `f` tends to `atTop` and `g` tends to `𝓝 a`, then `fun i ↦ min (f i) (g i)` tends
to `𝓝 a`. -/]
theorem Filter.Tendsto.atBot_max {ι β : Type*} [LinearOrder β] [TopologicalSpace β]
    [ClosedIicTopology β] {l : Filter ι} {f g : ι → β} {a : β} (hf : Tendsto f l atBot)
    (hg : Tendsto g l (𝓝 a)) : Tendsto (fun i ↦ max (f i) (g i)) l (𝓝 a) := by
  refine hg.congr' ?_
  by_cases hbot : ∃ b, b < a
  · obtain ⟨b, hba⟩ := hbot
    filter_upwards [hf.eventually_le_atBot b, hg.eventually_const_lt hba] with i hfi hgi
    exact (max_eq_right (hfi.trans hgi.le)).symm
  · filter_upwards [hf.eventually_le_atBot a] with i hfi
    exact (max_eq_right (hfi.trans (not_lt.1 fun hgi ↦ hbot ⟨g i, hgi⟩))).symm

/-- If `f` tends to `𝓝 a` and `g` tends to `atBot`, then `fun i ↦ max (f i) (g i)` tends to
`𝓝 a`. -/
@[to_dual /-- If `f` tends to `𝓝 a` and `g` tends to `atTop`, then `fun i ↦ min (f i) (g i)` tends
to `𝓝 a`. -/]
theorem Filter.Tendsto.max_atBot {ι β : Type*} [LinearOrder β] [TopologicalSpace β]
    [ClosedIicTopology β] {l : Filter ι} {f g : ι → β} {a : β} (hf : Tendsto f l (𝓝 a))
    (hg : Tendsto g l atBot) : Tendsto (fun i ↦ max (f i) (g i)) l (𝓝 a) := by
  simp_rw [max_comm (f _) (g _)]
  exact hg.atBot_max hf

/-- If `min t (b i)` tends to `min t a` from above, then eventually `t ≤ b i` if and only if
`t ≤ a`. -/
theorem Filter.Tendsto.eventually_le_iff_le_of_min {ι α : Type*} [LinearOrder α]
    [TopologicalSpace α] [ClosedIciTopology α] {l : Filter ι} {b : ι → α} {t a : α}
    (h : Tendsto (fun i ↦ min t (b i)) l (𝓝[≥] min t a)) : ∀ᶠ i in l, t ≤ b i ↔ t ≤ a := by
  obtain ⟨hlim, hle⟩ := tendsto_nhdsWithin_iff.1 h
  rcases le_or_gt t a with hta | hat
  · filter_upwards [hle] with i hi
    exact iff_of_true ((min_eq_left hta ▸ hi).trans (min_le_right _ _)) hta
  · filter_upwards [hlim.eventually_lt_const (min_lt_iff.2 (.inr hat))] with i hi
    exact iff_of_false (not_le.2 ((min_lt_iff.1 hi).resolve_left (lt_irrefl _))) (not_le.2 hat)

/-- **A monotone family lies below its cluster points at `atTop`.** If `f` is monotone and `a` is a
cluster point of `f` along `atTop`, then `f i ≤ a` for every `i`. This is `Monotone.ge_of_tendsto`
for a cluster point instead of a limit. -/
theorem MapClusterPt.ge_of_monotone_atTop {ι α : Type*} [Preorder ι] [TopologicalSpace α]
    [Preorder α] [ClosedIciTopology α] {f : ι → α} {a : α} (ha : MapClusterPt a atTop f)
    (hf : Monotone f) (i : ι) : f i ≤ a :=
  isClosed_Ici.mem_of_mapClusterPt ha <| (eventually_ge_atTop i).mono fun _ hj ↦ hf hj

/-- **A monotone family lies above its cluster points at `atBot`.** If `f` is monotone and `a` is a
cluster point of `f` along `atBot`, then `a ≤ f i` for every `i`. This is `Monotone.le_of_tendsto`
for a cluster point instead of a limit. -/
theorem MapClusterPt.le_of_monotone_atBot {ι α : Type*} [Preorder ι] [TopologicalSpace α]
    [Preorder α] [ClosedIicTopology α] {f : ι → α} {a : α} (ha : MapClusterPt a atBot f)
    (hf : Monotone f) (i : ι) : a ≤ f i :=
  isClosed_Iic.mem_of_mapClusterPt ha <| (eventually_le_atBot i).mono fun _ hj ↦ hf hj

/-- A cluster point of an antitone map along `atTop`, in a space whose closed intervals are
closed, is the greatest lower bound of its values. No lower bound is assumed: the cluster point
supplies it. -/
theorem MapClusterPt.isGLB_range_of_antitone {ι Y : Type*} [Preorder ι] [Preorder Y]
    [TopologicalSpace Y] [ClosedIicTopology Y] [ClosedIciTopology Y] {v : ι → Y} {y : Y}
    (hy : MapClusterPt y atTop v) (hv : Antitone v) : IsGLB (Set.range v) y := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact MapClusterPt.ge_of_monotone_atTop (α := Yᵒᵈ) hy hv.dual_right t
  · exact isClosed_Ici.mem_of_mapClusterPt hy (.of_forall fun s ↦ hb ⟨s, rfl⟩)

/-- **The strict epigraph is open above a point of continuity.** If `g` is continuous at `x₀` and
`g x₀ < t`, then `(x₀, t)` is an interior point of the strict epigraph `{p | g p.1 < p.2}`. -/
theorem ContinuousAt.mem_interior_strict_epigraph {X α : Type*} [TopologicalSpace X]
    [TopologicalSpace α] [LinearOrder α] [OrderClosedTopology α] {g : X → α} {x₀ : X}
    (hg : ContinuousAt g x₀) {t : α} (ht : g x₀ < t) :
    (x₀, t) ∈ interior {p : X × α | g p.1 < p.2} :=
  mem_interior_iff_mem_nhds.2 <|
    (hg.comp continuousAt_fst).eventually_lt continuousAt_snd ht

namespace TauCeti

section BoundarySection

variable {X α ι κ : Type*} [TopologicalSpace X] [TopologicalSpace α]
  {C B : Set X} {θ : ι → C → α} {η : κ → B → α} {σ σ' : ι → κ}

/-- Over a boundary set `B` meeting `closure C` on which the sections `η` are pointwise distinct,
at most one index map `σ` can match the limits of `θ` along `C` to `η`. -/
theorem eq_of_tendsto_section [T2Space α] (hBC : (B ∩ closure C).Nonempty)
    (hη : ∀ x : B, Function.Injective fun l ↦ η l x)
    (hσ : ∀ i (x : B), Tendsto (θ i) (comap Subtype.val (𝓝 x.val)) (𝓝 (η (σ i) x)))
    (hσ' : ∀ i (x : B), Tendsto (θ i) (comap Subtype.val (𝓝 x.val)) (𝓝 (η (σ' i) x))) :
    σ = σ' := by
  obtain ⟨x₀, hx₀B, hx₀C⟩ := hBC
  have : (comap (Subtype.val : C → X) (𝓝 x₀)).NeBot :=
    mem_closure_iff_comap_neBot.mp hx₀C
  funext i
  exact hη ⟨x₀, hx₀B⟩ (tendsto_nhds_unique (hσ i ⟨x₀, hx₀B⟩) (hσ' i ⟨x₀, hx₀B⟩))

/-- If pointwise monotone sections `θ` on `C` converge along `C` at a set `B` meeting
`closure C` to pointwise strictly monotone sections `η` on `B`, the matching index map `σ` is
monotone. -/
theorem monotone_of_tendsto_section [Preorder ι] [LinearOrder κ] [Preorder α]
    [OrderClosedTopology α] (hBC : (B ∩ closure C).Nonempty)
    (hθ : ∀ y : C, Monotone fun i ↦ θ i y) (hη : ∀ x : B, StrictMono fun l ↦ η l x)
    (hlim : ∀ i (x : B), Tendsto (θ i) (comap Subtype.val (𝓝 x.val)) (𝓝 (η (σ i) x))) :
    Monotone σ := by
  obtain ⟨x₀, hx₀B, hx₀C⟩ := hBC
  have : (comap (Subtype.val : C → X) (𝓝 x₀)).NeBot :=
    mem_closure_iff_comap_neBot.mp hx₀C
  intro i j hij
  exact (hη ⟨x₀, hx₀B⟩).le_iff_le.mp <|
    le_of_tendsto_of_tendsto (hlim i ⟨x₀, hx₀B⟩) (hlim j ⟨x₀, hx₀B⟩)
      (Eventually.of_forall fun y ↦ hθ y hij)

end BoundarySection

/-- **The archimedean form of closedness.** If scalar multiplication is continuous and the scalar
`0` is approached from the right, then `a ≤ u + δ • z` for every scalar `δ > 0` forces `a ≤ u`. -/
theorem le_of_forall_pos_le_add_smul {𝕜 E : Type*} [Zero 𝕜] [Preorder 𝕜] [TopologicalSpace 𝕜]
    [(𝓝[>] (0 : 𝕜)).NeBot] [AddZeroClass E] [SMulWithZero 𝕜 E] [TopologicalSpace E]
    [SeparatelyContinuousAdd E] [ContinuousSMul 𝕜 E] [Preorder E] [ClosedIciTopology E]
    {a u z : E} (h : ∀ δ : 𝕜, 0 < δ → a ≤ u + δ • z) : a ≤ u := by
  have he : Tendsto (fun δ : 𝕜 ↦ δ • z) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun δ : 𝕜 ↦ δ • z := continuous_id.smul continuous_const
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact he.le_of_eventually_le_add (eventually_nhdsWithin_of_forall h)

/-- A family whose values are dense in a nonempty open interval of a densely ordered space takes a
value in that interval. -/
theorem exists_mem_Ioo_of_Ioo_subset_closure_range {α ι : Type*} [LinearOrder α] [DenselyOrdered α]
    [TopologicalSpace α] [OrderClosedTopology α] {c : ι → α} {a b : α} (hab : a < b)
    (h : Set.Ioo a b ⊆ closure (Set.range c)) : ∃ i, c i ∈ Set.Ioo a b := by
  obtain ⟨y, hy⟩ := Set.nonempty_Ioo.2 hab
  obtain ⟨_, hy', i, rfl⟩ := mem_closure_iff.1 (h hy) _ isOpen_Ioo hy
  exact ⟨i, hy'⟩

/-- An unbounded-above sequence `ℕ → α` converges to no limit in `α`. -/
theorem not_tendsto_nhds_of_forall_exists_le {α : Type*} [LinearOrder α] [NoMaxOrder α]
    [TopologicalSpace α] [ClosedIciTopology α] {u : ℕ → α}
    (hu : ∀ B : α, ∃ n : ℕ, B ≤ u n) (a : α) : ¬ Tendsto u atTop (𝓝 a) := by
  intro h
  have hc : IsCofinal (Set.range u) := fun B ↦ by
    obtain ⟨n, hn⟩ := hu B
    exact ⟨u n, ⟨n, rfl⟩, hn⟩
  exact hc.not_bddAbove h.bddAbove_range

/-- If `g : β → α` is continuous at `b` and `g (v n) = u n` is unbounded above in `α`, then `v`
converges to no limit `b` in `β`. -/
theorem not_tendsto_nhds_of_continuousAt_comp_eq {α β : Type*}
    [LinearOrder α] [NoMaxOrder α] [TopologicalSpace α] [ClosedIciTopology α]
    [TopologicalSpace β] {g : β → α} {b : β} (hg : ContinuousAt g b) {v : ℕ → β} {u : ℕ → α}
    (huv : ∀ n, g (v n) = u n) (hu : ∀ B : α, ∃ n : ℕ, B ≤ u n) :
    ¬ Tendsto v atTop (𝓝 b) :=
  fun h ↦ not_tendsto_nhds_of_forall_exists_le hu (g b) ((hg.tendsto.comp h).congr huv)

/-- The window `{(a, b) | a < b < a + c}` of pairs whose second entry lies in the open interval
of length `c` above the first is open. -/
theorem isOpen_setOf_mem_Ioo_add {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderClosedTopology α] [Add α] [ContinuousAdd α] (c : α) :
    IsOpen {p : α × α | p.2 ∈ Set.Ioo p.1 (p.1 + c)} :=
  (isOpen_lt continuous_fst continuous_snd).inter
    (isOpen_lt continuous_snd (continuous_fst.add continuous_const))

/-- If `Ω` agrees with `{z | f z < g z}` on an open set `U` where `f` and `g` are continuous, then
the points of `U` in the closure of `Ω` satisfy `f z ≤ g z`. This is the local form of Mathlib's
`closure_lt_subset_le`, as used for a domain described near a boundary point by a defining
inequality. -/
theorem inter_closure_subset_setOf_le {X α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    [Preorder α] [OrderClosedTopology α] {U Ω : Set X} {f g : X → α} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (hΩ : U ∩ Ω = U ∩ {z | f z < g z}) :
    U ∩ closure Ω ⊆ {z | f z ≤ g z} := fun y hy => by
  have hcl : y ∈ closure (U ∩ {z | f z < g z}) := hΩ ▸ hU.inter_closure hy
  exact ((hf y hy.1).mono Set.inter_subset_left).closure_le hcl
    ((hg y hy.1).mono Set.inter_subset_left) fun z hz => le_of_lt hz.2

/-- The frontier of a finite intersection of strict sublevel sets `{x | f j x < g j x}` of
continuous functions lies in the union of the level sets `{x | f j x = g j x}`. This is the
finite-intersection form of Mathlib's `frontier_lt_subset_eq`. -/
theorem frontier_iInter_lt_subset_iUnion_eq {X α ι : Type*} [TopologicalSpace X]
    [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α] [Finite ι] {f g : ι → X → α}
    (hf : ∀ j, Continuous (f j)) (hg : ∀ j, Continuous (g j)) :
    frontier (⋂ j, {x | f j x < g j x}) ⊆ ⋃ j, {x | f j x = g j x} := by
  intro x hx
  rw [(isOpen_iInter_of_finite fun j ↦ isOpen_lt (hf j) (hg j)).frontier_eq] at hx
  have hle (j : ι) : f j x ≤ g j x :=
    closure_lt_subset_le (hf j) (hg j) (closure_mono (Set.iInter_subset _ j) hx.1)
  have hn : ¬ ∀ j, f j x < g j x := fun h ↦ hx.2 (Set.mem_iInter.2 h)
  push Not at hn
  obtain ⟨j, hj⟩ := hn
  exact Set.mem_iUnion.2 ⟨j, (hle j).antisymm hj⟩

section OrderedAddGroup

variable {α : Type*} [AddGroup α] [LinearOrder α] [AddRightStrictMono α] [TopologicalSpace α]
  [OrderClosedTopology α]

/-- In a linearly ordered additive group with an order-closed topology, `a < b + d` is an open
condition on `(a, b)`. Translation by `d` need not be continuous, so this is not a case of
Mathlib's `isOpen_lt`. -/
theorem isOpen_lt_add_const (d : α) : IsOpen {p : α × α | p.1 < p.2 + d} := by
  refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
  by_cases hm : ∃ m, p.1 < m ∧ m < p.2 + d
  · obtain ⟨m, hm₁, hm₂⟩ := hm
    filter_upwards [prod_mem_nhds (Iio_mem_nhds hm₁) (Ioi_mem_nhds (sub_lt_iff_lt_add.2 hm₂))]
      with q ⟨hq₁, hq₂⟩
    exact lt_trans hq₁ (sub_lt_iff_lt_add.1 hq₂)
  · filter_upwards [prod_mem_nhds (Iio_mem_nhds hp) (Ioi_mem_nhds (sub_lt_iff_lt_add.2 hp))]
      with q ⟨hq₁, hq₂⟩
    exact (not_lt.1 fun h ↦ hm ⟨q.1, h, hq₁⟩).trans_lt (sub_lt_iff_lt_add.1 hq₂)

/-- In a linearly ordered additive group with an order-closed topology, `a ≤ b + d` is a closed
condition on `(a, b)`, even when translation by `d` is not continuous. -/
theorem isClosed_le_add_const (d : α) : IsClosed {p : α × α | p.1 ≤ p.2 + d} := by
  have hcompl : {p : α × α | p.1 ≤ p.2 + d}ᶜ = Prod.swap ⁻¹' {p | p.1 < p.2 + -d} := by
    ext p
    exact not_le.trans lt_add_neg_iff_add_lt.symm
  rw [← isOpen_compl_iff, hcompl]
  exact (isOpen_lt_add_const (-d)).preimage continuous_swap

end OrderedAddGroup

/-- In a separable linear order with an order-closed topology, every open ray `(a, ∞)` is the union
of countably many closed rays `[b, ∞)` with `a < b`. The order may have gaps. -/
theorem exists_countable_Ioi_eq_biUnion_Ici {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [TopologicalSpace.SeparableSpace α] (a : α) :
    ∃ S ⊆ Set.Ioi a, S.Countable ∧ Set.Ioi a = ⋃ b ∈ S, Set.Ici b := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense α
  have hcov : {b | a ⋖ b}.Subsingleton := fun _ hx _ hy ↦ hx.unique_right hy
  refine ⟨(D ∪ {b | a ⋖ b}) ∩ Set.Ioi a, Set.inter_subset_right,
    (hDc.union hcov.countable).mono Set.inter_subset_left,
    Set.Subset.antisymm (fun c (hac : a < c) ↦ ?_)
      (Set.iUnion₂_subset fun b hb ↦ Set.Ici_subset_Ioi.2 hb.2)⟩
  by_cases hc : a ⋖ c
  · exact Set.mem_iUnion₂.2 ⟨c, ⟨.inr hc, hac⟩, le_rfl⟩
  · obtain ⟨b, hbD, hab, hbc⟩ := hDd.exists_mem_open isOpen_Ioo
      ((not_covBy_iff_exists_mem_Ioo hac).1 hc)
    exact Set.mem_iUnion₂.2 ⟨b, ⟨.inl hbD, hab⟩, hbc.le⟩

/-- A function continuous at every point of `U` other than `a` is continuous on `U` when `U` has no
points below some `ε > a` other than `a` itself, so that `a`, if it lies in `U`, is isolated in
`U`. -/
theorem continuousOn_of_forall_lt_eq {α β : Type*} [TopologicalSpace α] [LinearOrder α]
    [ClosedIciTopology α] [TopologicalSpace β] {U : Set α} {g : α → β} {a ε : α} (hε : a < ε)
    (hU : ∀ x ∈ U, x < ε → x = a) (hg : ∀ x ∈ U, x ≠ a → ContinuousAt g x) :
    ContinuousOn g U := by
  intro x hx
  rcases eq_or_ne x a with rfl | hxa
  · refine (continuousWithinAt_const (b := g x)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε)] with y hy hyε
    rw [hU y hy hyε]
  · exact (hg x hx hxa).continuousWithinAt

end TauCeti

/-- The upper closure of a compact set is closed in a space with closed order relation. -/
theorem IsCompact.isClosed_upperClosure {α : Type*} [TopologicalSpace α] [Preorder α]
    [OrderClosedTopology α] {K : Set α} (hK : IsCompact K) :
    IsClosed (upperClosure K : Set α) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : IsClosed {p : K × α | (p.1 : α) ≤ p.2} :=
    isClosed_le (continuous_subtypeVal.comp continuous_fst) continuous_snd
  have heq : Prod.snd '' {p : K × α | (p.1 : α) ≤ p.2} =
      (upperClosure K : Set α) := by
    ext y
    constructor
    · rintro ⟨⟨x, z⟩, hxz, rfl⟩
      exact mem_upperClosure.mpr ⟨x, x.property, hxz⟩
    · intro hy
      obtain ⟨x, hx, hxy⟩ := mem_upperClosure.mp hy
      exact ⟨(⟨x, hx⟩, y), hxy, rfl⟩
  exact heq ▸ isClosedMap_snd_of_compactSpace _ hc
