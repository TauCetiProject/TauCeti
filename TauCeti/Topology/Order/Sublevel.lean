/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Coherent
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Topology.Category.TopPair
import TauCeti.Analysis.SpecialFunctions.BarTent
import Mathlib.Tactic.Linarith
import TauCeti.Dynamics.Flow.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Coherent
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Sublevels of real functions

If a real function has a unique global minimum and one compact sublevel strictly above it,
then sufficiently small sublevels lie in any prescribed neighbourhood of the minimum
(`TauCeti.exists_pos_sublevel_subset_of_unique_min`). More generally, if `f` is strictly positive
outside a set `A` and one positive sublevel `{f ≤ a}` is compact with `f` continuous on it, every
neighbourhood of `A` contains a positive sublevel `{f ≤ δ}`
(`TauCeti.exists_pos_sublevel_subset_of_isCompact_of_mem_nhdsSet`, and on a compact space
`TauCeti.exists_pos_sublevel_subset_of_mem_nhdsSet`). This allows local descriptions near `A` to
describe whole sublevels; continuity is needed only on the one compact sublevel, not on the entire
space. Similarly, if a superlevel `{w ≥ -δ}` of a continuous `w` is compact, a closed set avoiding
the zero level of `w` avoids a whole band `{|w| ≤ η}` around it
(`TauCeti.exists_forall_abs_le_notMem`).

The local counterpart concerns a strict local minimum `x` of a function `f` continuous near `x`
on a locally compact Hausdorff space: for every neighbourhood `U` of `x`, a preconnected set
through a point `y` close to `x`, on which `f` stays at most `f y`, lies in `U`
(`TauCeti.eventually_forall_isPreconnected_subset_of_strictLocalMin`). The trajectories of a
dynamical system along which `f` does not increase are such sets, so this is the topological core
of Lyapunov stability.

Every preconnected set joining a strict local minimum to another given point must reach a
uniformly higher value along the way (`TauCeti.exists_gt_forall_isPreconnected_exists_le`).

Conversely, restricting a function to a set `S` which is not closed can destroy compactness of
sublevels: if `S` accumulates at a point `p ∉ S` with `f p < r`, then `{x ∈ S | f x ≤ r}` is not
compact (`TauCeti.not_isCompact_inter_preimage_Iic`). A compact sublevel `{f ≤ b}`, on which `f`
is lower semicontinuous, lies strictly above some value `a < b`, whose sublevel is then empty
(`IsCompact.exists_lt_forall_lt_of_sublevel`).

Along levels `a i` unbounded above, the sublevels `{f ≤ a i}` cover the space
(`TauCeti.iUnion_sublevel_eq_univ`), and when `f` is continuous each point lies in the open
sublevel `{f < a i}` for some `i`, so the space carries the topology coherent with the sublevels
(`TauCeti.isCoherentWith_range_sublevel`). This is what lets maps and homotopies defined on an
exhausting sequence of sublevels, such as the regular sublevels of a proper function, be glued
into maps and homotopies of the whole space.

If a continuous motion of the space lowers `f` at unit speed through the band `a ≤ f ≤ b`, then
following it until the level `a` is reached retracts the sublevel `{f ≤ b}` onto `{f ≤ a}`, by a
homotopy fixing `{f ≤ a}` pointwise (`TauCeti.exists_sublevelDeformation_of_apply_eq_sub`); here
`TauCeti.sublevelInclusion` is the inclusion of `{f ≤ a}` into `{f ≤ b}`, a closed embedding when
`f` is continuous (`TauCeti.isClosedEmbedding_sublevelInclusion`), and when `f ≤ b` everywhere the
sublevel `{f ≤ b}` is homeomorphic to the whole space (`TauCeti.sublevelHomeomorphUniv`), so
`TauCeti.sublevelInclusion` composed with `TauCeti.sublevelHomeomorphUniv` is the subtype inclusion
(`TauCeti.coe_sublevelHomeomorphUniv_comp_sublevelInclusion`,
`TauCeti.sublevelInclusion_comp_sublevelHomeomorphUniv`). This is the topological half
of the deformation of sublevels across a band without critical points, where the motion is the
flow of a vector field `X` with `df(X) = -1` on the band. With its codomain restricted to the
points of `{f ≤ b}` at which `f ≤ a`, `TauCeti.sublevelInclusion` is
`TauCeti.sublevelInclusionHomeomorph`, a homeomorphism. The level `f⁻¹(c)` includes into the
sublevel `{f ≤ c}` by `TauCeti.levelInclusion`, and an open sublevel `{f < c}` includes onto the
complement of its range (`TauCeti.range_inclusion_eq_compl_range_levelInclusion`). The sublevels
form the topological pair
`TauCeti.sublevelPair f : ({f ≤ b}, {f ≤ a})`, whose relative homology measures the change in
topology across the band; for `a ≤ a'` and `b ≤ b'` it includes into `({f ≤ b'}, {f ≤ a'})` by
`TauCeti.sublevelPairInclusion`. The band itself, relative to its lower level, is the pair
`TauCeti.bandPair f : (f⁻¹[a, b], f⁻¹(a))`, which includes into the sublevel pair by
`TauCeti.bandPairInclusion`; when `f⁻¹[a, b]` is a cobordism between regular levels, this is the
cobordism relative to its incoming boundary. Relative to its upper level, the band is the pair
`TauCeti.upperBandPair f : (f⁻¹[a, b], f⁻¹(b))`, the cobordism relative to its outgoing boundary;
negating `f` exchanges the two (`TauCeti.bandPair_neg`). All sublevels together form the functor
`TauCeti.sublevelFunctor f` from the levels to spaces, with the cocone `TauCeti.sublevelCocone f`
of their inclusions into `X`. Along levels tending to infinity the sublevels cover `X`
(`TauCeti.iUnion_sublevel_eq_univ_of_tendsto`), and for continuous `f` the topology of `X` is
coherent with them (`TauCeti.isCoherentWith_range_sublevel_of_tendsto`).

A continuous map `g : X → X'` with `f' ∘ g ≤ f`, such as a homeomorphism with `f = f' ∘ g`,
carries sublevels into sublevels, so it induces maps of sublevel pairs
`TauCeti.sublevelPairMap g : ({f ≤ b}, {f ≤ a}) ⟶ ({f' ≤ b}, {f' ≤ a})`. These are functorial
(`TauCeti.sublevelPairMap_id`, `TauCeti.sublevelPairMap_comp`) and commute with the inclusions of
sublevel pairs (`TauCeti.sublevelPairInclusion_comp_sublevelPairMap`). So a homeomorphism
`σ : X ≃ₜ X'` induces an isomorphism of sublevel pairs
`({f' ∘ σ ≤ b}, {f' ∘ σ ≤ a}) ≅ ({f' ≤ b}, {f' ≤ a})` (`TauCeti.sublevelPairIsoOfHomeomorph`).

If the motion is a flow along whose lines `f` never increases, then its time-`(b - a)` map carries
`{f ≤ b}` exactly onto `{f ≤ a}` (`Flow.apply_le_iff_of_apply_eq_sub`), and, when `f`
strictly decreases along flow lines starting on the level `a`, the level `f⁻¹(b)` exactly onto
`f⁻¹(a)` (`Flow.apply_eq_iff_of_apply_eq_sub`). This is the topological half of the
homeomorphism between the sublevels on either side of a band without critical points.

Under the same hypotheses the band `f⁻¹[a, b]` is homeomorphic to `f⁻¹(a) × [a, b]` by a
homeomorphism preserving the value of `f` (`Flow.bandHomeomorph`): a point of the band is sent to
the point where its flow line meets the level `a`, together with its value. Inside the band the
flow moves `f` at unit speed backwards in time as well (`Flow.apply_eq_sub_of_mem_Icc`). On the
open superlevel `V = {a < f}`, pushing the level `f⁻¹(a)` up into a collar `f⁻¹[a, s]` along the
flow is a homotopy equivalence to the sublevel `f⁻¹(a, s]` of `V`
(`Flow.exists_homotopyEquiv_level_sublevel`), and pushing the bottom of the collar back down is a
homotopy equivalence from the sublevel `f⁻¹(a, b]` of `V` to the band `f⁻¹[a, b]`
(`Flow.exists_homotopyEquiv_sublevel_band`).

Along an inducing map `j : M → X` whose range contains a band `F⁻¹[a, b]`, compactness of the
band pulls back to the band of `F ∘ j` (`Topology.IsInducing.isCompact_comp_preimage_Icc`).
-/

public section

open Set Topology

universe u

namespace TauCeti

/-- If `f` is strictly positive outside a set `A` and one positive sublevel `{f ≤ a}` (`a > 0`) is
compact with `f` continuous on it, then every neighbourhood `W` of `A` contains a positive sublevel
`{f ≤ δ}` (`δ > 0`). -/
theorem exists_pos_sublevel_subset_of_isCompact_of_mem_nhdsSet {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {a : ℝ} (ha : 0 < a) (hcompact : IsCompact {x | f x ≤ a})
    (hf : ContinuousOn f {x | f x ≤ a}) {A W : Set X} (hpos : ∀ x ∉ A, 0 < f x)
    (hW : W ∈ 𝓝ˢ A) : ∃ δ > 0, {x | f x ≤ δ} ⊆ W := by
  have hAint : A ⊆ interior W := subset_interior_iff_mem_nhdsSet.2 hW
  -- On the compact part of `{f ≤ a}` outside `interior W`, `f` is bounded below by some `c > 0`.
  obtain ⟨c, hc, hcf⟩ := (hcompact.diff isOpen_interior).exists_forall_le' (hf.mono sdiff_subset)
    fun z hz ↦ hpos z fun hzA ↦ hz.2 (hAint hzA)
  refine ⟨min a (c / 2), lt_min ha (half_pos hc), fun y hy ↦ interior_subset ?_⟩
  have hy' : f y ≤ min a (c / 2) := hy
  by_contra hyW
  linarith [hcf y ⟨hy'.trans (min_le_left a _), hyW⟩, min_le_right a (c / 2)]

/-- Small sublevels of a function with a unique global minimum lie in any neighbourhood of that
minimum, provided one sublevel strictly above the minimum is compact and `f` is continuous on
it. -/
theorem exists_pos_sublevel_subset_of_unique_min {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {x : X} {a : ℝ}
    (hcompact : IsCompact {y | f y ≤ a}) (hf : ContinuousOn f {y | f y ≤ a})
    (ha : f x < a) (hmin : ∀ y, f y ≤ f x → y = x) {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ ε > 0, {y | f y ≤ f x + ε} ⊆ U := by
  -- Apply `exists_pos_sublevel_subset_of_isCompact_of_mem_nhdsSet` to `f - f x` and `A = {x}`.
  have hset (c : ℝ) : {y | f y - f x ≤ c} = {y | f y ≤ f x + c} := by
    ext y
    exact sub_le_iff_le_add'
  have hsub := hset (a - f x)
  rw [add_sub_cancel] at hsub
  obtain ⟨ε, hε, hεU⟩ := exists_pos_sublevel_subset_of_isCompact_of_mem_nhdsSet
    (f := fun y ↦ f y - f x) (sub_pos.2 ha) (hsub ▸ hcompact) (hsub ▸ hf.sub continuousOn_const)
    (fun y hy ↦ sub_pos.2 (lt_of_not_ge fun hle ↦ hy (mem_singleton_iff.2 (hmin y hle))))
    (by rwa [nhdsSet_singleton])
  exact ⟨ε, hε, hset ε ▸ hεU⟩

/-- On a compact space `X`, if `f : X → ℝ` is continuous and strictly positive outside `A`, then
every neighbourhood `W` of `A` contains a positive sublevel `{f ≤ δ}` (`δ > 0`). -/
theorem exists_pos_sublevel_subset_of_mem_nhdsSet {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → ℝ} (hf : Continuous f) {A W : Set X} (hpos : ∀ x ∉ A, 0 < f x) (hW : W ∈ 𝓝ˢ A) :
    ∃ δ > 0, {x | f x ≤ δ} ⊆ W :=
  exists_pos_sublevel_subset_of_isCompact_of_mem_nhdsSet zero_lt_one
    (isClosed_Iic.preimage hf).isCompact hf.continuousOn hpos hW

open Filter Topology in
/-- Near a strict local minimum, a sufficiently low preconnected set meeting a small
neighbourhood lies inside any prescribed neighbourhood. No bound on the values is needed when the
minimum has a neighbourhood with empty rim; there may then be no value above the minimum. -/
private theorem exists_mem_nhds_forall_isPreconnected_subset_of_strictLocalMin {X β : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [LinearOrder β]
    [TopologicalSpace β] [ClosedIicTopology β] {f : X → β} {x : X} {s : Set X}
    (hs : s ∈ 𝓝 x) (hf : ContinuousOn f s) (hmin : ∀ᶠ y in 𝓝[≠] x, f x < f y) {U : Set X}
    (hU : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, (∀ S : Set X, IsPreconnected S → (S ∩ V).Nonempty → S ⊆ U) ∨
      ∃ c > f x, ∀ S : Set X, IsPreconnected S → (S ∩ V).Nonempty → (∀ z ∈ S, f z < c) →
        S ⊆ U := by
  rw [eventually_nhdsWithin_iff] at hmin
  -- A compact neighbourhood `K` of `x` inside `s ∩ U` on which `x` is the strict minimum.
  obtain ⟨K, hK, hxK, hKsub⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.2 (inter_mem (inter_mem hs hU) hmin))
  have hKsub' := hKsub.trans interior_subset
  -- A preconnected set missing the rim lies in the open set `interior K` or in the open set `Kᶜ`.
  have hrim (S : Set X) (hS : IsPreconnected S) (hmeet : (S ∩ interior K).Nonempty)
      (hSK : ∀ z ∈ S, z ∉ K \ interior K) : S ⊆ U := by
    have hSK' : S ⊆ interior K ∪ Kᶜ := fun z hz ↦ by
      by_contra h
      simp only [mem_union, mem_compl_iff, not_or, not_not] at h
      exact hSK z hz ⟨h.2, h.1⟩
    exact (hS.subset_left_of_subset_union isOpen_interior hK.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hSK' hmeet).trans
        (interior_subset.trans fun z hz ↦ (hKsub' hz).1.2)
  refine ⟨interior K, isOpen_interior.mem_nhds hxK, ?_⟩
  obtain hR | hR := (K \ interior K).eq_empty_or_nonempty
  · exact .inl fun S hS hmeet ↦ hrim S hS hmeet fun z _ ↦ hR ▸ notMem_empty z
  -- On the nonempty compact rim, `f` attains its minimum `c > f x`.
  obtain ⟨z₀, hz₀, hmin₀⟩ := (hK.diff isOpen_interior).exists_isMinOn hR
    (hf.mono fun z hz ↦ (hKsub' hz.1).1.1)
  exact .inr ⟨f z₀, (hKsub' hz₀.1).2 fun hzx ↦ hz₀.2 (hzx ▸ hxK), fun S hS hmeet hSc ↦
    hrim S hS hmeet fun z hz hzR ↦ (hSc z hz).not_ge (hmin₀ hzR)⟩

open Filter Topology in
/-- A strict local minimum `x` of a function continuous near it is enclosed by a ring of
higher values. Every preconnected set from `x` to a distinct point `y` reaches a value at least
`μ` for some `μ > g x` depending on `x` and `y`. The value `g x` must not be maximal among all
values, since otherwise there is no such `μ`; this can only happen when `x` is isolated. -/
theorem exists_gt_forall_isPreconnected_exists_le {X β : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [LinearOrder β] [TopologicalSpace β]
    [ClosedIicTopology β] {g : X → β} {x y : X} {s : Set X}
    (hs : s ∈ 𝓝 x) (hgc : ContinuousOn g s) (hgx : ¬ IsMax (g x))
    (hx : ∀ᶠ z in 𝓝[≠] x, g x < g z) (hyx : y ≠ x) :
    ∃ μ, g x < μ ∧ ∀ K : Set X, IsPreconnected K → x ∈ K → y ∈ K → ∃ z ∈ K, μ ≤ g z := by
  have hU : ({y} : Set X)ᶜ ∈ 𝓝 x :=
    isClosed_singleton.isOpen_compl.mem_nhds (mem_compl_singleton_iff.mpr hyx.symm)
  obtain ⟨V, hV, hsub | ⟨μ, hxμ, hsub⟩⟩ :=
    exists_mem_nhds_forall_isPreconnected_subset_of_strictLocalMin hs hgc hx hU
  · obtain ⟨μ, hxμ⟩ := not_isMax_iff.1 hgx
    exact ⟨μ, hxμ, fun K hK hxK hyK ↦
      absurd (mem_singleton y) (hsub K hK ⟨x, hxK, mem_of_mem_nhds hV⟩ hyK)⟩
  refine ⟨μ, hxμ, fun K hK hxK hyK ↦ ?_⟩
  by_contra! hKlt
  exact hsub K hK ⟨x, hxK, mem_of_mem_nhds hV⟩ hKlt hyK (mem_singleton y)

open Filter Topology in
/-- **Stability of a strict local minimum.** Let `x` be a strict local minimum of a function
`f` on a locally compact Hausdorff space, with `f` continuous on a neighbourhood of `x`. For every
neighbourhood `U` of `x`, every point `y` close enough to `x` has the following property: every
preconnected set containing `y` on which `f` stays at most `f y` lies in `U`.

Applied to the trajectories of a dynamical system along which `f` does not increase, such as the
energy of a Hamiltonian system, this is the Lyapunov stability of `x`. -/
theorem eventually_forall_isPreconnected_subset_of_strictLocalMin {X β : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [LinearOrder β]
    [TopologicalSpace β] [ClosedIicTopology β] [ClosedIciTopology β]
    {f : X → β} {x : X} {s : Set X}
    (hs : s ∈ 𝓝 x) (hf : ContinuousOn f s) (hmin : ∀ᶠ y in 𝓝[≠] x, f x < f y) {U : Set X}
    (hU : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∀ S : Set X, IsPreconnected S → y ∈ S → (∀ z ∈ S, f z ≤ f y) → S ⊆ U := by
  obtain ⟨V, hV, hsub | ⟨c, hxc, hsub⟩⟩ :=
    exists_mem_nhds_forall_isPreconnected_subset_of_strictLocalMin hs hf hmin hU
  · filter_upwards [hV] with y hyV S hS hyS _
    exact hsub S hS ⟨y, hyS, hyV⟩
  filter_upwards [hV, (hf.continuousAt hs).eventually (eventually_lt_nhds hxc)]
    with y hyV hyc S hS hyS hSy
  exact hsub S hS ⟨y, hyS, hyV⟩ fun z hz ↦ (hSy z hz).trans_lt hyc

/-- If the superlevel `{w ≥ -δ}` of a continuous real function `w` is compact, then a closed set
avoiding the zero level of `w` also avoids the band `{|w| ≤ η}` for some `0 < η ≤ δ`. -/
theorem exists_forall_abs_le_notMem {X : Type*} [TopologicalSpace X] {w : X → ℝ}
    (hw : Continuous w) {δ : ℝ} (hδ : 0 < δ) (hK : IsCompact {x | -δ ≤ w x}) {C : Set X}
    (hC : IsClosed C) (hCw : ∀ x ∈ C, w x ≠ 0) :
    ∃ η, 0 < η ∧ η ≤ δ ∧ ∀ x, |w x| ≤ η → x ∉ C := by
  -- On the compact set `{-δ ≤ w} ∩ C`, `|w|` is bounded below by some `c > 0`.
  obtain ⟨c, hc, hcw⟩ := (hK.inter_right hC).exists_forall_le' hw.abs.continuousOn
    fun x hx ↦ abs_pos.2 (hCw x hx.2)
  refine ⟨min δ (c / 2), lt_min hδ (half_pos hc), min_le_left _ _, fun x hx hxC ↦ ?_⟩
  linarith [hcw x ⟨neg_le_of_abs_le (hx.trans (min_le_left _ _)), hxC⟩, min_le_right δ (c / 2)]

/-- A sublevel of a function restricted to a set `S` of a Hausdorff space is not compact if `S`
accumulates at a point `p ∉ S` where the function is continuous and strictly below the level.
Then the sublevel accumulates at `p` as well, so it is not closed. -/
theorem not_isCompact_inter_preimage_Iic {X β : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace β] [LinearOrder β] [ClosedIciTopology β] {f : X → β} {S : Set X} {p : X}
    {r : β} (hpS : p ∈ closure S) (hp : p ∉ S) (hf : ContinuousAt f p) (hr : f p < r) :
    ¬IsCompact (S ∩ f ⁻¹' Iic r) := by
  intro hK
  have hmem : p ∈ closure (S ∩ f ⁻¹' Iic r) := by
    rw [mem_closure_iff_frequently] at hpS ⊢
    exact (hpS.and_eventually (hf.eventually (eventually_lt_nhds hr))).mono
      fun x hx ↦ ⟨hx.1, hx.2.le⟩
  exact hp (hK.isClosed.closure_eq ▸ hmem).1

/-- The sublevels `{f ≤ a}` of `f` increase with `a`. -/
theorem sublevel_mono {X β : Type*} [Preorder β] (f : X → β) :
    Monotone fun a : β ↦ {x | f x ≤ a} :=
  fun _ _ hab ↦ ofPred_subset_ofPred.2 fun _ hx ↦ hx.trans hab

/-- Along a family of levels `a` that is unbounded above, the sublevels `{f ≤ a i}` cover `X`. -/
theorem iUnion_sublevel_eq_univ {X β ι : Type*} [LinearOrder β] (f : X → β) {a : ι → β}
    (ha : ¬BddAbove (range a)) : ⋃ i, {x | f x ≤ a i} = univ :=
  preimage_iUnion.symm.trans <|
    (congrArg (f ⁻¹' ·) (iUnion_Iic_of_not_bddAbove_range ha)).trans preimage_univ

/-- Along a family of levels `a` that is unbounded above, every point has a neighbourhood which is
one of the sublevels `{f ≤ a i}` of a continuous function `f`, namely one with `f x < a i`. So `X`
carries the topology coherent with these sublevels: a set is open as soon as it meets each of them
in a relatively open set. -/
theorem isCoherentWith_range_sublevel {X β ι : Type*} [TopologicalSpace X] [LinearOrder β]
    [TopologicalSpace β] [ClosedIciTopology β] {f : X → β} (hf : Continuous f) {a : ι → β}
    (ha : ¬BddAbove (range a)) : Topology.IsCoherentWith (range fun i ↦ {x | f x ≤ a i}) := by
  refine .of_nhds fun x ↦ ?_
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := not_bddAbove_iff.1 ha (f x)
  exact ⟨_, mem_range_self i, Filter.mem_of_superset ((isOpen_Iio.preimage hf).mem_nhds hi)
    fun _ hy ↦ le_of_lt hy⟩

open Filter in
/-- The sublevels `{f ≤ a k}` along levels `a k` tending to infinity cover `X`. -/
theorem iUnion_sublevel_eq_univ_of_tendsto {X ι β : Type*} [Preorder β] (f : X → β)
    {l : Filter ι} [l.NeBot] {a : ι → β} (ha : Tendsto a l atTop) :
    ⋃ k, {x | f x ≤ a k} = univ :=
  eq_univ_of_forall fun x ↦ mem_iUnion.2 (ha.eventually_ge_atTop (f x)).exists

open Filter Topology in
/-- For continuous `f`, the space carries the topology coherent with the sublevels `{f ≤ a k}`
along levels `a k` tending to infinity: every point has one of them as a neighbourhood. -/
theorem isCoherentWith_range_sublevel_of_tendsto {X ι β : Type*} [TopologicalSpace X]
    [LinearOrder β] [TopologicalSpace β] [ClosedIciTopology β] {f : X → β}
    (hf : Continuous f) {l : Filter ι} [l.NeBot] {a : ι → β} (ha : Tendsto a l atTop) :
    IsCoherentWith (range fun k ↦ {x | f x ≤ a k}) := .of_nhds fun x ↦ by
  by_cases hx : ∃ k, f x < a k
  · -- Then the open set `{f < a k}` is a neighbourhood of `x` inside `{f ≤ a k}`.
    obtain ⟨k, hk⟩ := hx
    exact ⟨_, ⟨k, rfl⟩, mem_of_superset ((isOpen_Iio.preimage hf).mem_nhds hk)
      fun _ hy ↦ le_of_lt hy⟩
  -- Otherwise no level exceeds `f x`, so `f x` is the largest value of `f`, and the sublevel at a
  -- level `a k ≥ f x` is the whole space.
  obtain ⟨k, hk⟩ := (ha.eventually_ge_atTop (f x)).exists
  refine ⟨_, ⟨k, rfl⟩, mem_of_superset univ_mem fun y _ ↦ ?_⟩
  obtain ⟨j, hj⟩ := (ha.eventually_ge_atTop (f y)).exists
  exact hj.trans ((not_lt.1 fun h ↦ hx ⟨j, h⟩).trans hk)

/-- The inclusion `{f ≤ a} → {f ≤ b}` of sublevels of `f`, for `a ≤ b`. -/
def sublevelInclusion {X β : Type*} [TopologicalSpace X] [Preorder β] (f : X → β) (a b : β)
    (hab : a ≤ b) : C({x | f x ≤ a}, {x | f x ≤ b}) :=
  ContinuousMap.inclusion (sublevel_mono f hab)

@[simp]
theorem coe_sublevelInclusion_apply {X β : Type*} [TopologicalSpace X] [Preorder β] (f : X → β)
    {a b : β} (hab : a ≤ b) (x : {x | f x ≤ a}) : (sublevelInclusion f a b hab x : X) = x :=
  (rfl)

/-- Including `{f ≤ a}` into `{f ≤ b}` and then into `{f ≤ c}` is the inclusion of `{f ≤ a}` into
`{f ≤ c}`. -/
@[simp]
theorem sublevelInclusion_sublevelInclusion {X β : Type*} [TopologicalSpace X] [Preorder β]
    (f : X → β) {a b c : β} (hab : a ≤ b) (hbc : b ≤ c) (x : {x | f x ≤ a}) :
    sublevelInclusion f b c hbc (sublevelInclusion f a b hab x) =
      sublevelInclusion f a c (hab.trans hbc) x :=
  Subtype.ext (rfl)

/-- A retraction `r` of `{f ≤ b}` onto `{f ≤ a}`, one with
`r ∘ TauCeti.sublevelInclusion f a b = id`, fixes the points of `{f ≤ b}` at which `f ≤ a`. -/
theorem coe_apply_of_leftInverse_sublevelInclusion {X β : Type*} [TopologicalSpace X] [Preorder β]
    {f : X → β} {a b : β} {hab : a ≤ b} {r : {x | f x ≤ b} → {x | f x ≤ a}}
    (hr : ∀ x, r (sublevelInclusion f a b hab x) = x) (x : {x | f x ≤ b}) (hx : f x ≤ a) :
    (r x : X) = x :=
  congrArg Subtype.val (hr ⟨x, hx⟩)

/-- A map `r : {f ≤ b} → {f ≤ a}` which fixes the points of `{f ≤ b}` at which `f ≤ a` sends such
a point `x` to the same point `y = x` of `{f ≤ a}`. -/
theorem apply_eq_mk_of_coe_apply_eq {X β : Type*} [Preorder β] {f : X → β} {a b : β}
    {r : {x | f x ≤ b} → {x | f x ≤ a}} (hr : ∀ x : {x | f x ≤ b}, f x ≤ a → (r x : X) = x)
    (x : {x | f x ≤ b}) {y : X} (hy : f y ≤ a) (hxy : (x : X) = y) : r x = ⟨y, hy⟩ :=
  Subtype.ext ((hr x (hxy ▸ hy)).trans hxy)

/-- The inclusion `{f ≤ a} → {f ≤ b}` of sublevels is the inclusion of sets. -/
theorem sublevelInclusion_eq_inclusion {X β : Type*} [TopologicalSpace X] [Preorder β]
    (f : X → β) {a b : β} (hab : a ≤ b) :
    sublevelInclusion f a b hab =
      ContinuousMap.inclusion (ofPred_subset_ofPred.2 fun _ hx ↦ hx.trans hab) :=
  (rfl)

/-- The range of the inclusion `{f ≤ a} → {f ≤ b}` consists of the points of `{f ≤ b}` at which
`f ≤ a`. -/
theorem range_sublevelInclusion {X β : Type*} [TopologicalSpace X] [Preorder β] (f : X → β)
    {a b : β} (hab : a ≤ b) :
    range (sublevelInclusion f a b hab) = ((↑) ⁻¹' {x | f x ≤ a} : Set {x | f x ≤ b}) :=
  range_inclusion (sublevel_mono f hab)

/-- The inclusion `f⁻¹(c) → {f ≤ c}` of a level of `f` into its sublevel. -/
def levelInclusion {X β : Type*} [TopologicalSpace X] [Preorder β] (f : X → β) (c : β) :
    C({x // f x = c}, {x | f x ≤ c}) :=
  ⟨fun y ↦ ⟨y, y.property.le⟩, continuous_subtypeVal.subtype_mk _⟩

@[simp]
theorem coe_levelInclusion_apply {X β : Type*} [TopologicalSpace X] [Preorder β] (f : X → β)
    (c : β) (y : {x // f x = c}) : (levelInclusion f c y : X) = y :=
  (rfl)

/-- The range of the inclusion `f⁻¹(c) → {f ≤ c}` consists of the points of `{f ≤ c}` at which
`f = c`. -/
theorem range_levelInclusion {X β : Type*} [TopologicalSpace X] [Preorder β] (f : X → β)
    (c : β) : range (levelInclusion f c) = {y : {x | f x ≤ c} | f y = c} := by
  ext y
  exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.property, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩

/-- **The open sublevel is the complement of the level in the closed sublevel.** If `U` is the
open sublevel `{f < c}`, its inclusion into the sublevel `{f ≤ c}` has range the complement of
the range of the level `f⁻¹(c)`. -/
theorem range_inclusion_eq_compl_range_levelInclusion {X β : Type*} [TopologicalSpace X]
    [PartialOrder β] {f : X → β} {c : β} {U : Set X} (hU : ∀ x, x ∈ U ↔ f x < c)
    (h : U ⊆ {x | f x ≤ c}) :
    range (inclusion h) = (range (levelInclusion f c))ᶜ := by
  ext y
  rw [range_inclusion, range_levelInclusion, mem_compl_iff]
  exact (hU y).trans y.property.lt_iff_ne

/-- The inclusion of the sublevel `{f ≤ a}` onto the points of the sublevel `{f ≤ b}` at which
`f ≤ a`, for `a ≤ b`, as a homeomorphism: `TauCeti.sublevelInclusion f a b hab` with its codomain
restricted to its range. -/
def sublevelInclusionHomeomorph {X β : Type*} [TopologicalSpace X] [Preorder β] (f : X → β)
    (a b : β) (hab : a ≤ b) : {x | f x ≤ a} ≃ₜ {y : {x | f x ≤ b} | f y ≤ a} where
  toFun x := ⟨sublevelInclusion f a b hab x, x.property⟩
  invFun y := ⟨y.val.val, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (map_continuous _).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_sublevelInclusionHomeomorph_apply {X β : Type*} [TopologicalSpace X] [Preorder β]
    (f : X → β) {a b : β} (hab : a ≤ b) (x : {x | f x ≤ a}) :
    (sublevelInclusionHomeomorph f a b hab x : {x | f x ≤ b}) = sublevelInclusion f a b hab x :=
  (rfl)

theorem coe_coe_sublevelInclusionHomeomorph_apply {X β : Type*} [TopologicalSpace X]
    [Preorder β] (f : X → β) {a b : β} (hab : a ≤ b) (x : {x | f x ≤ a}) :
    ((sublevelInclusionHomeomorph f a b hab x : {x | f x ≤ b}) : X) = x := by
  simp

@[simp]
theorem coe_sublevelInclusionHomeomorph_symm_apply {X β : Type*} [TopologicalSpace X]
    [Preorder β] (f : X → β) {a b : β} (hab : a ≤ b) (y : {y : {x | f x ≤ b} | f y ≤ a}) :
    ((sublevelInclusionHomeomorph f a b hab).symm y : X) = y :=
  (rfl)

/-- When `f` is bounded above by `b` everywhere on `X`, the sublevel `{f ≤ b}` is homeomorphic to
`X` via `Subtype.val`. -/
def sublevelHomeomorphUniv {X β : Type*} [TopologicalSpace X] [LE β] {f : X → β} {b : β}
    (hfb : ∀ x, f x ≤ b) : {x | f x ≤ b} ≃ₜ X :=
  (Homeomorph.setCongr (eq_univ_of_forall hfb)).trans (Homeomorph.Set.univ X)

@[simp]
theorem coe_sublevelHomeomorphUniv {X β : Type*} [TopologicalSpace X] [LE β] {f : X → β} {b : β}
    (hfb : ∀ x, f x ≤ b) : ⇑(sublevelHomeomorphUniv hfb) = Subtype.val :=
  (rfl)

@[simp]
theorem sublevelHomeomorphUniv_symm_apply {X β : Type*} [TopologicalSpace X] [LE β] {f : X → β}
    {b : β} (hfb : ∀ x, f x ≤ b) (x : X) :
    (sublevelHomeomorphUniv hfb).symm x = ⟨x, hfb x⟩ :=
  (rfl)

/-- When `f ≤ b` everywhere on `X`, composing `TauCeti.sublevelInclusion f a b hab` with
`TauCeti.sublevelHomeomorphUniv hfb` gives the subtype inclusion `{f ≤ a} ↪ X`. -/
@[simp]
theorem coe_sublevelHomeomorphUniv_comp_sublevelInclusion {X β : Type*} [TopologicalSpace X]
    [Preorder β] {f : X → β} {a b : β} (hab : a ≤ b) (hfb : ∀ x, f x ≤ b) :
    ContinuousMap.comp (sublevelHomeomorphUniv hfb).toContinuousMap
        (sublevelInclusion f a b hab) =
      ContinuousMap.subtypeVal {x | f x ≤ a} :=
  (rfl)

open CategoryTheory in
/-- Categorical form of `TauCeti.coe_sublevelHomeomorphUniv_comp_sublevelInclusion` in `TopCat`. -/
theorem sublevelInclusion_comp_sublevelHomeomorphUniv {X : Type u} [TopologicalSpace X]
    {β : Type*} [Preorder β] {f : X → β} {a b : β} (hab : a ≤ b) (hfb : ∀ x, f x ≤ b) :
    TopCat.ofHom (sublevelInclusion f a b hab) ≫
        (TopCat.isoOfHomeo (X := TopCat.of ↥{x | f x ≤ b}) (Y := TopCat.of X)
          (sublevelHomeomorphUniv hfb)).hom =
      TopCat.ofHom (ContinuousMap.subtypeVal {x | f x ≤ a}) := by
  ext x
  simp

/-- For continuous `f`, the inclusion `{f ≤ a} → {f ≤ b}` of sublevels is a closed embedding. -/
theorem isClosedEmbedding_sublevelInclusion {X β : Type*} [TopologicalSpace X] [Preorder β]
    [TopologicalSpace β] [ClosedIicTopology β] {f : X → β} (hf : Continuous f) {a b : β}
    (hab : a ≤ b) : Topology.IsClosedEmbedding (sublevelInclusion f a b hab) :=
  .inclusion (sublevel_mono f hab)
    ((isClosed_Iic.preimage hf).preimage continuous_subtypeVal)

/-- The sublevel pair `({f ≤ b}, {f ≤ a})` of a function `f` for `a ≤ b`, as a pair of subspaces
of `X`. -/
abbrev sublevelPair {X : Type*} [TopologicalSpace X] {β : Type*} [Preorder β] (f : X → β)
    {a b : β} (hab : a ≤ b) : TopPair :=
  TopPair.ofInclusion (X := TopCat.of X) (sublevel_mono f hab)

/-- Read in `X`, the subspace of the sublevel pair `({f ≤ b}, {f ≤ a})` is `{f ≤ a}`. -/
theorem image_val_range_sublevelPair_map {X : Type*} [TopologicalSpace X] {β : Type*} [Preorder β]
    (f : X → β) {a b : β} (hab : a ≤ b) :
    ((↑) : {x | f x ≤ b} → X) '' range (sublevelPair f hab).map = {x | f x ≤ a} := by
  rw [TopPair.range_ofInclusion_map]
  exact (Subtype.image_preimage_coe _ _).trans (inter_eq_right.2 (sublevel_mono f hab))

/-- The band pair `(f⁻¹[a, b], f⁻¹(a))` of a function `f` for `a ≤ b`: the band of values between
`a` and `b`, relative to its lower level. -/
abbrev bandPair {X : Type*} [TopologicalSpace X] {β : Type*} [Preorder β] (f : X → β) {a b : β}
    (hab : a ≤ b) : TopPair :=
  TopPair.ofInclusion (X := TopCat.of X) (preimage_mono (singleton_subset_iff.2 ⟨le_rfl, hab⟩) :
    f ⁻¹' {a} ⊆ f ⁻¹' Icc a b)

/-- The upper band pair `(f⁻¹[a, b], f⁻¹(b))` of a function `f` for `a ≤ b`: the band of values
between `a` and `b`, relative to its upper level. -/
abbrev upperBandPair {X : Type*} [TopologicalSpace X] {β : Type*} [Preorder β] (f : X → β)
    {a b : β} (hab : a ≤ b) : TopPair :=
  TopPair.ofInclusion (X := TopCat.of X) (preimage_mono (singleton_subset_iff.2 ⟨hab, le_rfl⟩) :
    f ⁻¹' {b} ⊆ f ⁻¹' Icc a b)

/-- The inclusion `(f⁻¹[a, b], f⁻¹(a)) ⟶ ({f ≤ b}, {f ≤ a})` of the band pair into the sublevel
pair. -/
def bandPairInclusion {X : Type*} [TopologicalSpace X] {β : Type*} [Preorder β] (f : X → β)
    {a b : β} (hab : a ≤ b) : bandPair f hab ⟶ sublevelPair f hab :=
  TopPair.ofInclusionMap _ _ (ContinuousMap.inclusion fun _ hx ↦ (hx : f _ ∈ Icc a b).2)
    fun _ hx ↦ (hx : f _ = a).le

/-- On ambient spaces, the inclusion of the band pair into the sublevel pair is the inclusion of
the band `f⁻¹[a, b]` into the sublevel `{f ≤ b}`. -/
@[simp]
theorem bandPairInclusion_fst {X : Type*} [TopologicalSpace X] {β : Type*} [Preorder β]
    (f : X → β) {a b : β} (hab : a ≤ b) :
    TopPair.Hom.fst (bandPairInclusion f hab) =
      TopCat.ofHom (ContinuousMap.inclusion fun _ hx ↦ (hx : f _ ∈ Icc a b).2) := by
  ext x
  exact TopPair.ofInclusionMap_fst_apply _ _ x

/-- The inclusion `({f ≤ b}, {f ≤ a}) ⟶ ({f ≤ b'}, {f ≤ a'})` of sublevel pairs of a function `f`,
for `a ≤ a'` and `b ≤ b'`. -/
def sublevelPairInclusion {X : Type*} [TopologicalSpace X] {β : Type*} [Preorder β]
    (f : X → β) {a b a' b' : β} (hab : a ≤ b) (ha'b' : a' ≤ b') (haa' : a ≤ a') (hbb' : b ≤ b') :
    sublevelPair f hab ⟶ sublevelPair f ha'b' :=
  TopPair.ofInclusionMap _ _ (ContinuousMap.inclusion (sublevel_mono f hbb'))
    fun _ hx ↦ sublevel_mono f haa' hx

/-- The inclusion of sublevel pairs is the map of pairs induced by the inclusion of the sublevel
`{f ≤ b}` into the sublevel `{f ≤ b'}`. -/
theorem sublevelPairInclusion_eq_ofInclusionMap {X : Type*} [TopologicalSpace X] {β : Type*}
    [Preorder β] (f : X → β) {a b a' b' : β} (hab : a ≤ b) (ha'b' : a' ≤ b') (haa' : a ≤ a')
    (hbb' : b ≤ b') :
    sublevelPairInclusion f hab ha'b' haa' hbb' =
      TopPair.ofInclusionMap _ _ (ContinuousMap.inclusion (sublevel_mono f hbb'))
        fun _ hx ↦ sublevel_mono f haa' hx :=
  (rfl)

/-- On ambient spaces, the inclusion of sublevel pairs is the inclusion of the sublevel `{f ≤ b}`
into the sublevel `{f ≤ b'}`. -/
@[simp]
theorem sublevelPairInclusion_fst {X : Type*} [TopologicalSpace X] {β : Type*} [Preorder β]
    (f : X → β) {a b a' b' : β} (hab : a ≤ b) (ha'b' : a' ≤ b') (haa' : a ≤ a') (hbb' : b ≤ b') :
    TopPair.Hom.fst (sublevelPairInclusion f hab ha'b' haa' hbb') =
      TopCat.ofHom (ContinuousMap.inclusion (sublevel_mono f hbb')) :=
  TopPair.ofInclusionMap_fst _ _

open CategoryTheory in
/-- The inclusion of a sublevel pair into itself is the identity. -/
@[simp]
theorem sublevelPairInclusion_self {X : Type*} [TopologicalSpace X] {β : Type*} [Preorder β]
    (f : X → β) {a b : β} (hab : a ≤ b) :
    sublevelPairInclusion f hab hab le_rfl le_rfl = 𝟙 (sublevelPair f hab) :=
  TopPair.ofInclusionMap_id

open CategoryTheory in
/-- A composite of inclusions of sublevel pairs is the inclusion of sublevel pairs. -/
@[reassoc (attr := simp)]
theorem sublevelPairInclusion_comp_sublevelPairInclusion {X : Type*} [TopologicalSpace X]
    {β : Type*} [Preorder β] (f : X → β) {a b a' b' a'' b'' : β} (hab : a ≤ b) (ha'b' : a' ≤ b')
    (ha''b'' : a'' ≤ b'') (haa' : a ≤ a') (hbb' : b ≤ b') (ha'a'' : a' ≤ a'')
    (hb'b'' : b' ≤ b'') :
    sublevelPairInclusion f hab ha'b' haa' hbb' ≫
        sublevelPairInclusion f ha'b' ha''b'' ha'a'' hb'b'' =
      sublevelPairInclusion f hab ha''b'' (haa'.trans ha'a'') (hbb'.trans hb'b'') :=
  (TopPair.ofInclusionMap_comp _ _ _ _ _).symm

section SublevelPairMap

open CategoryTheory

variable {X X' : Type u} [TopologicalSpace X] [TopologicalSpace X'] {β : Type*} [Preorder β]
  {f : X → β} {f' : X' → β}

/-- The map of sublevel pairs `({f ≤ b}, {f ≤ a}) ⟶ ({f' ≤ b}, {f' ≤ a})` induced by a continuous
map `g : X → X'` which does not raise values, `f' (g x) ≤ f x`. For instance a homeomorphism
`σ : X ≃ₜ X'` induces it for `f = f' ∘ σ`. -/
def sublevelPairMap (g : C(X, X')) (hg : ∀ x, f' (g x) ≤ f x) {a b : β} (hab : a ≤ b) :
    sublevelPair f hab ⟶ sublevelPair f' hab :=
  have hmaps : MapsTo g {x | f x ≤ b} {y | f' y ≤ b} := fun x hx ↦ (hg x).trans hx
  TopPair.ofInclusionMap _ _ ⟨hmaps.restrict, g.continuous.restrict hmaps⟩
    fun x hx ↦ (hg x).trans hx

@[simp]
theorem coe_sublevelPairMap_fst_apply (g : C(X, X')) (hg : ∀ x, f' (g x) ≤ f x) {a b : β}
    (hab : a ≤ b) (x : (sublevelPair f hab).fst) :
    (TopPair.Hom.fst (sublevelPairMap g hg hab) x).val = g x.val :=
  congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply _ _ x)

@[simp]
theorem coe_sublevelPairMap_snd_apply (g : C(X, X')) (hg : ∀ x, f' (g x) ≤ f x) {a b : β}
    (hab : a ≤ b) (x : (sublevelPair f hab).snd) :
    (TopPair.Hom.snd (sublevelPairMap g hg hab) x).val = g x.val :=
  TopPair.ofInclusionMap_snd_apply _ _ x

/-- The identity induces the identity of each sublevel pair. -/
@[simp]
theorem sublevelPairMap_id {a b : β} (hab : a ≤ b) :
    sublevelPairMap (f := f) (ContinuousMap.id X) (fun _ ↦ le_rfl) hab = 𝟙 _ :=
  -- The restriction of `id` to `{f ≤ b}`, `fun x ↦ ⟨x.val, _⟩`, is `ContinuousMap.id` up to
  -- structure eta for subtypes, so this is `TopPair.ofInclusionMap_id`.
  TopPair.ofInclusionMap_id

/-- A composite of maps which do not raise values induces the composite of the maps of sublevel
pairs. -/
@[reassoc]
theorem sublevelPairMap_comp {X'' : Type u} [TopologicalSpace X''] {f'' : X'' → β}
    (g : C(X, X')) (hg : ∀ x, f' (g x) ≤ f x) (g' : C(X', X'')) (hg' : ∀ x, f'' (g' x) ≤ f' x)
    {a b : β} (hab : a ≤ b) :
    sublevelPairMap (g'.comp g) (fun x ↦ (hg' (g x)).trans (hg x)) hab =
      sublevelPairMap g hg hab ≫ sublevelPairMap g' hg' hab := by
  -- The restriction of `g'.comp g` is not syntactically a composite of restrictions, so
  -- `TopPair.ofInclusionMap_comp` does not rewrite here; compare the maps of ambient spaces.
  refine TopPair.hom_ext_of_fst _ ?_
  ext x
  apply Subtype.ext
  simp

/-- The isomorphism of sublevel pairs `({f' ∘ σ ≤ b}, {f' ∘ σ ≤ a}) ≅ ({f' ≤ b}, {f' ≤ a})`
induced by a homeomorphism `σ : X ≃ₜ X'`, with inverse induced by `σ.symm`. -/
@[expose, simps]
def sublevelPairIsoOfHomeomorph (σ : X ≃ₜ X') (f' : X' → β) {a b : β} (hab : a ≤ b) :
    sublevelPair (f' ∘ σ) hab ≅ sublevelPair f' hab where
  hom := sublevelPairMap σ.toContinuousMap (fun _ ↦ le_rfl) hab
  inv := sublevelPairMap σ.symm.toContinuousMap (fun _ ↦ by simp) hab
  hom_inv_id := by
    refine (sublevelPairMap_comp (f'' := f' ∘ σ) _ _ _ (fun _ ↦ by simp) hab).symm.trans ?_
    rw [← sublevelPairMap_id]
    congr 1
    exact σ.symm_comp_toContinuousMap
  inv_hom_id := by
    refine (sublevelPairMap_comp (f' := f' ∘ σ) _ (fun _ ↦ by simp) _ (fun _ ↦ le_rfl)
      hab).symm.trans ?_
    rw [← sublevelPairMap_id]
    congr 1
    exact σ.toContinuousMap_comp_symm

/-- The inclusions `({f ≤ b₁}, {f ≤ a₁}) ⟶ ({f ≤ b₂}, {f ≤ a₂})` of sublevel pairs, for `a₁ ≤ a₂`
and `b₁ ≤ b₂`, commute with the maps of sublevel pairs induced by a continuous map `g` with
`f' ∘ g ≤ f`. -/
@[reassoc]
theorem sublevelPairInclusion_comp_sublevelPairMap (g : C(X, X')) (hg : ∀ x, f' (g x) ≤ f x)
    {a₁ b₁ a₂ b₂ : β} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    sublevelPairInclusion f h₁ h₂ ha hb ≫ sublevelPairMap g hg h₂ =
      sublevelPairMap g hg h₁ ≫ sublevelPairInclusion f' h₁ h₂ ha hb :=
  TopPair.ofInclusionMap_comp_ofInclusionMap_eq _ _ _ _ _ _ _ _ fun _ ↦ rfl

end SublevelPairMap

section Neg

variable {X : Type*} [TopologicalSpace X] {β : Type*} [AddCommGroup β] [PartialOrder β]
  [IsOrderedAddMonoid β] (f : X → β)

omit [TopologicalSpace X] in
/-- The band `(-f)⁻¹[-b, -a]` of `-f` is the band `f⁻¹[a, b]` of `f`. -/
@[simp]
theorem preimage_neg_Icc_neg (a b : β) : (-f) ⁻¹' Icc (-b) (-a) = f ⁻¹' Icc a b := by
  ext x
  simp [and_comm]

/-- Negating a function exchanges the two levels of a band: the band pair
`((-f)⁻¹[-b, -a], (-f)⁻¹(-b))` of `-f` is the upper band pair `(f⁻¹[a, b], f⁻¹(b))` of `f`. -/
theorem bandPair_neg {a b : β} (hab : a ≤ b) :
    bandPair (-f) (neg_le_neg hab) = upperBandPair f hab := by
  have hlevel : (-f) ⁻¹' {-b} = f ⁻¹' {b} := by ext; simp
  exact TopPair.ofInclusion_congr (X := TopCat.of X) _ _ hlevel (preimage_neg_Icc_neg f a b)

end Neg

section Functor

open CategoryTheory Limits

variable {X : Type u} [TopologicalSpace X] {β : Type*} [Preorder β] (f : X → β)

/-- The sublevels `{f ≤ b}` of `f` as a functor from the levels to topological spaces. The map
for `a ≤ b` is the embedding of the sublevel pair `TauCeti.sublevelPair f : ({f ≤ b}, {f ≤ a})`. -/
@[expose, simps]
def sublevelFunctor : β ⥤ TopCat.{u} where
  obj b := TopCat.of {x | f x ≤ b}
  map h := (sublevelPair f (leOfHom h)).map

/-- The cocone over `TauCeti.sublevelFunctor f` with apex `X`, whose legs are the inclusions of
the sublevels into `X`. -/
@[expose, simps]
def sublevelCocone : Cocone (sublevelFunctor f) where
  pt := TopCat.of X
  ι := { app b := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ }

end Functor

/-- **Deformation of sublevels along a unit-speed descent.** Let `φ t` be a continuous motion of
`X`, with `φ 0` the identity, which lowers `f` at unit speed through the band `a ≤ f ≤ b`: if
`f x ≤ b` and `f x - t ≥ a` with `t ≥ 0`, then `f (φ t x) = f x - t`. Moving each point of
`{f ≤ b}` for the time `max (f x - a) 0`, which brings it to the level `a` if `a ≤ f x` and leaves
it fixed if `f x ≤ a`, is a retraction `r` of `{f ≤ b}` onto `{f ≤ a}`, and moving it only part of
the way is a homotopy from the inclusion of `r` to the identity fixing `{f ≤ a}` pointwise. -/
theorem exists_sublevelDeformation_of_apply_eq_sub {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) (φ : ℝ → X → X)
    (hφ : Continuous (Function.uncurry φ)) (hφ0 : ∀ x, φ 0 x = x)
    (hφf : ∀ x t, 0 ≤ t → a ≤ f x - t → f x ≤ b → f (φ t x) = f x - t) :
    ∃ r : C({x | f x ≤ b}, {x | f x ≤ a}),
      (∀ x, (r x : X) = φ (max (f x - a) 0) x) ∧
      (∀ x, r (sublevelInclusion f a b hab x) = x) ∧
      Nonempty (ContinuousMap.HomotopyRel
        ((sublevelInclusion f a b hab).comp r)
        (ContinuousMap.id _) {x | f x ≤ a}) := by
  -- Each point of `{f ≤ b}` needs the time `τ x = max (f x - a) 0` to reach `{f ≤ a}`.
  set τ : X → ℝ := fun x ↦ max (f x - a) 0
  have hτ : Continuous τ := (hf.sub continuous_const).max continuous_const
  have hτ0 : ∀ x, f x ≤ a → τ x = 0 := fun x hx ↦ max_eq_right (by linarith)
  have hfφ : ∀ x, f x ≤ b → ∀ s : ℝ, 0 ≤ s → s ≤ 1 → f (φ (s * τ x) x) = f x - s * τ x := by
    intro x hx s hs0 hs1
    by_cases hxa : f x ≤ a
    · simp [hτ0 x hxa, hφ0]
    · have hτx : τ x = f x - a := max_eq_left (by linarith)
      refine hφf x _ (by rw [hτx]; nlinarith) ?_ hx
      rw [hτx]
      nlinarith
  have hra : ∀ x : {x | f x ≤ b}, φ (τ x.val) x.val ∈ {x | f x ≤ a} := fun x ↦ by
    have h := hfφ x.val x.property 1 zero_le_one le_rfl
    rw [one_mul] at h
    rw [mem_ofPred_eq, h]
    linarith [le_max_left (f x.val - a) 0]
  obtain ⟨r, hr⟩ : ∃ r : C({x | f x ≤ b}, {x | f x ≤ a}), ∀ x, (r x : X) = φ (τ x.val) x.val :=
    ⟨⟨fun x ↦ ⟨φ (τ x.val) x.val, hra x⟩,
      (hφ.comp ((hτ.comp continuous_subtypeVal).prodMk continuous_subtypeVal)).subtype_mk _⟩,
      fun _ ↦ rfl⟩
  refine ⟨r, hr, fun x ↦ Subtype.ext ?_, ⟨?_⟩⟩
  · simp [hr, hτ0 x.val x.property, hφ0]
  have hHb : ∀ p : unitInterval × {x | f x ≤ b},
      φ ((1 - (p.1 : ℝ)) * τ p.2.val) p.2.val ∈ {x | f x ≤ b} := fun p ↦ by
    have h := hfφ p.2.val p.2.property (1 - p.1)
        (by linarith [p.1.property.2]) (by linarith [p.1.property.1])
    have hb : f p.2.val ≤ b := p.2.property
    have : 0 ≤ (1 - (p.1 : ℝ)) * τ p.2.val := mul_nonneg
        (by linarith [p.1.property.2]) (le_max_right _ _)
    rw [mem_ofPred_eq, h]
    linarith
  have hx : Continuous fun p : unitInterval × {x | f x ≤ b} ↦ (p.2 : X) :=
    continuous_subtypeVal.comp continuous_snd
  exact
    { toFun := fun p ↦ ⟨φ ((1 - (p.1 : ℝ)) * τ p.2.val) p.2.val, hHb p⟩
      continuous_toFun := (hφ.comp (((continuous_const.sub
        (continuous_subtypeVal.comp continuous_fst)).mul (hτ.comp hx)).prodMk hx)).subtype_mk _
      map_zero_left := fun x ↦ Subtype.ext <| by simp [hr]
      map_one_left := fun x ↦ Subtype.ext <| by simp [hφ0]
      prop' := fun t x hx ↦ Subtype.ext <| by simp [hr, hτ0 x.val hx, hφ0] }

end TauCeti

namespace IsCompact

/-- If a sublevel `{f ≤ b}` is compact and `f` is lower semicontinuous on it, then `f` is bounded
below by a value `a < b` which it never attains, so the sublevel `{f ≤ a}` is empty. -/
theorem exists_lt_forall_lt_of_sublevel {X β : Type*} [TopologicalSpace X]
    [LinearOrder β] [NoMinOrder β] {f : X → β} {b : β} (hcompact : IsCompact {x | f x ≤ b})
    (hf : LowerSemicontinuousOn f {x | f x ≤ b}) : ∃ a < b, ∀ x, a < f x := by
  have : Nonempty β := ⟨b⟩
  obtain ⟨m, hm⟩ := hf.bddBelow_of_isCompact hcompact
  obtain ⟨a, ha⟩ := exists_lt (min m b)
  have hab : a < b := ha.trans_le (min_le_right m b)
  refine ⟨a, hab, fun x ↦ ?_⟩
  rcases le_or_gt (f x) b with hx | hx
  · exact ha.trans_le ((min_le_left m b).trans (hm (mem_image_of_mem f hx)))
  · exact hab.trans hx

end IsCompact

namespace Topology.IsInducing

/-- Let `j : M → X` be an inducing map and `F : X → β`. A compact band `F⁻¹[a, b]` of `F` has
compact preimage band `(F ∘ j)⁻¹[a, b]` as soon as `F < a` off the range of `j`, so that the band
lies in the range of `j`. -/
theorem isCompact_comp_preimage_Icc {M X β : Type*} [TopologicalSpace M] [TopologicalSpace X]
    [Preorder β] {j : M → X} {F : X → β} (hj : IsInducing j) {a b : β}
    (hA : ∀ x ∉ range j, F x < a) (hcompact : IsCompact (F ⁻¹' Icc a b)) :
    IsCompact ((F ∘ j) ⁻¹' Icc a b) :=
  hj.isCompact_preimage' hcompact fun x hx ↦ by
    by_contra hxj
    exact (hA x hxj).not_ge hx.1

end Topology.IsInducing

namespace Flow

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {a b : ℝ} (φ : Flow ℝ X)

/-- **Sublevels along a unit-speed descent.** Let `φ` be a flow along whose lines `f` never
increases in positive time, and which lowers `f` at unit speed through the band `a ≤ f ≤ b`. Then
the time-`(b - a)` map of `φ` carries a point into `{f ≤ a}` exactly when the point lies in
`{f ≤ b}`. -/
theorem apply_le_iff_of_apply_eq_sub (hf : Continuous f) (hab : a ≤ b)
    (hanti : ∀ x, AntitoneOn (fun t ↦ f (φ t x)) (Ici 0))
    (hφf : ∀ x t, 0 ≤ t → a ≤ f x - t → f x ≤ b → f (φ t x) = f x - t) (x : X) :
    f (φ (b - a) x) ≤ a ↔ f x ≤ b := by
  have hba : (0 : ℝ) ≤ b - a := sub_nonneg.2 hab
  constructor
  · intro h
    by_contra! hb
    -- The flow line of `x` crosses the level `b` at a positive time `t₀ ≤ b - a`, and from there
    -- descends at unit speed for the remaining time `b - a - t₀`, staying strictly above `a`.
    obtain ⟨t₀, ⟨ht₀, ht₀'⟩, hft₀⟩ : ∃ t₀ ∈ Icc 0 (b - a), f (φ t₀ x) = b :=
      intermediate_value_Icc' hba
      (hf.comp (φ.continuous continuous_id continuous_const)).continuousOn
      ⟨h.trans hab, by simpa using hb.le⟩
    have ht₀pos : 0 < t₀ := by
      refine ht₀.lt_of_ne fun h0 ↦ ?_
      rw [← h0, Flow.map_zero_apply] at hft₀
      linarith
    have hft : f (φ (b - a - t₀) (φ t₀ x)) = f (φ t₀ x) - (b - a - t₀) :=
      hφf _ _ (by linarith) (by rw [hft₀]; linarith) hft₀.le
    rw [← Flow.map_add, sub_add_cancel] at hft
    linarith
  · intro hb
    rcases le_or_gt (f x) a with hxa | hxa
    · calc f (φ (b - a) x) ≤ f (φ 0 x) := hanti x (mem_Ici.2 le_rfl) hba hba
        _ ≤ a := by rwa [Flow.map_zero_apply]
    · have h1 := hφf x (f x - a) (by linarith) (by linarith) hb
      calc f (φ (b - a) x) ≤ f (φ (f x - a) x) :=
            hanti x (mem_Ici.2 (by linarith)) (mem_Ici.2 hba) (by linarith)
        _ = a := by rw [h1]; ring

/-- **Levels along a unit-speed descent.** Under the hypotheses of
`Flow.apply_le_iff_of_apply_eq_sub`, suppose moreover that `f` drops strictly below `a`
along the flow line of every point of the level `f⁻¹(a)`. Then the time-`(b - a)` map of `φ`
carries a point into `f⁻¹(a)` exactly when the point lies in `f⁻¹(b)`. -/
theorem apply_eq_iff_of_apply_eq_sub (hf : Continuous f) (hab : a ≤ b)
    (hanti : ∀ x, AntitoneOn (fun t ↦ f (φ t x)) (Ici 0))
    (hφf : ∀ x t, 0 ≤ t → a ≤ f x - t → f x ≤ b → f (φ t x) = f x - t)
    (hφa : ∀ x t, f x = a → 0 < t → f (φ t x) < a) (x : X) :
    f (φ (b - a) x) = a ↔ f x = b := by
  constructor
  · intro h
    have hb := (φ.apply_le_iff_of_apply_eq_sub hf hab hanti hφf x).1 h.le
    refine hb.eq_of_not_lt fun hb' ↦ ?_
    rcases lt_or_ge (f x) a with hxa | hxa
    · -- Below the level `a`, the flow line never rises back to `a`.
      have := hanti x (mem_Ici.2 le_rfl) (mem_Ici.2 (sub_nonneg.2 hab)) (sub_nonneg.2 hab)
      simp only [Flow.map_zero_apply] at this
      linarith
    · -- The flow line reaches the level `a` at time `f x - a < b - a`, and then drops below it.
      have h1 := hφf x (f x - a) (by linarith) (by linarith) hb
      have h2 := hφa (φ (f x - a) x) (b - f x) (by rw [h1]; ring) (by linarith)
      rw [← Flow.map_add, show b - f x + (f x - a) = b - a by ring] at h2
      linarith
  · intro h
    rw [hφf x (b - a) (sub_nonneg.2 hab) (by rw [h]; linarith) h.le, h]
    ring

/-- **Ascent from the lower level.** Under the hypotheses of `Flow.apply_eq_iff_of_apply_eq_sub`,
running the flow backwards for a time `t` from a point of the level `f⁻¹(a)` raises `f` at unit
speed through the band: if `f y = a`, `0 ≤ t` and `a + t ≤ b`, then `f (φ (-t) y) = a + t`. -/
theorem apply_neg_eq_add_of_apply_eq_sub (hf : Continuous f)
    (hanti : ∀ x, AntitoneOn (fun t ↦ f (φ t x)) (Ici 0))
    (hφf : ∀ x t, 0 ≤ t → a ≤ f x - t → f x ≤ b → f (φ t x) = f x - t)
    (hφa : ∀ x t, f x = a → 0 < t → f (φ t x) < a) {y : X} (hy : f y = a) {t : ℝ}
    (ht : 0 ≤ t) (htb : a + t ≤ b) : f (φ (-t) y) = a + t := by
  have hxy : φ t (φ (-t) y) = y := by rw [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
  have hxa : a ≤ f (φ (-t) y) := by
    have h := hanti (φ (-t) y) (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    simp only [Flow.map_zero_apply, hxy, hy] at h
    exact h
  rcases lt_trichotomy (f (φ (-t) y)) (a + t) with hlt | heq | hgt
  · -- The flow line of `φ (-t) y` reaches the level `a` before time `t`, and then drops below it.
    exfalso
    set s := f (φ (-t) y) - a
    have h1 := hφf (φ (-t) y) s (by linarith) (by linarith) (by linarith)
    have h2 := hφa (φ s (φ (-t) y)) (t - s) (by rw [h1]; ring) (by linarith)
    rw [← Flow.map_add, sub_add_cancel, hxy, hy] at h2
    exact lt_irrefl a h2
  · exact heq
  · -- Some earlier point `φ (-u) y` of the backward flow line lies on the level `a + t`; flowing
    -- down from it for time `t` overshoots the point `y` of the level `a`.
    exfalso
    obtain ⟨u, ⟨_, hut⟩, hfu⟩ : ∃ u ∈ Icc 0 t, f (φ (-u) y) = a + t :=
      intermediate_value_Icc ht
        (hf.comp (φ.continuous continuous_neg continuous_const)).continuousOn
        ⟨by simp [hy, ht], hgt.le⟩
    have hut' : u < t := hut.lt_of_ne fun h ↦ hgt.ne' (h ▸ hfu)
    have h1 := hφf (φ (-u) y) t ht (by linarith) (by rwa [hfu])
    have h2 := hφa y (t - u) hy (by linarith)
    rw [← Flow.map_add, ← sub_eq_add_neg, hfu, add_sub_cancel_right] at h1
    exact lt_irrefl a (h1 ▸ h2)

/-- **Unit speed through the band in both directions of time.** Under the hypotheses of
`Flow.apply_eq_iff_of_apply_eq_sub`, the flow moves `f` at unit speed between any two values in
`[a, b]`, forwards or backwards in time: if `f y` and `f y - t` lie in `[a, b]`, then
`f (φ t y) = f y - t`. -/
theorem apply_eq_sub_of_mem_Icc (hf : Continuous f)
    (hanti : ∀ x, AntitoneOn (fun t ↦ f (φ t x)) (Ici 0))
    (hφf : ∀ x t, 0 ≤ t → a ≤ f x - t → f x ≤ b → f (φ t x) = f x - t)
    (hφa : ∀ x t, f x = a → 0 < t → f (φ t x) < a) {y : X} {t : ℝ} (hy : f y ∈ Icc a b)
    (ht : f y - t ∈ Icc a b) : f (φ t y) = f y - t := by
  rcases le_or_gt 0 t with ht₀ | ht₀
  · exact hφf y t ht₀ ht.1 hy.2
  -- Flow `y` down to the level `a`, and then back up for a longer time.
  have hy₀ : f (φ (f y - a) y) = a := by
    rw [hφf y _ (sub_nonneg.2 hy.1) (by linarith) hy.2]
    ring
  have h := φ.apply_neg_eq_add_of_apply_eq_sub hf hanti hφf hφa hy₀ (t := f y - a - t)
    (by linarith [hy.1]) (by linarith [ht.2])
  have htime : -(f y - a - t) + (f y - a) = t := by ring
  have hval : a + (f y - a - t) = f y - t := by ring
  rwa [← Flow.map_add, htime, hval] at h

open Topology in
open scoped ContinuousMap in
/-- **A collar of a level as a sublevel of the open superlevel.** Let `φ` be a flow
moving `f` at unit speed through a collar `f⁻¹[a, s]`, `a < s`, and let `V` be the open set
`{a < f}`. Pushing the level `f⁻¹(a)` up to the middle level `(a + s) / 2` of the collar is a
homotopy equivalence to the sublevel `f⁻¹(a, s]` of `V`. -/
theorem exists_homotopyEquiv_level_sublevel (hf : Continuous f) {s : ℝ} (has : a < s)
    (hφ : ∀ y t, f y ∈ Icc a s → f y - t ∈ Icc a s → f (φ t y) = f y - t)
    (V : TopologicalSpace.Opens X) (hV : ∀ x, x ∈ V ↔ a < f x) :
    ∃ h₀ : f ⁻¹' {a} ≃ₕ {y : V | (f ∘ Subtype.val) y ≤ s},
      ∀ x, ((h₀ x : V) : X) = φ (a - (a + s) / 2) x ∧ f ((h₀ x : V) : X) = (a + s) / 2 := by
  set m := (a + s) / 2 with hm
  have hup (x : f ⁻¹' {a}) : f (φ (a - m) x) = m := by
    have hx : f x = a := x.property
    rw [hφ _ _ ⟨hx.ge, by linarith⟩ ⟨by linarith, by linarith⟩, hx]
    ring
  let p₀ : C({y : V | (f ∘ Subtype.val) y ≤ s}, X) := ⟨fun y ↦ ((y : V) : X), by fun_prop⟩
  have hp₀ (y : {y : V | (f ∘ Subtype.val) y ≤ s}) : a < f (p₀ y) ∧ f (p₀ y) ≤ s :=
    ⟨(hV _).1 (y : V).property, y.property⟩
  have hdown (y : {y : V | (f ∘ Subtype.val) y ≤ s}) : f (φ (f (p₀ y) - a) (p₀ y)) = a := by
    rw [hφ _ _ ⟨(hp₀ y).1.le, (hp₀ y).2⟩ ⟨by linarith, by linarith [has, (hp₀ y).2]⟩]
    ring
  let up : C(f ⁻¹' {a}, {y : V | (f ∘ Subtype.val) y ≤ s}) :=
    ⟨fun x ↦ ⟨⟨φ (a - m) x, (hV _).2 (by rw [hup]; linarith)⟩,
      by simp only [mem_ofPred_eq, Function.comp_apply, hup]; linarith⟩, by fun_prop⟩
  let down : C({y : V | (f ∘ Subtype.val) y ≤ s}, f ⁻¹' {a}) :=
    ⟨fun y ↦ ⟨φ (f (p₀ y) - a) (p₀ y), hdown y⟩, by fun_prop⟩
  refine ⟨⟨up, down, ?_, ?_⟩, fun x ↦ ⟨rfl, hup x⟩⟩
  · -- Flowing up and back down is the identity of `f⁻¹(a)`.
    refine φ.homotopic_of_eq_apply IsEmbedding.subtypeVal continuous_subtypeVal continuous_const
      continuous_const (τ₀ := fun _ ↦ 0) (τ₁ := fun _ ↦ 0) (fun x ↦ ?_) (fun x ↦ by simp)
      fun x t _ ↦ ⟨x, by simp⟩
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, up, down, p₀, Flow.map_zero_apply]
    rw [hup, ← Flow.map_add, sub_add_sub_cancel, sub_self, Flow.map_zero_apply]
  · -- Flowing down and back up moves `f⁻¹(a, s]` to the level `m` along its flow lines.
    refine φ.homotopic_of_eq_apply (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
      p₀.continuous (by fun_prop) continuous_const (τ₀ := fun y ↦ f (p₀ y) - m)
      (τ₁ := fun _ ↦ 0) (fun y ↦ ?_) (fun y ↦ by simp [p₀]) fun y t ht ↦ ?_
    · simp only [Function.comp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, up, down]
      rw [← Flow.map_add]
      congr 1
      ring
    obtain ⟨hya, hys⟩ := hp₀ y
    simp only [mul_zero, add_zero]
    have hf' : f (φ ((1 - t) * (f (p₀ y) - m)) (p₀ y)) =
        f (p₀ y) - (1 - t) * (f (p₀ y) - m) :=
      hφ _ _ ⟨hya.le, hys⟩ ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    refine ⟨⟨⟨_, (hV _).2 ?_⟩, ?_⟩, rfl⟩ <;>
      simp only [mem_ofPred_eq, Function.comp_apply, hf'] <;> nlinarith [ht.1, ht.2]

open Topology in
open scoped ContinuousMap in
/-- **Removing the bottom level of a band.** Let `φ` be a flow moving `f` at unit speed through a
collar `f⁻¹[a, s]`, `a < s ≤ b`, and let `V` be the open set `{a < f}`. Then the sublevel
`f⁻¹(a, b]` of `V` is homotopy equivalent to the band `f⁻¹[a, b]` by a map which pushes the bottom
of the collar down along `φ`, carrying the middle level `(a + s) / 2` to `f⁻¹(a)`. -/
theorem exists_homotopyEquiv_sublevel_band (hf : Continuous f) {s : ℝ} (has : a < s)
    (hsb : s ≤ b)
    (hφ : ∀ y t, f y ∈ Icc a s → f y - t ∈ Icc a s → f (φ t y) = f y - t)
    (V : TopologicalSpace.Opens X) (hV : ∀ x, x ∈ V ↔ a < f x) :
    ∃ k : {y : V | (f ∘ Subtype.val) y ≤ b} ≃ₕ f ⁻¹' Icc a b,
      ∀ y : {y : V | (f ∘ Subtype.val) y ≤ b}, f (y : V) = (a + s) / 2 →
        (k y : X) = φ ((a + s) / 2 - a) (y : V) := by
  let p₁ : C({y : V | (f ∘ Subtype.val) y ≤ b}, X) := ⟨fun y ↦ ((y : V) : X), by fun_prop⟩
  have hp₁ (y : {y : V | (f ∘ Subtype.val) y ≤ b}) : a < f (p₁ y) ∧ f (p₁ y) ≤ b :=
    ⟨(hV _).1 (y : V).property, y.property⟩
  -- The point `y` is pushed down for the time `σ y`, which carries the middle level of the collar
  -- to `a`, and back up for the time `θ y`.
  let σ : X → ℝ := fun y ↦ TauCeti.barTent (a, s) (f y)
  have hσc : Continuous σ := by fun_prop
  let θ : X → ℝ := fun y ↦ max 0 (s - f y) / 2
  have hθc : Continuous θ := by fun_prop
  -- Flowing for any time between `0` and `σ y` keeps a point `y` of the band in the band.
  have hσ (y : X) (hya : a ≤ f y) (hyb : f y ≤ b) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      f (φ (t * σ y) y) = f y - t * σ y ∧ a ≤ f y - t * σ y ∧ f y - t * σ y ≤ b := by
    rcases le_or_gt (f y) s with hys | hys
    · have h0 : 0 ≤ min (f y - a) (s - f y) := le_min (by linarith) (by linarith)
      have hσy : σ y = min (f y - a) (s - f y) :=
        (TauCeti.barTent_def _ _).trans (max_eq_right h0)
      have h1 : σ y ≤ f y - a := hσy ▸ min_le_left _ _
      exact ⟨hφ _ _ ⟨hya, hys⟩ ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩,
        by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    · have hσy : σ y = 0 := TauCeti.barTent_eq_zero_iff.2 (.inr hys.le)
      rw [hσy, mul_zero, Flow.map_zero_apply, sub_zero]
      exact ⟨rfl, hya, hyb⟩
  -- Flowing back for any time between `0` and `θ y` keeps a point `y` of the band in the band,
  -- and for the time `θ y` it lifts `y` strictly above `a`.
  have hθ (y : X) (hya : a ≤ f y) (hyb : f y ≤ b) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      f (φ (-(t * θ y)) y) = f y + t * θ y ∧ f y ≤ f y + t * θ y ∧ f y + t * θ y ≤ b ∧
        a < f y + θ y := by
    rcases le_or_gt (f y) s with hys | hys
    · have hθy : θ y = (s - f y) / 2 := by
        simp only [θ, max_eq_right (by linarith : 0 ≤ s - f y)]
      have h := hφ y (-(t * θ y)) ⟨hya, hys⟩
        ⟨by rw [hθy]; nlinarith [ht.1, ht.2], by rw [hθy]; nlinarith [ht.1, ht.2]⟩
      refine ⟨by rw [h]; ring, ?_, ?_, ?_⟩ <;> rw [hθy] <;> nlinarith [ht.1, ht.2]
    · have hθy : θ y = 0 := by simp only [θ, max_eq_left (by linarith : s - f y ≤ 0), zero_div]
      rw [hθy, mul_zero, neg_zero, Flow.map_zero_apply, add_zero]
      exact ⟨rfl, le_rfl, hyb, has.trans hys⟩
  let k : C({y : V | (f ∘ Subtype.val) y ≤ b}, f ⁻¹' Icc a b) :=
    ⟨fun y ↦ ⟨φ (σ (p₁ y)) (p₁ y), by
      obtain ⟨h₁, h₂, h₃⟩ := hσ _ (hp₁ y).1.le (hp₁ y).2 1 ⟨zero_le_one, le_rfl⟩
      rw [one_mul] at h₁ h₂ h₃
      exact ⟨h₁ ▸ h₂, h₁ ▸ h₃⟩⟩, by fun_prop⟩
  let incl : C({y : V | (f ∘ Subtype.val) y ≤ b}, f ⁻¹' Icc a b) :=
    ⟨fun y ↦ ⟨p₁ y, (hp₁ y).1.le, (hp₁ y).2⟩, by fun_prop⟩
  let ρ : C(f ⁻¹' Icc a b, {y : V | (f ∘ Subtype.val) y ≤ b}) :=
    ⟨fun y ↦ ⟨⟨φ (-(1 * θ y)) y, (hV _).2 <| by
        obtain ⟨h₁, -, -, h₄⟩ := hθ _ y.property.1 y.property.2 1 ⟨zero_le_one, le_rfl⟩
        rw [h₁, one_mul]
        exact h₄⟩, by
        obtain ⟨h₁, -, h₃, -⟩ := hθ _ y.property.1 y.property.2 1 ⟨zero_le_one, le_rfl⟩
        simp only [mem_ofPred_eq, Function.comp_apply, h₁]
        exact h₃⟩, by fun_prop⟩
  -- `k` is homotopic to the inclusion, which has the homotopy inverse `ρ`.
  have hk : k.Homotopic incl := φ.homotopic_of_eq_apply IsEmbedding.subtypeVal p₁.continuous
    (hσc.comp p₁.continuous) continuous_const (τ₀ := fun y ↦ σ (p₁ y)) (τ₁ := fun _ ↦ 0)
    (fun y ↦ rfl) (fun y ↦ by simp [incl])
    fun y t ht ↦ by
      obtain ⟨h₁, h₂, h₃⟩ := hσ _ (hp₁ y).1.le (hp₁ y).2 (1 - t)
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simp only [mul_zero, add_zero]
      exact ⟨⟨_, h₁ ▸ h₂, h₁ ▸ h₃⟩, rfl⟩
  have hρ₁ : (incl.comp ρ).Homotopic (ContinuousMap.id _) := φ.homotopic_of_eq_apply
    IsEmbedding.subtypeVal continuous_subtypeVal (by fun_prop) continuous_const
    (τ₀ := fun y ↦ -(1 * θ y)) (τ₁ := fun _ ↦ 0) (fun y ↦ rfl) (fun y ↦ by simp)
    fun y t ht ↦ by
      obtain ⟨h₁, h₂, h₃, -⟩ := hθ _ y.property.1 y.property.2 (1 - t)
          ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [mul_zero, add_zero, one_mul, mul_neg]
      exact ⟨⟨_, by rw [h₁]; linarith [y.property.1], by rw [h₁]; exact h₃⟩, rfl⟩
  have hρ₂ : (ρ.comp incl).Homotopic (ContinuousMap.id _) := φ.homotopic_of_eq_apply
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal) p₁.continuous
    (by fun_prop) continuous_const (τ₀ := fun y ↦ -(1 * θ (p₁ y))) (τ₁ := fun _ ↦ 0)
    (fun y ↦ rfl) (fun y ↦ by simp [p₁])
    fun y t ht ↦ by
      obtain ⟨h₁, h₂, h₃, -⟩ := hθ _ (hp₁ y).1.le (hp₁ y).2 (1 - t)
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [mul_zero, add_zero, one_mul, mul_neg]
      exact ⟨⟨⟨_, (hV _).2 (by rw [h₁]; linarith [(hp₁ y).1])⟩,
        by simp only [mem_ofPred_eq, Function.comp_apply, h₁]; exact h₃⟩, rfl⟩
  refine ⟨⟨k, ρ, ((ContinuousMap.Homotopic.refl ρ).comp hk).trans hρ₂,
    (hk.comp (ContinuousMap.Homotopic.refl ρ)).trans hρ₁⟩, fun y hy ↦ ?_⟩
  -- At the middle level of the collar `σ` is the distance to `a`.
  have hσy : σ (y : V) = (a + s) / 2 - a := by
    have hmid : s - (a + s) / 2 = (a + s) / 2 - a := by ring
    simp only [σ, TauCeti.barTent_def, hy]
    rw [hmid, min_self, max_eq_right (by linarith)]
  simp only [k, p₁, ContinuousMap.coe_mk, hσy]

/-- **A band traversed at unit speed is a product.** Under the hypotheses of
`Flow.apply_eq_iff_of_apply_eq_sub`, following the flow line of a point `x` of the band
`f⁻¹[a, b]` down to the level `a` is a homeomorphism `x ↦ (φ (f x - a) x, f x)` from the band onto
`f⁻¹(a) × [a, b]`, with inverse `(y, s) ↦ φ (a - s) y`. It preserves the value of `f`, and it is
the identity on the level `f⁻¹(a)`. -/
def bandHomeomorph (hf : Continuous f) (hanti : ∀ x, AntitoneOn (fun t ↦ f (φ t x)) (Ici 0))
    (hφf : ∀ x t, 0 ≤ t → a ≤ f x - t → f x ≤ b → f (φ t x) = f x - t)
    (hφa : ∀ x t, f x = a → 0 < t → f (φ t x) < a) :
    f ⁻¹' Icc a b ≃ₜ (f ⁻¹' {a}) × Icc a b :=
  have hdown (x : f ⁻¹' Icc a b) : φ (f x - a) x ∈ f ⁻¹' {a} := by
    rw [mem_preimage, mem_singleton_iff, hφf x _
        (by linarith [x.property.1]) (by linarith) x.property.2]
    ring
  have hup (p : (f ⁻¹' {a}) × Icc a b) : f (φ (a - p.2) p.1) = p.2 := by
    rw [← neg_sub, φ.apply_neg_eq_add_of_apply_eq_sub hf hanti hφf hφa p.1.property
      (sub_nonneg.2 p.2.property.1) (by linarith [p.2.property.2]), add_sub_cancel]
  have hband (p : (f ⁻¹' {a}) × Icc a b) : φ (a - p.2) p.1 ∈ f ⁻¹' Icc a b := by
    rw [mem_preimage, hup p]
    exact p.2.property
  { toFun x := (⟨φ (f x - a) x, hdown x⟩, ⟨f x, x.property⟩)
    invFun p := ⟨φ (a - p.2) p.1, hband p⟩
    left_inv x := Subtype.ext <| by
      dsimp only
      rw [← Flow.map_add, sub_add_sub_cancel, sub_self, Flow.map_zero_apply]
    right_inv p := Prod.ext (Subtype.ext <| by
        dsimp only
        rw [hup p, ← Flow.map_add, sub_add_sub_cancel, sub_self, Flow.map_zero_apply])
      (Subtype.ext (hup p))
    continuous_toFun := by
      have hx : Continuous fun x : f ⁻¹' Icc a b ↦ (x : X) := continuous_subtypeVal
      exact ((φ.continuous ((hf.comp hx).sub continuous_const) hx).subtype_mk _).prodMk
        ((hf.comp hx).subtype_mk _)
    continuous_invFun :=
      (φ.continuous (continuous_const.sub (continuous_subtypeVal.comp continuous_snd))
        (continuous_subtypeVal.comp continuous_fst)).subtype_mk hband }

variable (hf : Continuous f) (hanti : ∀ x, AntitoneOn (fun t ↦ f (φ t x)) (Ici 0))
  (hφf : ∀ x t, 0 ≤ t → a ≤ f x - t → f x ≤ b → f (φ t x) = f x - t)
  (hφa : ∀ x t, f x = a → 0 < t → f (φ t x) < a)

@[simp]
theorem coe_bandHomeomorph_apply_fst (x : f ⁻¹' Icc a b) :
    ((φ.bandHomeomorph hf hanti hφf hφa x).1 : X) = φ (f x - a) x :=
  (rfl)

@[simp]
theorem coe_bandHomeomorph_apply_snd (x : f ⁻¹' Icc a b) :
    ((φ.bandHomeomorph hf hanti hφf hφa x).2 : ℝ) = f x :=
  (rfl)

@[simp]
theorem coe_bandHomeomorph_symm_apply (p : (f ⁻¹' {a}) × Icc a b) :
    ((φ.bandHomeomorph hf hanti hφf hφa).symm p : X) = φ (a - p.2) p.1 :=
  (rfl)

/-- `Flow.bandHomeomorph` is the identity on the level `f⁻¹(a)`. -/
theorem coe_bandHomeomorph_apply_fst_of_apply_eq {x : f ⁻¹' Icc a b} (hx : f x = a) :
    ((φ.bandHomeomorph hf hanti hφf hφa x).1 : X) = x := by
  simp [hx]

end Flow
