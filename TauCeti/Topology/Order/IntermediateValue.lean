/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Lattice
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Order.Interval.Set.Subdivision
import TauCeti.Topology.Order.ProjIcc
import TauCeti.Topology.Separation.InvFunOn

/-!
# Order consequences of the intermediate value theorem

Consequences of the intermediate value theorem on a preconnected set `s`, phrased as
uniform order statements:

* `Continuous.frequently_atTop_eq`: a level crossed arbitrarily far out is attained arbitrarily
  far out.
* `IsPreconnected.forall_lt_or_forall_lt`: two continuous functions which never agree on `s` are
  strictly ordered on all of `s`, one way or the other.
* `IsPreconnected.forall_le_or_forall_lt`, `IsPreconnected.forall_lt_of_lt`: the same for two
  continuous functions which either agree on all of `s` or never agree there.
* `IsPreconnected.forall_mem_Ioo_of_mem_Icc`: a continuous function on `s` which takes neither
  the value `a` nor the value `b`, and lies in `Icc a b` at one point, lies in `Ioo a b` on all
  of `s`.
* `IsPreconnected.exists_mem_zmultiples_subset_Ioo`: a preconnected set in an Archimedean
  linearly ordered additive group which avoids the integer multiples of `a > 0` lies strictly
  between two consecutive multiples.
* `IsPreconnected.forall_le_or_forall_ge`: a continuous function on `s` which never takes a value
  in the open interval `Ioo a b`, with `a < b`, lies below `a` on all of `s` or above `b` on all
  of `s`.
* `IsPreconnected.forall_le_neg_or_forall_le_of_le_abs`: a continuous function on `s` whose
  absolute value is at least `μ > 0` lies below `-μ` on all of `s` or above `μ` on all of `s`.
* `ContinuousOn.nonneg_or_nonpos_of_monotoneOn_abs` and its antitone counterpart: a continuous
  function whose absolute value is monotone on a preconnected subset of a linearly ordered space
  has constant weak sign.
* `ContinuousOn.forall_eq_mul_or_forall_eq_neg_mul_of_abs_eq_mul`: a continuous function with
  `|g x| = k * x` on a preconnected set is `x ↦ k * x` on the whole set or `x ↦ -k * x` on the
  whole set.
* `IsPreconnected.subsingleton_of_interior_eq_empty`: a preconnected subset of a linearly ordered
  space with empty interior has at most one point.
* `IsPreconnected.subsingleton_image_of_interior_eq_empty`: a continuous function on `s` with values
  in a set with empty interior, for instance a null set of `ℝ`, is constant on `s`.
* `TauCeti.isPreconnected_Ici_of_preconnectedSpace` and
  `TauCeti.isPreconnected_Iic_of_preconnectedSpace`: the closed rays `[a, ∞)` and `(-∞, a]` of a
  preconnected space are preconnected if the supremum, respectively the infimum, is continuous.
* `IsUpperSet.isPreconnected` and `IsLowerSet.isPreconnected`: the same for every upper,
  respectively lower, set. In particular the complement of a minimal, respectively maximal, element
  is preconnected (`IsMin.isPreconnected_compl_singleton`, `IsMax.isPreconnected_compl_singleton`).
* `IsPreconnected.isMin_or_isMax`: if the complement of a point of a linearly ordered space is
  preconnected, then the point is the least or the greatest element. In a preconnected space the
  converse holds as well (`TauCeti.isPreconnected_compl_singleton_iff_isMin_or_isMax`).
* `TauCeti.isTotallyDisconnected_of_interior_eq_empty`: a subset of a linearly ordered space with
  empty interior is totally disconnected; `TauCeti.isTotallyDisconnected_iff_interior_eq_empty`:
  in a nontrivial densely ordered conditionally complete linear order, such as `ℝ`, the converse
  holds as well.

A continuous function on `Ioo a b` which lies above `c` just to the right of `a` and is at most
`c` somewhere in `Ioo a b` has a least such point, `ContinuousOn.exists_mem_Ioo_le_and_forall_gt`;
over a densely ordered domain it takes the value `c` there,
`ContinuousOn.exists_mem_Ioo_eq_and_forall_gt`. In the mirror image on the order dual, a
continuous function on `[a, b]` which starts strictly above a level and finishes strictly below it
has a last point at that level, after which it stays strictly below the level,
`ContinuousOn.exists_mem_Ioo_eq_and_forall_mem_Ioc_lt`.

A continuous function on `[a, b]` which starts at or below a level and finishes at or above it
has a last crossing, `ContinuousOn.exists_last_eq_of_le_of_le`. One which starts at or above a
level and finishes at or below it has a first crossing, `ContinuousOn.exists_first_eq_of_le_of_le`,
the mirror image on the order dual.
An ascending crossing with a minimality guarantee is given by
`ContinuousOn.exists_first_eq_and_forall_le_of_le_of_le`.
A continuous function, antitone on `(a, ∞)`, tending to `∞` at `a⁺` and to `b` at `∞`, attains
an antitone family of values above `b` along a monotone family of points of `(a, ∞)`,
`ContinuousOn.exists_monotone_eq_of_antitoneOn`.

If `[a, b]` is covered by `P ∪ N`, `a` is adherent to `P` and `b` is not, then some point of
`[a, b)` adherent to both `P` and `N` is followed by a segment contained in `N`,
`TauCeti.exists_mem_closure_inter_closure_Ioc_subset`; the mirror image is
`TauCeti.exists_mem_closure_inter_closure_Ico_subset`.

A continuous function with values in `Icc l u` near `a⁺` that tends neither to `l` nor to `u` at
`a⁺` takes values in a fixed subinterval `Icc c d`, with `l < c` and `d < u`, arbitrarily close to
`a`, `ContinuousOn.exists_frequently_mem_Icc_of_not_tendsto`. For instance, the proportion of a set
in small balls takes intermediate values at arbitrarily small radii unless it tends to `0` or `1`.

A continuous strictly monotone function on a preconnected linearly ordered space without end
points, with limits `a` and `b` at its two ends, has range the open interval between them,
`StrictMono.range_eq_Ioo_of_tendsto` and `StrictAnti.range_eq_Ioo_of_tendsto`.

Let the domain be a densely ordered, conditionally complete linear order with its order
topology, and the target a linearly ordered space with closed order relation. A continuous
bijection has continuous inverse (`Continuous.continuous_symm_of_orderTopology`). A continuous
injection on any interval is a topological embedding of that interval
(`Set.InjOn.isEmbedding_domRestrict`). If the domain has no endpoints, a function continuous
and strictly monotone on a neighbourhood of `x` maps it onto a neighbourhood of `f x`
(`StrictMonoOn.image_mem_nhds`). Injectivity suffices (`Set.InjOn.image_mem_nhds`), so a
continuous injection on an open set has open image (`Set.InjOn.isOpen_image`).

For a family of strictly increasing surjections, continuity in the parameter at each fixed
input gives joint continuity of the inverses,
`TauCeti.continuous_parametric_invFun_of_strictMono`.

On `[a, b]`, the inverse
`invFunOn f (Icc a b)` of a continuous, strictly increasing `f` is continuous on `[f a, f b]`,
`StrictMonoOn.continuousOn_invFunOn_Icc`. A left inverse `g` of such an `f` on `[a, b]` is also a
right inverse just to the right of `f a`, and tends to `a` there,
`StrictMonoOn.eventually_apply_and_tendsto_of_leftInvOn`. At an endpoint where a continuous
function diverges, its left inverse approaches the endpoint from below,
`ContinuousOn.tendsto_nhdsLT_of_leftInvOn`. If `γ = Γ ∘ θ` on `[[a, b]]` with `θ`
continuous there, then `Γ` maps `[[θ a, θ b]]` into `γ '' [[a, b]]`,
`Set.EqOn.image_uIcc_subset_image`.

A continuous antiperiodic function, `f (x + c) = -f x`, vanishes somewhere on `[[a, a + c]]` for
every `a`, `Function.Antiperiodic.exists_mem_uIcc_eq_zero`. A continuous function on the subtype
`[a, b]` whose values at `p ≤ q` have a nonpositive product vanishes somewhere in `[p, q]`,
`Continuous.exists_mem_Icc_eq_zero_of_mul_nonpos`. If its values change sign strictly between
consecutive points of a monotone family `x₀ ≤ ⋯ ≤ x_k`, it has `k` zeros `z₀ < ⋯ < z_{k-1}` with
`xᵢ < zᵢ < xᵢ₊₁`, `Continuous.exists_strictMono_eq_zero_of_mul_neg`.

A continuous map from a preconnected additive group to an Archimedean linearly ordered additive
group that shifts by a nonzero constant over a fixed step is surjective,
`Continuous.surjective_of_forall_add_eq_add`.

A function `G : ℝ → ℝ` whose difference quotients lie between two positive constants `μ ≤ P`
takes every integer value `n` at a point `s n`, and consecutive points are at least `1 / P` apart,
`TauCeti.exists_eq_intCast_of_slope_mem_Icc`.
-/

public section

open Filter Set
open scoped Topology

/-- A continuous injective map with one increasing pair is strictly increasing. -/
theorem Continuous.strictMono_of_inj_of_lt {α δ : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]
    [LinearOrder δ] [TopologicalSpace δ] [OrderClosedTopology δ] {f : α → δ} (hf : Continuous f)
    (hinj : Function.Injective f) {a b : α} (hab : a < b) (hfab : f a < f b) :
    StrictMono f :=
  (hf.strictMono_of_inj hinj).resolve_right fun h ↦ (not_lt_of_ge (h hab).le) hfab

/-- If a continuous function starts at or below `c` and ends at or above it, there is a first
point where it reaches `c`. It equals `c` there and is at most `c` up to that point. -/
theorem ContinuousOn.exists_first_eq_and_forall_le_of_le_of_le {α β : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]
    [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β] {f : α → β} {a b : α} {c : β}
    (hf : ContinuousOn f (Icc a b)) (hab : a ≤ b) (ha : f a ≤ c) (hb : c ≤ f b) :
    ∃ t ∈ Icc a b, f t = c ∧ (∀ u ∈ Icc a b, c ≤ f u → t ≤ u) ∧ ∀ u ∈ Icc a t, f u ≤ c := by
  have hS : IsCompact (Icc a b ∩ f ⁻¹' Ici c) := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨t, ht, htmin⟩ := hS.exists_isLeast ⟨b, right_mem_Icc.2 hab, hb⟩
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.1.2
  obtain ⟨u, hu, huc⟩ := intermediate_value_Icc ht.1.1 (hf.mono hsub) ⟨ha, ht.2⟩
  have htu : t ≤ u := htmin ⟨hsub hu, huc.ge⟩
  have htc : f t = c := le_antisymm hu.2 htu ▸ huc
  refine ⟨t, ht.1, htc, fun u hu hcu ↦ htmin ⟨hu, hcu⟩, fun u hu ↦ ?_⟩
  by_contra! hcu
  have hut : u = t := le_antisymm hu.2 (htmin ⟨hsub hu, hcu.le⟩)
  rw [hut, htc] at hcu
  exact lt_irrefl _ hcu

/-- If a continuous function starts at or above `c` and ends at or below it, there is a point
where it equals `c` and stays at or above `c` before it on the interval. -/
theorem ContinuousOn.exists_first_eq_of_le_of_le {α β : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]
    [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β] {f : α → β} {a b : α} {c : β}
    (hf : ContinuousOn f (Icc a b)) (hab : a ≤ b) (ha : c ≤ f a) (hb : f b ≤ c) :
    ∃ t ∈ Icc a b, f t = c ∧ ∀ s ∈ Icc a t, c ≤ f s := by
  obtain ⟨t, ht, htc, _, hle⟩ := ContinuousOn.exists_first_eq_and_forall_le_of_le_of_le
    (β := βᵒᵈ) (f := OrderDual.toDual ∘ f) (continuous_toDual.comp_continuousOn hf) hab ha hb
  exact ⟨t, ht, htc, hle⟩

/-- If a continuous function starts at or below `c` and ends at or above it, there is a point
where it equals `c` and stays at or above `c` for the rest of the interval. -/
theorem ContinuousOn.exists_last_eq_of_le_of_le {α β : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]
    [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β] {f : α → β} {a b : α} {c : β}
    (hf : ContinuousOn f (Icc a b)) (hab : a ≤ b) (ha : f a ≤ c) (hb : c ≤ f b) :
    ∃ t ∈ Icc a b, f t = c ∧ ∀ s ∈ Icc t b, c ≤ f s := by
  obtain ⟨t, ht, htc, hle⟩ := ContinuousOn.exists_first_eq_of_le_of_le (α := αᵒᵈ)
    (f := f ∘ OrderDual.ofDual) (a := OrderDual.toDual b) (b := OrderDual.toDual a)
    (hf.comp continuous_ofDual.continuousOn fun _ hx ↦ ⟨hx.2, hx.1⟩) hab hb ha
  exact ⟨OrderDual.ofDual t, ⟨ht.2, ht.1⟩, htc,
    fun s hs ↦ hle (OrderDual.toDual s) ⟨hs.2, hs.1⟩⟩

/-- **Level points.** Let `F` be continuous and antitone on `(a, ∞)`, tending to `∞` at `a⁺`
and to `b` at `∞`. Then every antitone family `y` of values above `b` is attained along a monotone
family of points of `(a, ∞)`: `F (t i) = y i` with `a < t i` and `t` monotone. -/
theorem ContinuousOn.exists_monotone_eq_of_antitoneOn {α β ι : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]
    [NoMaxOrder α] [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β] [Preorder ι]
    {F : α → β} {a : α} {b : β} (hcont : ContinuousOn F (Ioi a)) (hanti : AntitoneOn F (Ioi a))
    (h0 : Tendsto F (𝓝[>] a) atTop) (hinf : Tendsto F atTop (𝓝 b)) {y : ι → β}
    (hy : ∀ i, b < y i) (hyanti : Antitone y) :
    ∃ t : ι → α, (∀ i, a < t i) ∧ (∀ i, F (t i) = y i) ∧ Monotone t := by
  have : Nonempty α := ⟨a⟩
  -- by the intermediate value theorem every value above `b` is attained on `(a, ∞)`; take one
  -- preimage per value
  have himg : Ioi b ⊆ F '' Ioi a := isPreconnected_Ioi.intermediate_value_Ioi (l₂ := 𝓝[>] a)
    (le_principal_iff.2 (Ioi_mem_atTop a)) inf_le_right hcont hinf h0
  have ht (i : ι) := Function.invFunOn_pos (himg (hy i))
  refine ⟨fun i ↦ Function.invFunOn F (Ioi a) (y i), fun i ↦ (ht i).1, fun i ↦ (ht i).2,
    fun i j hij ↦ le_of_not_gt fun h ↦ h.ne ?_⟩
  -- `F` is antitone, so the values at the two points agree, and so do the chosen preimages
  have hle := hanti (ht j).1 (ht i).1 h.le
  rw [(ht i).2, (ht j).2] at hle
  exact congrArg (Function.invFunOn F (Ioi a)) (le_antisymm (hyanti hij) hle)

variable {X α : Type*} [TopologicalSpace X] [LinearOrder α] [TopologicalSpace α]
  [OrderClosedTopology α] {s : Set X}

/-- Two continuous functions on a preconnected set which never agree there are strictly ordered on
the whole set. -/
theorem IsPreconnected.forall_lt_or_forall_lt (hs : IsPreconnected s) {f g : X → α}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hfg : ∀ x ∈ s, f x ≠ g x) :
    (∀ x ∈ s, f x < g x) ∨ ∀ x ∈ s, g x < f x := by
  by_contra! h
  obtain ⟨⟨a, ha, hga⟩, ⟨b, hb, hfb⟩⟩ := h
  obtain ⟨x, hx, hfgx⟩ := hs.intermediate_value₂ hb ha hf hg hfb hga
  exact hfg x hx hfgx

/-- Two continuous functions on a preconnected set which either agree on the whole set or never
agree there satisfy `f ≤ g` on the whole set or `g < f` on the whole set. -/
theorem IsPreconnected.forall_le_or_forall_lt (hs : IsPreconnected s) {f g : X → α}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hfg : EqOn f g s ∨ ∀ x ∈ s, f x ≠ g x) :
    (∀ x ∈ s, f x ≤ g x) ∨ ∀ x ∈ s, g x < f x := by
  rcases hfg with he | hne
  · exact .inl fun x hx ↦ (he hx).le
  · exact (hs.forall_lt_or_forall_lt hf hg hne).imp (fun h x hx ↦ (h x hx).le) id

/-- Two continuous functions on a preconnected set which either agree on the whole set or never
agree there, and satisfy `f < g` at one point of the set, satisfy `f < g` on the whole set. -/
theorem IsPreconnected.forall_lt_of_lt (hs : IsPreconnected s) {f g : X → α}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hfg : EqOn f g s ∨ ∀ x ∈ s, f x ≠ g x)
    {x : X} (hx : x ∈ s) (hlt : f x < g x) : ∀ y ∈ s, f y < g y :=
  (hs.forall_le_or_forall_lt hg hf (hfg.imp EqOn.symm fun h y hy ↦ (h y hy).symm)).resolve_left
    fun h ↦ (h x hx).not_gt hlt

/-- A continuous function on a preconnected set which takes neither the value `a` nor the value
`b` there, and lies in `Icc a b` at one point of the set, lies in `Ioo a b` on the whole set. -/
theorem IsPreconnected.forall_mem_Ioo_of_mem_Icc (hs : IsPreconnected s) {f : X → α}
    (hf : ContinuousOn f s) {a b : α} (hne : ∀ x ∈ s, f x ≠ a ∧ f x ≠ b) {x : X} (hx : x ∈ s)
    (hfx : f x ∈ Icc a b) : ∀ y ∈ s, f y ∈ Ioo a b := by
  have ha := hs.forall_lt_of_lt continuousOn_const hf (.inr fun y hy ↦ (hne y hy).1.symm) hx
    (hfx.1.lt_of_ne (hne x hx).1.symm)
  have hb := hs.forall_lt_of_lt hf continuousOn_const (.inr fun y hy ↦ (hne y hy).2) hx
    (hfx.2.lt_of_ne (hne x hx).2)
  exact fun y hy ↦ ⟨ha y hy, hb y hy⟩

/-- A preconnected set in an Archimedean linearly ordered additive group which avoids the integer
multiples of `a > 0` lies strictly between two consecutive multiples `L` and `L + a`. -/
theorem IsPreconnected.exists_mem_zmultiples_subset_Ioo [AddCommGroup α] [IsOrderedAddMonoid α]
    [Archimedean α] {t : Set α} (ht : IsPreconnected t) {a : α} (ha : 0 < a)
    (hdisj : ∀ x ∈ t, x ∉ AddSubgroup.zmultiples a) :
    ∃ L ∈ AddSubgroup.zmultiples a, t ⊆ Ioo L (L + a) := by
  rcases t.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, zero_mem _, empty_subset _⟩
  -- The multiple `k • a` of `a` just below `x` and the next one `(k + 1) • a` are not in `t`.
  obtain ⟨k, hk, -⟩ := existsUnique_zsmul_near_of_pos ha x
  have hL : k • a ∈ AddSubgroup.zmultiples a := ⟨k, rfl⟩
  have hU : k • a + a ∈ AddSubgroup.zmultiples a := add_mem hL (AddSubgroup.mem_zmultiples a)
  rw [add_one_zsmul] at hk
  exact ⟨k • a, hL, fun y hy ↦ ht.forall_mem_Ioo_of_mem_Icc continuousOn_id
    (fun z hz ↦ ⟨fun h ↦ hdisj z hz ((show z = _ from h) ▸ hL),
      fun h ↦ hdisj z hz ((show z = _ from h) ▸ hU)⟩) hx
    ⟨hk.1, hk.2.le⟩ y hy⟩

/-- A continuous function on a preconnected set which never takes a value in `Ioo a b`, where
`a < b`, lies below `a` on the whole set or above `b` on the whole set. -/
theorem IsPreconnected.forall_le_or_forall_ge (hs : IsPreconnected s)
    {f : X → α} (hf : ContinuousOn f s) {a b : α} (hab : a < b) (h : ∀ x ∈ s, f x ∉ Ioo a b) :
    (∀ x ∈ s, f x ≤ a) ∨ ∀ x ∈ s, b ≤ f x := by
  have hcover : f '' s ⊆ Iic a ∪ Ici b := by
    rintro _ ⟨x, hx, rfl⟩
    rcases le_or_gt (f x) a with hxa | hax
    · exact .inl hxa
    · exact .inr (not_lt.1 fun hxb ↦ h x hx ⟨hax, hxb⟩)
  have hdisj : f '' s ∩ (Iic a ∩ Ici b) = ∅ :=
    eq_empty_of_forall_notMem fun y ⟨_, hya, hby⟩ ↦ (hab.trans_le hby).not_ge hya
  exact (isPreconnected_iff_subset_of_disjoint_closed.1 (hs.image f hf) _ _ isClosed_Iic
    isClosed_Ici hcover hdisj).imp (fun h x hx ↦ h (mem_image_of_mem f hx))
    fun h x hx ↦ h (mem_image_of_mem f hx)

/-- A continuous function on a preconnected set whose absolute value is at least `μ > 0` there lies
below `-μ` on the whole set or above `μ` on the whole set. -/
theorem IsPreconnected.forall_le_neg_or_forall_le_of_le_abs [AddCommGroup α]
    [IsOrderedAddMonoid α] (hs : IsPreconnected s) {f : X → α} (hf : ContinuousOn f s) {μ : α}
    (hμ : 0 < μ) (h : ∀ x ∈ s, μ ≤ |f x|) : (∀ x ∈ s, f x ≤ -μ) ∨ ∀ x ∈ s, μ ≤ f x :=
  hs.forall_le_or_forall_ge hf (neg_lt_self hμ) fun x hx hx' ↦ (h x hx).not_gt (abs_lt.2 hx')

/-- A continuous function whose absolute value is monotone on a preconnected subset of a
linearly ordered space has constant weak sign. -/
theorem ContinuousOn.nonneg_or_nonpos_of_monotoneOn_abs
    {X β : Type*} [TopologicalSpace X] [LinearOrder X] [OrderClosedTopology X]
    [AddGroup β] [LinearOrder β] [AddLeftMono β] [TopologicalSpace β]
    [OrderClosedTopology β] {s : Set X} {g : X → β}
    (hg : ContinuousOn g s) (hs : IsPreconnected s)
    (hm : MonotoneOn (fun x ↦ |g x|) s) :
    (∀ x ∈ s, 0 ≤ g x) ∨ (∀ x ∈ s, g x ≤ 0) := by
  by_cases hn : ∃ x ∈ s, g x < 0
  · right
    obtain ⟨x, hx, hnx⟩ := hn
    intro y hy
    by_contra! hpy
    obtain ⟨p, hpc, hp, hfix⟩ := TauCeti.exists_continuous_retraction_uIcc x y
    have hsub : uIcc x y ⊆ s := hs.ordConnected.uIcc_subset hx hy
    have himage : p '' s = uIcc x y := by
      apply Subset.antisymm
      · rintro _ ⟨z, _, rfl⟩
        exact hp z
      · intro z hz
        exact ⟨z, hsub hz, hfix hz⟩
    -- Clamping retracts the preconnected set onto the interval between the two points.
    have hconn : IsPreconnected (uIcc x y) := himage ▸
      hs.image p hpc.continuousOn
    have hzero : 0 ∈ Icc (g x) (g y) := ⟨hnx.le, hpy.le⟩
    obtain ⟨z, hz, hgz⟩ := hconn.intermediate_value left_mem_uIcc right_mem_uIcc
      (hg.mono hsub) hzero
    have ha : |g z| ∈ uIcc |g x| |g y| := (hm.mono hsub).mapsTo_uIcc hz
    have hp' : 0 < min |g x| |g y| :=
      lt_min (abs_pos.mpr hnx.ne) (abs_pos.mpr hpy.ne')
    have hal : min |g x| |g y| ≤ |g z| := ha.1
    rw [hgz, abs_zero] at hal
    exact (not_lt_of_ge hal) hp'
  · left
    push Not at hn
    exact hn

/-- A continuous function whose absolute value is antitone on a preconnected subset of a
linearly ordered space has constant weak sign. -/
theorem ContinuousOn.nonneg_or_nonpos_of_antitoneOn_abs
    {X β : Type*} [TopologicalSpace X] [LinearOrder X] [OrderClosedTopology X]
    [AddGroup β] [LinearOrder β] [AddLeftMono β] [TopologicalSpace β]
    [OrderClosedTopology β] {s : Set X} {g : X → β}
    (hg : ContinuousOn g s) (hs : IsPreconnected s)
    (hm : AntitoneOn (fun x ↦ |g x|) s) :
    (∀ x ∈ s, 0 ≤ g x) ∨ (∀ x ∈ s, g x ≤ 0) :=
  ContinuousOn.nonneg_or_nonpos_of_monotoneOn_abs (X := Xᵒᵈ) hg hs hm.dual_left

/-- A continuous function `g` on a preconnected set `s` with `|g x| = k * x` for `x ∈ s` is the
linear function `x ↦ k * x` on all of `s` or `x ↦ -k * x` on all of `s`. -/
theorem ContinuousOn.forall_eq_mul_or_forall_eq_neg_mul_of_abs_eq_mul
    {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R] [TopologicalSpace R]
    [OrderClosedTopology R] {s : Set R} {g : R → R} {k : R} (hg : ContinuousOn g s)
    (hs : IsPreconnected s) (h : ∀ x ∈ s, |g x| = k * x) :
    (∀ x ∈ s, g x = k * x) ∨ ∀ x ∈ s, g x = -k * x := by
  have hsign : (∀ x ∈ s, 0 ≤ g x) ∨ ∀ x ∈ s, g x ≤ 0 := by
    rcases le_total 0 k with hk | hk
    · refine hg.nonneg_or_nonpos_of_monotoneOn_abs hs fun x hx y hy hxy ↦ ?_
      simpa only [h x hx, h y hy] using mul_le_mul_of_nonneg_left hxy hk
    · refine hg.nonneg_or_nonpos_of_antitoneOn_abs hs fun x hx y hy hxy ↦ ?_
      simpa only [h x hx, h y hy] using mul_le_mul_of_nonpos_left hxy hk
  refine hsign.imp (fun hg0 x hx ↦ ?_) fun hg0 x hx ↦ ?_
  · rw [← h x hx, abs_of_nonneg (hg0 x hx)]
  · rw [neg_mul, ← h x hx, abs_of_nonpos (hg0 x hx), neg_neg]

/-- A preconnected subset with empty interior of a linearly ordered space has at most one
point. -/
theorem IsPreconnected.subsingleton_of_interior_eq_empty {t : Set α} (ht : IsPreconnected t)
    (h : interior t = ∅) : t.Subsingleton := by
  intro a ha b hb
  by_contra hne
  wlog hab : a < b generalizing a b
  · exact this hb ha (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hab) (Ne.symm hne))
  -- The open sets `Iio b` and `Ioi a` cover `t`, so `t` meets `Ioo a b`; then the nonempty open
  -- interval `Ioo a b ⊆ Icc a b ⊆ t` lies in the interior of `t`.
  obtain ⟨c, -, hcb, hac⟩ := ht (Iio b) (Ioi a) isOpen_Iio isOpen_Ioi
    (fun x _ ↦ (lt_or_ge x b).imp id hab.trans_le) ⟨a, ha, hab⟩ ⟨b, hb, hab⟩
  have hsub : Ioo a b ⊆ interior t :=
    interior_maximal (Ioo_subset_Icc_self.trans (ht.Icc_subset ha hb)) isOpen_Ioo
  rw [h] at hsub
  exact hsub ⟨hac, hcb⟩

/-- A continuous function on a preconnected set, with values in a subset `t` of a linearly ordered
space whose interior is empty, is constant on the set. -/
theorem IsPreconnected.subsingleton_image_of_interior_eq_empty (hs : IsPreconnected s) {f : X → α}
    (hf : ContinuousOn f s) {t : Set α} (hft : MapsTo f s t) (ht : interior t = ∅) :
    (f '' s).Subsingleton :=
  (hs.image f hf).subsingleton_of_interior_eq_empty
    (subset_empty_iff.1 (ht ▸ interior_mono (image_subset_iff.2 hft)))

namespace TauCeti

/-- In a preconnected space with a continuous supremum, for instance in a preconnected linearly
ordered space, the closed ray `[a, ∞)` is preconnected. Mathlib's `isPreconnected_Ici` is for a
densely ordered conditionally complete linear order. -/
@[to_dual /-- In a preconnected space with a continuous infimum, for instance in a preconnected
linearly ordered space, the closed ray `(-∞, a]` is preconnected. Mathlib's `isPreconnected_Iic` is
for a densely ordered conditionally complete linear order. -/]
theorem isPreconnected_Ici_of_preconnectedSpace {L : Type*} [TopologicalSpace L]
    [PreconnectedSpace L] [SemilatticeSup L] [ContinuousSup L] {a : L} :
    IsPreconnected (Ici a) := by
  have hr : range (a ⊔ ·) = Ici a :=
    (range_subset_iff.2 fun _ ↦ le_sup_left).antisymm fun x hx ↦ ⟨x, sup_eq_right.2 hx⟩
  exact hr ▸ isPreconnected_range (continuous_const.sup continuous_id)

/-- In a preconnected space with a continuous supremum, for instance in a preconnected linearly
ordered space, every upper set is preconnected. -/
@[to_dual /-- In a preconnected space with a continuous infimum, for instance in a preconnected
linearly ordered space, every lower set is preconnected. -/]
theorem _root_.IsUpperSet.isPreconnected {L : Type*} [TopologicalSpace L] [PreconnectedSpace L]
    [SemilatticeSup L] [ContinuousSup L] {t : Set L} (ht : IsUpperSet t) : IsPreconnected t :=
  isPreconnected_of_forall_pair fun y hy z hz ↦
    ⟨Ici y ∪ Ici z, union_subset (ht.Ici_subset hy) (ht.Ici_subset hz), .inl self_mem_Ici,
      .inr self_mem_Ici, isPreconnected_Ici_of_preconnectedSpace.union (y ⊔ z) le_sup_left
        le_sup_right isPreconnected_Ici_of_preconnectedSpace⟩

/-- In a preconnected space with a continuous supremum, for instance in a preconnected linearly
ordered space, the complement of a minimal element is preconnected. -/
@[to_dual /-- In a preconnected space with a continuous infimum, for instance in a preconnected
linearly ordered space, the complement of a maximal element is preconnected. -/]
theorem _root_.IsMin.isPreconnected_compl_singleton {L : Type*} [TopologicalSpace L]
    [PreconnectedSpace L] [SemilatticeSup L] [ContinuousSup L] {x : L} (hx : IsMin x) :
    IsPreconnected {x}ᶜ :=
  IsUpperSet.isPreconnected fun _ _ hyz hy hzx ↦ hy (hx.eq_of_le (hyz.trans_eq hzx))

/-- If the complement of a point of a linearly ordered space is preconnected, then the point is the
least or the greatest element. -/
theorem _root_.IsPreconnected.isMin_or_isMax {x : α} (h : IsPreconnected {x}ᶜ) :
    IsMin x ∨ IsMax x := by
  by_contra! hx
  obtain ⟨a, ha⟩ := not_isMin_iff.1 hx.1
  obtain ⟨b, hb⟩ := not_isMax_iff.1 hx.2
  exact h.ordConnected.out ha.ne hb.ne' ⟨ha.le, hb.le⟩ rfl

/-- In a preconnected linearly ordered space, the points whose complement is preconnected are the
least and the greatest element, if there are any. -/
@[simp]
theorem isPreconnected_compl_singleton_iff_isMin_or_isMax [PreconnectedSpace α] {x : α} :
    IsPreconnected {x}ᶜ ↔ IsMin x ∨ IsMax x :=
  ⟨IsPreconnected.isMin_or_isMax, fun h ↦ h.elim IsMin.isPreconnected_compl_singleton
    IsMax.isPreconnected_compl_singleton⟩

/-- A subset with empty interior of a linearly ordered space is totally disconnected. -/
theorem isTotallyDisconnected_of_interior_eq_empty {t : Set α} (ht : interior t = ∅) :
    IsTotallyDisconnected t := fun _u hut hu ↦
  hu.subsingleton_of_interior_eq_empty (subset_empty_iff.1 (ht ▸ interior_mono hut))

/-- In a nontrivial densely ordered conditionally complete linear order, such as `ℝ`, a set is
totally disconnected if and only if its interior is empty, that is, if and only if it contains no
nonempty open interval. -/
theorem isTotallyDisconnected_iff_interior_eq_empty {β : Type*}
    [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β] [DenselyOrdered β]
    [Nontrivial β] {t : Set β} : IsTotallyDisconnected t ↔ interior t = ∅ := by
  refine ⟨fun ht ↦ ?_, isTotallyDisconnected_of_interior_eq_empty⟩
  by_contra hne
  -- The interior contains a nonempty open interval, which is preconnected with two points.
  obtain ⟨a, b, hab, hsub⟩ := isOpen_interior.exists_Ioo_subset (ne_empty_iff_nonempty.1 hne)
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨d, hcd, hdb⟩ := exists_between hcb
  exact hcd.ne (ht _ (hsub.trans interior_subset) isPreconnected_Ioo ⟨hac, hcb⟩
    ⟨hac.trans hcd, hdb⟩)

end TauCeti

/-- A function continuous on `Ioo a b`, eventually above `c` to the right of `a` and at most `c`
somewhere in `Ioo a b`, has a least such point `t₁ ∈ Ioo a b`: `f t₁ ≤ c` and `c < f` on
`Ioo a t₁`. -/
theorem ContinuousOn.exists_mem_Ioo_le_and_forall_gt
    [ConditionallyCompleteLinearOrder X] [OrderTopology X] {f : X → α} {a b : X} {c : α}
    (hf : ContinuousOn f (Ioo a b)) (hpos : ∀ᶠ r in 𝓝[>] a, c < f r)
    (hne : ∃ t ∈ Ioo a b, f t ≤ c) : ∃ t₁ ∈ Ioo a b, f t₁ ≤ c ∧ ∀ r ∈ Ioo a t₁, c < f r := by
  obtain ⟨t, ht, hft⟩ := hne
  set Z := Ioo a b ∩ {t | f t ≤ c}
  have hZ : Z.Nonempty := ⟨t, ht, hft⟩
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (ht.1.trans ht.2)).1 hpos
  have hbdd : BddBelow Z := ⟨a, fun z hz ↦ hz.1.1.le⟩
  have hut₁ : u ≤ sInf Z := le_csInf hZ fun z hz ↦ le_of_not_gt fun h ↦
    hz.2.not_gt (hsub ⟨hz.1.1, h⟩)
  have ht₁ : sInf Z ∈ Ioo a b :=
    ⟨lt_of_lt_of_le hu hut₁, (csInf_le hbdd ⟨ht, hft⟩).trans_lt ht.2⟩
  refine ⟨sInf Z, ht₁, ?_, fun r hr ↦ lt_of_not_ge fun h ↦
    hr.2.not_ge (csInf_le hbdd ⟨⟨hr.1, hr.2.trans ht₁.2⟩, h⟩)⟩
  exact ContinuousWithinAt.closure_le (csInf_mem_closure hZ hbdd)
    ((hf _ ht₁).mono inter_subset_left) continuousWithinAt_const fun _ hz ↦ hz.2

/-- A continuous function on `Ioo a b` which lies above `c` just to the right of `a` and is at most
`c` somewhere in `Ioo a b` takes the value `c` at a first point: there is `t₁ ∈ Ioo a b` with
`f t₁ = c` and `c < f` on `Ioo a t₁`. -/
theorem ContinuousOn.exists_mem_Ioo_eq_and_forall_gt
    [ConditionallyCompleteLinearOrder X] [OrderTopology X] [DenselyOrdered X] {f : X → α}
    {a b : X} {c : α} (hf : ContinuousOn f (Ioo a b)) (hpos : ∀ᶠ r in 𝓝[>] a, c < f r)
    (hne : ∃ t ∈ Ioo a b, f t ≤ c) : ∃ t₁ ∈ Ioo a b, f t₁ = c ∧ ∀ r ∈ Ioo a t₁, c < f r := by
  obtain ⟨t₁, ht₁, hle, hgt⟩ := hf.exists_mem_Ioo_le_and_forall_gt hpos hne
  -- `f t₁` is a limit of values above `c`.
  refine ⟨t₁, ht₁, le_antisymm hle (ContinuousWithinAt.closure_le ?_ continuousWithinAt_const
    ((hf t₁ ht₁).mono (Ioo_subset_Ioo_right ht₁.2.le)) fun r hr ↦ (hgt r hr).le), hgt⟩
  rw [closure_Ioo ht₁.1.ne]
  exact right_mem_Icc.2 ht₁.1.le

/-- If a continuous function on `[a, b]` starts strictly above `c` and ends strictly below it,
then there is a last point `t ∈ (a, b)` where it equals `c`: `f t = c` and `f < c` on `(t, b]`.
This is the mirror image of `ContinuousOn.exists_mem_Ioo_eq_and_forall_gt` on the order dual. -/
theorem ContinuousOn.exists_mem_Ioo_eq_and_forall_mem_Ioc_lt
    [ConditionallyCompleteLinearOrder X] [OrderTopology X] [DenselyOrdered X] {f : X → α}
    {a b : X} {c : α} (hf : ContinuousOn f (Icc a b)) (hab : a ≤ b) (ha : c < f a)
    (hb : f b < c) : ∃ t ∈ Ioo a b, f t = c ∧ ∀ r ∈ Ioc t b, f r < c := by
  have hab' : a < b := hab.lt_of_ne <| by rintro rfl; exact lt_asymm ha hb
  -- By continuity, `f < c` just to the left of `b` and `c < f` just to the right of `a`.
  have hb' : ∀ᶠ r in 𝓝[<] b, f r < c := nhdsWithin_le_of_mem (Icc_mem_nhdsLT hab')
    ((hf b (right_mem_Icc.2 hab)).tendsto.eventually (isOpen_Iio.mem_nhds hb))
  have ha' : ∀ᶠ r in 𝓝[>] a, c < f r := nhdsWithin_le_of_mem (Icc_mem_nhdsGT hab')
    ((hf a (left_mem_Icc.2 hab)).tendsto.eventually (isOpen_Ioi.mem_nhds ha))
  have : (𝓝[>] a).NeBot := nhdsGT_neBot_of_exists_gt ⟨b, hab'⟩
  obtain ⟨u, hu, hua⟩ := (ha'.and (Ioo_mem_nhdsGT hab')).exists
  -- The first point at level `c` on the order dual, where `[a, b]` is traversed from `b` to `a`.
  obtain ⟨t, ht, htc, hlt⟩ := ContinuousOn.exists_mem_Ioo_eq_and_forall_gt (X := Xᵒᵈ) (α := αᵒᵈ)
    (f := OrderDual.toDual ∘ f ∘ OrderDual.ofDual) (a := OrderDual.toDual b)
    (b := OrderDual.toDual a) (c := OrderDual.toDual c)
    (continuous_toDual.comp_continuousOn ((hf.mono Ioo_subset_Icc_self).comp
      continuous_ofDual.continuousOn fun _ hx ↦ ⟨hx.2, hx.1⟩)) hb'
    ⟨OrderDual.toDual u, ⟨hua.2, hua.1⟩, hu.le⟩
  refine ⟨OrderDual.ofDual t, ⟨ht.2, ht.1⟩, htc, fun r hr ↦ ?_⟩
  rcases hr.2.eq_or_lt with rfl | hrb
  · exact hb
  · exact hlt (OrderDual.toDual r) ⟨hrb, hr.1⟩

/-- A function continuous on `Ioi a`, with values eventually in `Icc l u` to the right of `a`,
which tends neither to `l` nor to `u` at `a⁺`, takes values in a fixed interval `Icc c d` with
`l < c` and `d < u` at points arbitrarily close to `a` from the right. -/
theorem ContinuousOn.exists_frequently_mem_Icc_of_not_tendsto [OrderTopology α]
    [DenselyOrdered α] [ConditionallyCompleteLinearOrder X] [OrderTopology X] [DenselyOrdered X]
    [NoMaxOrder X] {f : X → α} {a : X} {l u : α} (hf : ContinuousOn f (Ioi a))
    (hlu : ∀ᶠ x in 𝓝[>] a, f x ∈ Icc l u) (hl : ¬Tendsto f (𝓝[>] a) (𝓝 l))
    (hu : ¬Tendsto f (𝓝[>] a) (𝓝 u)) :
    ∃ c d, l < c ∧ d < u ∧ ∃ᶠ x in 𝓝[>] a, f x ∈ Icc c d := by
  -- If `u ≤ l`, then `f` is eventually equal to `l`.
  by_cases hlu' : l < u
  swap
  · exact absurd (tendsto_nhds_of_eventually_eq
      (hlu.mono fun x hx => le_antisymm (hx.2.trans (not_lt.1 hlu')) hx.1)) hl
  obtain ⟨p, hlp, hpu⟩ := exists_between hlu'
  obtain ⟨q, hpq, hqu⟩ := exists_between hpu
  by_contra! H
  -- Near `a`, `f` avoids `Ioo p q`, so by connectedness it stays on one side of it.
  obtain ⟨ε, hε, hεH⟩ := (nhdsGT_basis a).eventually_iff.1 (H p q hlp hqu)
  rcases isPreconnected_Ioo.forall_le_or_forall_ge (hf.mono Ioo_subset_Ioi_self) hpq
    (fun x hx hxpq => hεH hx (Ioo_subset_Icc_self hxpq)) with hle | hge
  · refine hl (tendsto_order.2 ⟨fun b hb => hlu.mono fun x hx => hb.trans_le hx.1, fun b hb => ?_⟩)
    filter_upwards [H (min b p) q (lt_min hb hlp) hqu, Ioo_mem_nhdsGT hε] with x hx hxε
    exact lt_of_not_ge fun hbx => hx ⟨(min_le_left _ _).trans hbx, (hle x hxε).trans hpq.le⟩
  · refine hu (tendsto_order.2 ⟨fun b hb => ?_, fun b hb => hlu.mono fun x hx => hx.2.trans_lt hb⟩)
    filter_upwards [H p (max b q) hlp (max_lt hb hqu), Ioo_mem_nhdsGT hε] with x hx hxε
    exact lt_of_not_ge fun hxb => hx ⟨hpq.le.trans (hge x hxε), hxb.trans (le_max_left _ _)⟩

/-- In a densely ordered, conditionally complete linear order without endpoints with its
order topology, a continuous strictly increasing map on a neighbourhood of `x` into a linearly
ordered space with closed order relation maps it onto a neighbourhood of `f x`. -/
theorem StrictMonoOn.image_mem_nhds [ConditionallyCompleteLinearOrder X] [OrderTopology X]
    [DenselyOrdered X] [NoMinOrder X] [NoMaxOrder X] {f : X → α} (hf : StrictMonoOn f s)
    (hcont : ContinuousOn f s) {x : X} (hs : s ∈ 𝓝 x) : f '' s ∈ 𝓝 (f x) := by
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hs
  obtain ⟨a, hla, hax⟩ := exists_between hl
  obtain ⟨b, hxb, hbu⟩ := exists_between hu
  have hab : Icc a b ⊆ s := fun y hy ↦ hsub ⟨hla.trans_le hy.1, hy.2.trans_lt hbu⟩
  have hx : x ∈ s := mem_of_mem_nhds hs
  exact Filter.mem_of_superset (Icc_mem_nhds (hf (hab ⟨le_rfl, (hax.trans hxb).le⟩) hx hax)
    (hf hx (hab ⟨(hax.trans hxb).le, le_rfl⟩) hxb))
    ((intermediate_value_Icc (hax.trans hxb).le (hcont.mono hab)).trans (image_mono hab))

/-- In a densely ordered, conditionally complete linear order without endpoints with its
order topology, a continuous injection on a neighbourhood of `x` into a linearly ordered space
with closed order relation maps it onto a neighbourhood of `f x`. -/
theorem Set.InjOn.image_mem_nhds [ConditionallyCompleteLinearOrder X] [OrderTopology X]
    [DenselyOrdered X] [NoMinOrder X] [NoMaxOrder X] {f : X → α} (hf : InjOn f s)
    (hcont : ContinuousOn f s) {x : X} (hs : s ∈ 𝓝 x) : f '' s ∈ 𝓝 (f x) := by
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hs
  have hc := hcont.mono hsub
  refine mem_of_superset ?_ (image_mono hsub)
  rcases hc.strictMonoOn_of_injOn_Ioo (hl.trans hu) (hf.mono hsub) with hm | ha
  · exact hm.image_mem_nhds hc (Ioo_mem_nhds hl hu)
  · exact ha.dual_right.image_mem_nhds hc (Ioo_mem_nhds hl hu)

/-- A continuous injection from an open subset of a densely ordered, conditionally complete
linear order without endpoints with its order topology into a linearly ordered space with
closed order relation has open image. -/
theorem Set.InjOn.isOpen_image [ConditionallyCompleteLinearOrder X] [OrderTopology X]
    [DenselyOrdered X] [NoMinOrder X] [NoMaxOrder X] {f : X → α} (hf : InjOn f s)
    (hc : ContinuousOn f s) (hs : IsOpen s) : IsOpen (f '' s) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hf.image_mem_nhds hc (hs.mem_nhds hx)

/-- A continuous strictly increasing function on a preconnected linearly ordered space without
end points, with limits `a` at `-∞` and `b` at `+∞`, has range the open interval `(a, b)`. -/
theorem StrictMono.range_eq_Ioo_of_tendsto [LinearOrder X] [PreconnectedSpace X] [Nonempty X]
    [NoMinOrder X] [NoMaxOrder X] {f : X → α} (hf : StrictMono f) (hfc : Continuous f) {a b : α}
    (ha : Tendsto f atBot (𝓝 a)) (hb : Tendsto f atTop (𝓝 b)) : range f = Ioo a b := by
  refine Subset.antisymm (range_subset_iff.2 fun x ↦ ⟨hf.lt_of_tendsto ha x, hf.gt_of_tendsto hb x⟩)
    fun c hc ↦ mem_range_of_exists_le_of_exists_ge hfc ?_ ?_
  · exact (ha.eventually (Iio_mem_nhds hc.1)).exists.imp fun _ h ↦ le_of_lt h
  · exact (hb.eventually (Ioi_mem_nhds hc.2)).exists.imp fun _ h ↦ le_of_lt h

/-- A continuous strictly decreasing function on a preconnected linearly ordered space without
end points, with limits `a` at `-∞` and `b` at `+∞`, has range the open interval `(b, a)`. -/
theorem StrictAnti.range_eq_Ioo_of_tendsto [LinearOrder X] [PreconnectedSpace X] [Nonempty X]
    [NoMinOrder X] [NoMaxOrder X] {f : X → α} (hf : StrictAnti f) (hfc : Continuous f) {a b : α}
    (ha : Tendsto f atBot (𝓝 a)) (hb : Tendsto f atTop (𝓝 b)) : range f = Ioo b a := by
  refine Subset.antisymm (range_subset_iff.2 fun x ↦ ⟨hf.lt_of_tendsto hb x, hf.gt_of_tendsto ha x⟩)
    fun c hc ↦ mem_range_of_exists_le_of_exists_ge hfc ?_ ?_
  · exact (hb.eventually (Iio_mem_nhds hc.1)).exists.imp fun _ h ↦ le_of_lt h
  · exact (ha.eventually (Ioi_mem_nhds hc.2)).exists.imp fun _ h ↦ le_of_lt h

/-- A function `f` with `f (x + c) = -f x` for all `x`, with values in an ordered additive group,
vanishes somewhere on `[[a, a + c]]` if it is continuous there. -/
theorem Function.Antiperiodic.exists_mem_uIcc_eq_zero [ConditionallyCompleteLinearOrder X]
    [OrderTopology X] [DenselyOrdered X] [Add X] [AddGroup α] [AddLeftMono α] {f : X → α} {c : X}
    (h : Function.Antiperiodic f c) (a : X) (hf : ContinuousOn f (uIcc a (a + c))) :
    ∃ x ∈ uIcc a (a + c), f x = 0 := by
  -- The values at the two ends are negatives of each other.
  have h0 : (0 : α) ∈ uIcc (f a) (f (a + c)) := by
    rw [h a, mem_uIcc]
    rcases le_total 0 (f a) with h' | h'
    · exact .inr ⟨Left.neg_nonpos_iff.2 h', h'⟩
    · exact .inl ⟨h', Left.nonneg_neg_iff.2 h'⟩
  exact intermediate_value_uIcc hf h0

/-- A continuous function starting at or above a level and avoiding it on `[a, b)` stays
at or above that level throughout `[a, b]`. -/
theorem ContinuousOn.le_of_forall_Ico_ne [ConditionallyCompleteLinearOrder X] [OrderTopology X]
    [DenselyOrdered X] {f : X → α} {a b x : X} {c : α} (hf : ContinuousOn f (Icc a b))
    (ha : c ≤ f a) (hne : ∀ y ∈ Ico a b, f y ≠ c) (hx : x ∈ Icc a b) : c ≤ f x := by
  by_contra! hneg
  obtain ⟨y, hy, hfy⟩ := intermediate_value_Ico' hx.1 (hf.mono (Icc_subset_Icc_right hx.2))
    ⟨hneg, ha⟩
  exact hne y ⟨hy.1, hy.2.trans_le hx.2⟩ hfy

/-- The intermediate value theorem on the subtype `[a, b]`: a continuous function on `[a, b]`
whose values at `p ≤ q` have a nonpositive product vanishes somewhere in `[p, q]`. -/
theorem Continuous.exists_mem_Icc_eq_zero_of_mul_nonpos [ConditionallyCompleteLinearOrder X]
    [OrderTopology X] [DenselyOrdered X] [Ring α] [IsStrictOrderedRing α] {a b : X}
    {g : Icc a b → α} (hg : Continuous g) {p q : Icc a b} (hpq : p ≤ q) (h : g p * g q ≤ 0) :
    ∃ z ∈ Icc p q, g z = 0 := by
  have hab : a ≤ b := p.property.1.trans p.property.2
  have h0 : (0 : α) ∈ uIcc (g (projIcc a b hab p)) (g (projIcc a b hab q)) := by
    rw [projIcc_val, projIcc_val, mem_uIcc]
    rcases mul_nonpos_iff.1 h with h | h
    · exact .inr ⟨h.2, h.1⟩
    · exact .inl ⟨h.1, h.2⟩
  obtain ⟨t, ht, ht0⟩ :=
    intermediate_value_uIcc (hg.comp continuous_projIcc).continuousOn h0
  rw [uIcc_of_le (Subtype.coe_le_coe.2 hpq)] at ht
  have htab : t ∈ Icc a b := ⟨p.property.1.trans ht.1, ht.2.trans q.property.2⟩
  rw [Function.comp_apply, projIcc_of_mem hab htab] at ht0
  exact ⟨⟨t, htab⟩, ht, ht0⟩

/-- If a continuous function on the subtype `[a, b]` changes sign strictly between consecutive
points of a monotone family `x₀ ≤ x₁ ≤ ⋯ ≤ x_k`, then it has `k` zeros `z₀ < z₁ < ⋯ < z_{k-1}`,
with `zᵢ` strictly between `xᵢ` and `xᵢ₊₁`. -/
theorem Continuous.exists_strictMono_eq_zero_of_mul_neg [ConditionallyCompleteLinearOrder X]
    [OrderTopology X] [DenselyOrdered X] [Ring α] [IsStrictOrderedRing α] {a b : X}
    {g : Icc a b → α} (hg : Continuous g) {k : ℕ} {x : Fin (k + 1) → Icc a b} (hx : Monotone x)
    (h : ∀ i : Fin k, g (x i.castSucc) * g (x i.succ) < 0) :
    ∃ z : Fin k → Icc a b, StrictMono z ∧ (∀ i, z i ∈ Ioo (x i.castSucc) (x i.succ)) ∧
      ∀ i, g (z i) = 0 := by
  have hzero (i : Fin k) : ∃ z ∈ Ioo (x i.castSucc) (x i.succ), g z = 0 := by
    obtain ⟨z, ⟨hz₁, hz₂⟩, hz⟩ :=
      hg.exists_mem_Icc_eq_zero_of_mul_nonpos (hx (Fin.castSucc_le_succ i)) (h i).le
    refine ⟨z, ⟨hz₁.lt_of_ne ?_, hz₂.lt_of_ne ?_⟩, hz⟩ <;> rintro rfl
    · exact (h i).ne (by rw [hz, zero_mul])
    · exact (h i).ne (by rw [hz, mul_zero])
  choose z hz hz0 using hzero
  exact ⟨z, fun i j hij ↦ hx.lt_of_lt_succ_of_castSucc_lt hij (hz i).2 (hz j).1, hz, hz0⟩

/-- A continuous function from a preconnected additive group to an Archimedean linearly ordered
additive group satisfying `f (x + T) = f x + a` with `a ≠ 0` is surjective. -/
theorem Continuous.surjective_of_forall_add_eq_add [AddGroup X] [PreconnectedSpace X]
    [AddCommGroup α] [IsOrderedAddMonoid α] [Archimedean α] {f : X → α} {T : X} {a : α}
    (hf : Continuous f) (ha : a ≠ 0) (hper : ∀ x, f (x + T) = f x + a) :
    Function.Surjective f := fun y ↦ by
  have hshift (k : ℤ) : f (k • T) = f 0 + k • a := by
    simpa only [AddConstMap.coe_mk] using
      AddConstMapClass.map_zsmul_const (⟨f, hper⟩ : AddConstMap X α T a) k
  obtain ⟨k, hk⟩ := TauCeti.exists_lt_zsmul ha |y - f 0|
  refine intermediate_value_univ ((-k) • T) (k • T) hf ?_
  rw [hshift, hshift, neg_zsmul, ← sub_eq_add_neg]
  exact ⟨sub_le_comm.1 ((le_abs_self (f 0 - y)).trans (by rw [abs_sub_comm]; exact hk.le)),
    sub_le_iff_le_add'.1 ((le_abs_self (y - f 0)).trans hk.le)⟩

namespace TauCeti

/-- If `[a, b]` is covered by `P ∪ N`, `a` is adherent to `P` and `b` is not, then some point
`c ∈ [a, b)` is adherent to both `P` and `N`, and `(c, b]` lies in `N`. -/
theorem exists_mem_closure_inter_closure_Ioc_subset [ConditionallyCompleteLinearOrder X]
    [OrderTopology X] [DenselyOrdered X] {P N : Set X} {a b : X} (hab : a < b)
    (ha : a ∈ closure P) (hb : b ∉ closure P) (hcover : Icc a b ⊆ P ∪ N) :
    ∃ c ∈ Ico a b, c ∈ closure P ∩ closure N ∧ Ioc c b ⊆ N := by
  set K := closure P ∩ Icc a b
  have hKbdd : BddAbove K := ⟨b, fun t ht ↦ ht.2.2⟩
  have hcK : sSup K ∈ K :=
    (isClosed_closure.inter isClosed_Icc).csSup_mem ⟨a, ha, left_mem_Icc.2 hab.le⟩ hKbdd
  have hcb : sSup K < b := lt_of_le_of_ne hcK.2.2 fun h ↦ hb (h ▸ hcK.1)
  -- after the last point of `closure P` in `[a, b]`, the cover leaves only `N`
  have hN : Ioc (sSup K) b ⊆ N := fun t ht ↦ by
    have htI : t ∈ Icc a b := ⟨hcK.2.1.trans ht.1.le, ht.2⟩
    have htP : t ∉ closure P := fun h ↦ (not_le.2 ht.1) (le_csSup hKbdd ⟨h, htI⟩)
    exact (hcover htI).resolve_left fun h ↦ htP (subset_closure h)
  have hcl : sSup K ∈ closure (Ioo (sSup K) b) := by
    rw [closure_Ioo hcb.ne]
    exact left_mem_Icc.2 hcb.le
  exact ⟨sSup K, ⟨hcK.2.1, hcb⟩, ⟨hcK.1, closure_mono (Ioo_subset_Ioc_self.trans hN) hcl⟩, hN⟩

/-- If `[a, b]` is covered by `P ∪ N`, `b` is adherent to `P` and `a` is not, then some point
`c ∈ (a, b]` is adherent to both `P` and `N`, and `[a, c)` lies in `N`. This is the mirror image
of `exists_mem_closure_inter_closure_Ioc_subset`. -/
theorem exists_mem_closure_inter_closure_Ico_subset [ConditionallyCompleteLinearOrder X]
    [OrderTopology X] [DenselyOrdered X] {P N : Set X} {a b : X} (hab : a < b)
    (hb : b ∈ closure P) (ha : a ∉ closure P) (hcover : Icc a b ⊆ P ∪ N) :
    ∃ c ∈ Ioc a b, c ∈ closure P ∩ closure N ∧ Ico a c ⊆ N := by
  obtain ⟨c, hc, hcPN, hN⟩ := exists_mem_closure_inter_closure_Ioc_subset (X := Xᵒᵈ)
    (P := OrderDual.ofDual ⁻¹' P) (N := OrderDual.ofDual ⁻¹' N) (a := OrderDual.toDual b)
    (b := OrderDual.toDual a) hab hb ha (by rw [Icc_toDual]; exact preimage_mono hcover)
  refine ⟨OrderDual.ofDual c, ⟨hc.2, hc.1⟩, hcPN, fun t ht ↦ ?_⟩
  exact hN (a := OrderDual.toDual t) ⟨ht.2, ht.1⟩

end TauCeti

/-- The inverse of a continuous bijection from a conditionally complete densely ordered linear
order to a linearly ordered space with closed order relation is continuous. -/
theorem Continuous.continuous_symm_of_orderTopology.{u, v} {α : Type u} {β : Type v}
    [ConditionallyCompleteLinearOrder α] [DenselyOrdered α] [TopologicalSpace α] [OrderTopology α]
    [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β] {e : α ≃ β} (he : Continuous e) :
    Continuous e.symm := by
  have hopen {s : Set α} {t : Set β} (ht : IsOpen t) (hst : e ⁻¹' t = s) :
      IsOpen (e.symm ⁻¹' s) := by
    rw [← hst, e.symm_preimage_preimage]
    exact ht
  refine OrderTopology.continuous_iff.2 fun a ↦ ?_
  rcases he.strictMono_of_inj e.injective with hm | ha
  · refine ⟨hopen (isOpen_Ioi (a := e a)) ?_, hopen (isOpen_Iio (a := e a)) ?_⟩ <;>
      ext x <;> simp only [mem_preimage, mem_Ioi, mem_Iio, hm.lt_iff_lt]
  · refine ⟨hopen (isOpen_Iio (a := e a)) ?_, hopen (isOpen_Ioi (a := e a)) ?_⟩ <;>
      ext x <;> simp only [mem_preimage, mem_Ioi, mem_Iio, ha.lt_iff_gt]

/-- A continuous injection on an interval in a densely ordered, conditionally complete
linear order with its order topology is a topological embedding of the interval into any
linearly ordered space with closed order relation. The interval may include endpoints. -/
theorem Set.InjOn.isEmbedding_domRestrict [ConditionallyCompleteLinearOrder X] [OrderTopology X]
    [DenselyOrdered X] {f : X → α} (hf : InjOn f s) (hc : ContinuousOn f s)
    (hs : s.OrdConnected) : Topology.IsEmbedding (s.domRestrict f) := by
  cases isEmpty_or_nonempty s with
  | inl _ => exact .of_subsingleton _
  | inr h =>
    let : Inhabited s := ⟨h.some⟩
    let e := Equiv.ofInjective (s.domRestrict f) hf.injective
    have he : Continuous e := hc.domRestrict.subtype_mk _
    exact Topology.IsEmbedding.subtypeVal.comp
      (Homeomorph.mk e he he.continuous_symm_of_orderTopology).isEmbedding

namespace TauCeti

/-- The inverses of a family of strictly increasing surjections are jointly continuous in
the parameter and the target value. For each fixed input `x`, only continuity of
`s ↦ f s x` is required. -/
theorem continuous_parametric_invFun_of_strictMono {P α β : Type*} [TopologicalSpace P]
    [LinearOrder α] [TopologicalSpace α] [OrderTopology α] [Nonempty α]
    [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β] {f : P → α → β}
    (hc : ∀ x, Continuous fun s ↦ f s x) (hm : ∀ s, StrictMono (f s))
    (hs : ∀ s, Function.Surjective (f s)) :
    Continuous fun p : P × β ↦ Function.invFun (f p.1) p.2 := by
  refine OrderTopology.continuous_iff.2 fun a ↦ ?_
  have ha : Continuous fun p : P × β ↦ f p.1 a := (hc a).comp continuous_fst
  constructor
  · convert isOpen_lt ha continuous_snd using 1
    ext p
    simp only [mem_preimage, mem_Ioi, mem_ofPred_eq]
    rw [← (hm p.1).lt_iff_lt, Function.rightInverse_invFun (hs p.1) p.2]
  · convert isOpen_lt continuous_snd ha using 1
    ext p
    simp only [mem_preimage, mem_Iio, mem_ofPred_eq]
    rw [← (hm p.1).lt_iff_lt, Function.rightInverse_invFun (hs p.1) p.2]

end TauCeti

/-- The inverse `invFunOn f (Icc a b)` of a function continuous and strictly increasing on `[a, b]`
is continuous on `[f a, f b]`. -/
theorem StrictMonoOn.continuousOn_invFunOn_Icc {α β : Type*} [ConditionallyCompleteLinearOrder α]
    [DenselyOrdered α] [TopologicalSpace α] [OrderTopology α] [LinearOrder β] [TopologicalSpace β]
    [OrderTopology β] {f : α → β} {a b : α} (hf : StrictMonoOn f (Icc a b))
    (hcont : ContinuousOn f (Icc a b)) :
    ContinuousOn (Function.invFunOn f (Icc a b)) (Icc (f a) (f b)) := by
  have : Nonempty α := ⟨a⟩
  rcases le_or_gt a b with hab | hba
  · have h := hcont.continuousOn_invFunOn_image_of_isCompact isCompact_Icc subset_rfl hf.injOn
      (by simp)
    rwa [hcont.image_Icc_of_monotoneOn hab hf.monotoneOn] at h
  · -- On an empty interval the inverse is constant.
    refine continuousOn_const.congr fun y _ ↦ Function.invFunOn_neg ?_
    simp [Icc_eq_empty hba.not_ge]

/-- If a continuous function tends to positive infinity from the left at `T`,
a left inverse on a left neighbourhood tends to `T` from below. -/
theorem ContinuousOn.tendsto_nhdsLT_of_leftInvOn {α β : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]
    [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β]
    {f : α → β} {g : β → α} {s : Set α} {T : α} [NeBot (𝓝[<] T)]
    (hf : ContinuousOn f s) (hg : LeftInvOn g f s) (hs : s ∈ 𝓝[<] T)
    (ht : Tendsto f (𝓝[<] T) atTop) : Tendsto g atTop (𝓝[<] T) := by
  intro u hu
  obtain ⟨x, hx⟩ := Filter.nonempty_of_mem (self_mem_nhdsWithin (a := T) (s := Iio T))
  obtain ⟨a, ha, hau⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (mem_Iio.mp hx)).mp
    (inter_mem hs hu)
  obtain ⟨b, hab, hb⟩ := exists_between ha
  have him := isPreconnected_Ioo.intermediate_value_Ici
    (mem_Ioo.mpr ⟨hab, hb⟩) (le_principal_iff.mpr (Ioo_mem_nhdsLT ha))
    (hf.mono (hau.trans inter_subset_left)) ht
  have hmap := (hg.mono (hau.trans inter_subset_left)).mapsTo him
  exact mem_map_iff_exists_image.mpr
    ⟨_, Ici_mem_atTop _, hmap.image_subset.trans (hau.trans inter_subset_right)⟩

/-- If `f` is continuous and strictly increasing on `[a, b]`, with `a < b`, and `g` is a left
inverse of `f` there, then `g` is also a right inverse of `f` just to the right of `f a`, and
`g y` tends to `a` from the right as `y` tends to `f a` from the right. -/
theorem StrictMonoOn.eventually_apply_and_tendsto_of_leftInvOn {α β : Type*}
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]
    [LinearOrder β] [TopologicalSpace β] [OrderTopology β] {f : α → β} {g : β → α} {a b : α}
    (hf : StrictMonoOn f (Icc a b)) (hcont : ContinuousOn f (Icc a b)) (hab : a < b)
    (hg : LeftInvOn g f (Icc a b)) :
    (∀ᶠ y in 𝓝[>] (f a), f (g y) = y) ∧ Tendsto g (𝓝[>] (f a)) (𝓝[>] a) := by
  -- For `c ∈ (a, b]` and `y ∈ (f a, f c)`, `g y ∈ (a, c)` solves `f x = y`.
  have key : ∀ c ∈ Ioc a b, ∀ᶠ y in 𝓝[>] (f a), g y ∈ Ioo a c ∧ f (g y) = y := by
    intro c hc
    filter_upwards [Ioo_mem_nhdsGT (hf (left_mem_Icc.2 hab.le) ⟨hc.1.le, hc.2⟩ hc.1)] with y hy
    obtain ⟨x, hx, rfl⟩ :=
      intermediate_value_Ioo hc.1.le (hcont.mono (Icc_subset_Icc_right hc.2)) hy
    rw [hg ⟨hx.1.le, hx.2.le.trans hc.2⟩]
    exact ⟨hx, rfl⟩
  refine ⟨(key b ⟨hab, le_rfl⟩).mono fun y hy ↦ hy.2, tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩⟩
  · refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · filter_upwards [key b ⟨hab, le_rfl⟩] with y hy
      exact hc.trans hy.1.1
    · filter_upwards [key (min c b) ⟨lt_min hc hab, min_le_right c b⟩] with y hy
      exact hy.1.2.trans_le (min_le_left c b)
  · filter_upwards [key b ⟨hab, le_rfl⟩] with y hy
    exact hy.1.1

/-- If `γ = Γ ∘ θ` on `[[a, b]]` with `θ` continuous there, then `Γ` maps `[[θ a, θ b]]` into the
image `γ '' [[a, b]]`: by the intermediate value theorem, every point of `[[θ a, θ b]]` is a value
of `θ` on `[[a, b]]`. -/
theorem Set.EqOn.image_uIcc_subset_image {α δ X : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α] [LinearOrder δ] [TopologicalSpace δ]
    [OrderClosedTopology δ] {γ : α → X} {Γ : δ → X} {θ : α → δ} {a b : α}
    (h : EqOn γ (Γ ∘ θ) (uIcc a b)) (hθ : ContinuousOn θ (uIcc a b)) :
    Γ '' uIcc (θ a) (θ b) ⊆ γ '' uIcc a b := by
  rw [h.image_eq, image_comp]
  exact image_mono (intermediate_value_uIcc hθ)

namespace TauCeti

/-- A function `G : ℝ → ℝ` whose difference quotients lie in `[μ, P]`, `0 < μ`, takes every
integer value `n` at a point `s n`, and consecutive points are at least `1 / P` apart. Such a `G`
is `P`-Lipschitz, hence continuous. -/
theorem exists_eq_intCast_of_slope_mem_Icc {G : ℝ → ℝ} {μ P : ℝ} (hμ : 0 < μ)
    (hslope : ∀ s s', s ≤ s' → μ * (s' - s) ≤ G s' - G s ∧ G s' - G s ≤ P * (s' - s)) :
    ∃ s : ℤ → ℝ, (∀ n : ℤ, G (s n) = n) ∧ ∀ n : ℤ, s n + P⁻¹ ≤ s (n + 1) := by
  have hμP : μ ≤ P := by
    have := hslope 0 1 zero_le_one
    simp only [sub_zero, mul_one] at this
    linarith
  have hG : Continuous G := by
    refine (LipschitzWith.of_dist_le_mul (K := P.toNNReal) fun s s' ↦ ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (hμ.le.trans hμP)]
    rcases le_total s s' with h | h
    · have := hslope s s' h
      rw [abs_sub_comm (G s), abs_sub_comm s, abs_of_nonneg (sub_nonneg.2 h),
        abs_of_nonneg ((mul_nonneg hμ.le (sub_nonneg.2 h)).trans this.1)]
      exact this.2
    · have := hslope s' s h
      rw [abs_of_nonneg (sub_nonneg.2 h),
        abs_of_nonneg ((mul_nonneg hμ.le (sub_nonneg.2 h)).trans this.1)]
      exact this.2
  have htop : Tendsto G atTop atTop := by
    refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono fun s hs ↦ ?_)
      (tendsto_atTop_add_const_left _ (G 0) (tendsto_id.const_mul_atTop hμ))
    have := (hslope 0 s hs).1
    simp only [id, sub_zero] at this ⊢
    linarith
  have hbot : Tendsto G atBot atBot := by
    refine tendsto_atBot_mono' atBot ((eventually_le_atBot 0).mono fun s hs ↦ ?_)
      (tendsto_atBot_add_const_left _ (G 0) (tendsto_id.const_mul_atBot hμ))
    have := (hslope s 0 hs).1
    simp only [id, zero_sub] at this ⊢
    linarith
  choose s hs using fun n : ℤ ↦ hG.surjective htop hbot n
  refine ⟨s, hs, fun n ↦ ?_⟩
  have h1 : G (s (n + 1)) - G (s n) = 1 := by
    rw [hs, hs]
    push_cast
    ring
  have hle : s n ≤ s (n + 1) := by
    by_contra! hlt
    have := (hslope _ _ hlt.le).1
    nlinarith
  have := (hslope _ _ hle).2
  rw [h1] at this
  rw [← le_sub_iff_add_le', inv_le_iff_one_le_mul₀ (hμ.trans_le hμP), mul_comm]
  exact this

end TauCeti

open Filter Set

/-- A continuous function that is at most `c` at arbitrarily large points, and at least `c` at
arbitrarily large points, takes the value `c` at arbitrarily large points. -/
theorem Continuous.frequently_atTop_eq {X Y : Type*} [ConditionallyCompleteLinearOrder X]
    [TopologicalSpace X] [OrderTopology X] [DenselyOrdered X] [LinearOrder Y] [TopologicalSpace Y]
    [OrderClosedTopology Y] {f : X → Y} (hf : Continuous f) {c : Y}
    (hle : ∃ᶠ x in atTop, f x ≤ c) (hge : ∃ᶠ x in atTop, c ≤ f x) :
    ∃ᶠ x in atTop, f x = c := by
  have : Nonempty X := hle.exists.nonempty
  refine frequently_atTop.2 fun b ↦ ?_
  obtain ⟨x, hbx, hx⟩ := frequently_atTop.1 hle b
  obtain ⟨y, hby, hy⟩ := frequently_atTop.1 hge b
  obtain ⟨z, hz, hfz⟩ :=
    intermediate_value_uIcc hf.continuousOn (Icc_subset_uIcc (mem_Icc.2 ⟨hx, hy⟩))
  exact ⟨z, (le_inf hbx hby).trans hz.1, hfz⟩
