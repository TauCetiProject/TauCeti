/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Proper spaces and compact exhaustions with diverging distance

A pseudometric space is proper, that is, its closed balls are compact, exactly when it admits an
increasing sequence of compact sets `K n` covering it such that the distance from a fixed point
`p` tends to infinity along every sequence `q` with `q n ∉ K n`.

In a proper space the closed balls `closedBall p n` form such an exhaustion. Conversely, the
divergence condition alone makes every bounded set lie in some `K n`, so monotonicity and covering
are unnecessary for this direction. The base point `p` is arbitrary on both sides.

This is the equivalence of assertions (b) and (e) in do Carmo's statement of the Hopf–Rinow
theorem.  It holds in every pseudometric space; the Riemannian structure plays no role.

## Main results

* `TauCeti.exists_subset_of_isBounded_of_tendsto_dist`: under the divergence condition, every
  bounded set lies in some `K n`.
* `TauCeti.properSpace_of_isCompact_of_tendsto_dist`: compact `K n` with the divergence condition
  make the space proper.
* `TauCeti.exists_isCompact_monotone_iUnion_eq_univ_tendsto_dist`: a proper space has an
  exhaustion by compact sets with the divergence condition, namely by the closed balls about `p`.
* `TauCeti.properSpace_iff_exists_isCompact_monotone_iUnion_eq_univ_tendsto_dist`: the
  equivalence.
* `CompactExhaustion.closedBall`: the closed balls of natural radius about a point, as a
  `CompactExhaustion` of a proper space; a point `x` first enters it at the index `⌈dist x p⌉₊`
  (`CompactExhaustion.find_closedBall`).
* `TauCeti.isBounded_iff_isCompact_closure`: in a proper pseudometric space, a set is bounded
  exactly when its closure is compact.
* `IsClosed.exists_le_dist_of_not_isCompact`: a closed noncompact set in a proper
  pseudometric space has points arbitrarily far from any fixed point.
* `TauCeti.exists_seq_tendsto_limsup_cocompact`: a cocompact limit superior is realized along
  a sequence escaping to infinity under the usual limit superior boundedness conditions.
* `Homeomorph.isBounded_image_iff`: a homeomorphism between proper pseudometric spaces preserves
  and reflects boundedness of subsets.
* `ContinuousOn.exists_closedBall_subset_and_le_dist`: inside a neighbourhood of an isolated point
  of a fibre in a proper pseudometric space on which `f` is continuous, a closed ball isolating the
  point with a positive lower bound on `dist (f z) (f x)` on its boundary sphere.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 7, §2, Thm. 2.8, the equivalence
  of assertions (b) and (e).
-/

public section

open Filter Metric Set Topology

namespace TauCeti

variable {α : Type*} [PseudoMetricSpace α]

/-- A closed noncompact set in a proper pseudometric space has a point at distance at least
`R` from any given point `p`. -/
theorem _root_.IsClosed.exists_le_dist_of_not_isCompact [ProperSpace α]
    {K : Set α} (hK : IsClosed K) (hnc : ¬ IsCompact K) (p : α) (R : ℝ) :
    ∃ q ∈ K, R ≤ dist p q := by
  by_contra! h
  exact hnc ((isCompact_closedBall p R).of_isClosed_subset hK
    (fun q hq ↦ mem_closedBall'.2 (h q hq).le))

/-- An eventually upper bounded and frequently lower bounded function on a proper noncompact
pseudometric space realizes its cocompact limit superior along a sequence whose distance from `p`
tends to infinity. -/
theorem exists_seq_tendsto_limsup_cocompact [ProperSpace α] [NoncompactSpace α]
    {β : Type*} [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
    [FirstCountableTopology β] (p : α) {f : α → β}
    (hc : (cocompact α).IsCoboundedUnder (· ≤ ·) f := by isBoundedDefault)
    (hb : (cocompact α).IsBoundedUnder (· ≤ ·) f := by isBoundedDefault) :
    ∃ q : ℕ → α, Tendsto (fun n ↦ dist p (q n)) atTop atTop ∧
      Tendsto (fun n ↦ f (q n)) atTop (𝓝 (limsup f (cocompact α))) := by
  let : IsCountablyGenerated (cocompact α) := by
    rw [← comap_dist_left_atTop_eq_cocompact p]
    infer_instance
  obtain ⟨q, hq, hescape⟩ := exists_seq_tendsto_limsup hc hb
  exact ⟨q, (tendsto_dist_left_cocompact_atTop p).comp hescape, hq⟩

/-- If the distance from `p` tends to infinity along every sequence `q` with `q n ∉ K n`, then every
bounded set is contained in some `K n`. -/
theorem exists_subset_of_isBounded_of_tendsto_dist {p : α} {K : ℕ → Set α}
    (hK : ∀ q : ℕ → α, (∀ n, q n ∉ K n) → Tendsto (fun n ↦ dist p (q n)) atTop atTop)
    {s : Set α} (hs : Bornology.IsBounded s) : ∃ n, s ⊆ K n := by
  by_contra! h
  choose q hqs hqK using fun n ↦ not_subset.1 (h n)
  obtain ⟨R, hR⟩ := hs.subset_closedBall p
  obtain ⟨n, hn⟩ := ((hK q hqK).eventually_gt_atTop R).exists
  exact (hn.trans_le (mem_closedBall'.1 (hR (hqs n)))).false

/-- A pseudometric space is proper if it has a sequence of compact sets `K n` such that the distance
from some point `p` tends to infinity along every sequence `q` with `q n ∉ K n`.

This is the implication from assertion (e) to assertion (b) in do Carmo's Hopf–Rinow theorem.
Neither monotonicity of `K` nor `⋃ n, K n = univ` is needed. -/
theorem properSpace_of_isCompact_of_tendsto_dist {p : α} {K : ℕ → Set α}
    (hKc : ∀ n, IsCompact (K n))
    (hK : ∀ q : ℕ → α, (∀ n, q n ∉ K n) → Tendsto (fun n ↦ dist p (q n)) atTop atTop) :
    ProperSpace α where
  isCompact_closedBall x r := by
    obtain ⟨n, hn⟩ := exists_subset_of_isBounded_of_tendsto_dist hK (isBounded_closedBall (x := x))
    exact (hKc n).of_isClosed_subset isClosed_closedBall hn

/-- In a proper pseudometric space, the closed balls `closedBall p n` form an increasing sequence of
compact sets covering the space along which the distance from `p` diverges: if `q n ∉ K n` for
every `n`, then `dist p (q n)` tends to infinity.

This is the implication from assertion (b) to assertion (e) in do Carmo's Hopf–Rinow theorem. -/
theorem exists_isCompact_monotone_iUnion_eq_univ_tendsto_dist [ProperSpace α] (p : α) :
    ∃ K : ℕ → Set α, (∀ n, IsCompact (K n)) ∧ Monotone K ∧ (⋃ n, K n) = univ ∧
      ∀ q : ℕ → α, (∀ n, q n ∉ K n) → Tendsto (fun n ↦ dist p (q n)) atTop atTop := by
  refine ⟨fun n ↦ closedBall p n, fun n ↦ isCompact_closedBall p n,
    fun m n hmn ↦ closedBall_subset_closedBall (Nat.cast_le.2 hmn), iUnion_closedBall_nat p,
    fun q hq ↦ tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop⟩
  exact (not_le.1 (mt mem_closedBall'.2 (hq n))).le

/-- **Properness via a compact exhaustion.** A pseudometric space is proper if and only if, for a
given point `p`, it is the union of an increasing sequence of compact sets `K n` such that the
distance from `p` tends to infinity along every sequence `q` with `q n ∉ K n`.

This is the equivalence of assertions (b) and (e) in do Carmo's Hopf–Rinow theorem. -/
theorem properSpace_iff_exists_isCompact_monotone_iUnion_eq_univ_tendsto_dist (p : α) :
    ProperSpace α ↔ ∃ K : ℕ → Set α, (∀ n, IsCompact (K n)) ∧ Monotone K ∧ (⋃ n, K n) = univ ∧
      ∀ q : ℕ → α, (∀ n, q n ∉ K n) → Tendsto (fun n ↦ dist p (q n)) atTop atTop :=
  ⟨fun _ ↦ exists_isCompact_monotone_iUnion_eq_univ_tendsto_dist p,
    fun ⟨_, hKc, _, _, hK⟩ ↦ properSpace_of_isCompact_of_tendsto_dist hKc hK⟩

/-- In a proper pseudometric space, a set is bounded if and only if its closure is compact. -/
theorem isBounded_iff_isCompact_closure [ProperSpace α] {s : Set α} :
    Bornology.IsBounded s ↔ IsCompact (closure s) :=
  ⟨Bornology.IsBounded.isCompact_closure, fun h => h.isBounded.subset subset_closure⟩

/-- A homeomorphism between proper pseudometric spaces preserves boundedness of sets. -/
@[simp]
theorem _root_.Homeomorph.isBounded_image_iff {β : Type*} [PseudoMetricSpace β]
    [ProperSpace α] [ProperSpace β] (e : α ≃ₜ β) {s : Set α} :
    Bornology.IsBounded (e '' s) ↔ Bornology.IsBounded s := by
  rw [isBounded_iff_isCompact_closure, isBounded_iff_isCompact_closure,
    ← e.image_closure, e.isCompact_image]

/-- Inside any neighbourhood `U` of an isolated point `x` of `f⁻¹(f x)` on which `f` is
continuous, there is a closed ball about `x` contained in `U` whose only solution of `f z = f x`
is `x`, and a positive lower bound for `dist (f z) (f x)` on its boundary sphere. -/
theorem _root_.ContinuousOn.exists_closedBall_subset_and_le_dist [ProperSpace α] {β : Type*}
    [MetricSpace β] {f : α → β} {x : α} {U : Set α} (hf : ContinuousOn f U) (hU : U ∈ 𝓝 x)
    (hiso : ∀ᶠ z in 𝓝[≠] x, f z ≠ f x) :
    ∃ r > 0, ∃ δ > 0, closedBall x r ⊆ U ∧ (∀ z ∈ sphere x r, δ ≤ dist (f z) (f x)) ∧
      (∀ z ∈ closedBall x r, f z = f x → z = x) := by
  obtain ⟨R, hR, hRU⟩ := Metric.eventually_nhds_iff_ball.1
    (Filter.Eventually.and hU (eventually_nhdsWithin_iff.1 hiso))
  have hr : 0 < R / 2 := half_pos hR
  have hrR : closedBall x (R / 2) ⊆ ball x R := closedBall_subset_ball (half_lt_self hR)
  have hU' : closedBall x (R / 2) ⊆ U := fun z hz ↦ (hRU z (hrR hz)).1
  have hiso' (z : α) (hz : z ∈ closedBall x (R / 2)) (hfz : f z = f x) : z = x :=
    by_contra fun hzx ↦ (hRU z (hrR hz)).2 hzx hfz
  have hcont : ContinuousOn (fun z ↦ dist (f z) (f x)) (sphere x (R / 2)) :=
    (continuous_id.dist (continuous_const (y := f x))).comp_continuousOn
      (hf.mono (sphere_subset_closedBall.trans hU'))
  obtain ⟨δ, hδ, hfδ⟩ := (isCompact_sphere x (R / 2)).exists_forall_le' hcont
    fun z hz ↦ dist_pos.2 fun h ↦
      hr.ne' (by rw [← mem_sphere.1 hz, hiso' z (sphere_subset_closedBall hz) h, dist_self])
  exact ⟨R / 2, hr, δ, hδ, hU', hfδ, hiso'⟩

end TauCeti

namespace CompactExhaustion

variable {α : Type*} [PseudoMetricSpace α] [ProperSpace α]

/-- The compact exhaustion of a proper pseudometric space by the closed balls of natural radius
about a point `p`. Its `n`th set is `Metric.closedBall p n`, and a point `x` first enters it at the
index `⌈dist x p⌉₊` (`CompactExhaustion.find_closedBall`). -/
def closedBall (p : α) : CompactExhaustion α where
  toFun n := Metric.closedBall p n
  isCompact' n := isCompact_closedBall p n
  subset_interior_succ' n :=
    (closedBall_subset_ball (by simp)).trans ball_subset_interior_closedBall
  iUnion_eq' := iUnion_closedBall_nat p

@[simp]
theorem closedBall_apply (p : α) (n : ℕ) : closedBall p n = Metric.closedBall p n :=
  (rfl)

/-- A point `x` first enters the closed balls of natural radius about `p` at the index
`⌈dist x p⌉₊`. -/
@[simp]
theorem find_closedBall (p x : α) : (closedBall p).find x = ⌈dist x p⌉₊ :=
  le_antisymm ((closedBall p).mem_iff_find_le.1 (mem_closedBall.2 (Nat.le_ceil _)))
    (Nat.ceil_le.2 (mem_closedBall.1 ((closedBall p).mem_find x)))

end CompactExhaustion
