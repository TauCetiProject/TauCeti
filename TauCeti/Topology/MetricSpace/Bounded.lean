/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Topology.EMetricSpace.Bounded

/-!
# Bounded sets in metric spaces: diameters and balls far away

Any two points of a bounded set are within its diameter (`Metric.edist_le_diam_of_mem`), and in
a bounded space any two points are within the diameter of the whole space
(`Metric.edist_le_diam_univ`), in the extended form used by Mathlib's Hölder bounds. If the fibres
of a map on a bounded space have diameter less than `ε`, then two points with the same image are at
distance less than `ε` (`Metric.dist_lt_of_forall_diam_preimage_singleton_lt`).

Closed balls of a fixed radius `r` leave every bounded set as their centre does: as `x` tends to
infinity in the cobounded filter, `closedBall x r` is eventually contained in every set whose
complement is bounded (`Metric.tendsto_closedBall_cobounded_smallSets`). So a property holding
near infinity eventually holds on whole balls of radius `r`, which is the form in which local
estimates on balls, such as mean-value inequalities, are applied near infinity. In particular a
property holding near infinity holds on a neighbourhood of each point near infinity
(`Metric.eventually_cobounded_eventually_nhds`).

A nonempty compact set attains its diameter at some pair of its points
(`IsCompact.exists_mem_diam_eq_dist`), the real form of `IsCompact.exists_mem_ediam_eq_edist`.

In a proper space the frontier of a bounded set is compact
(`Bornology.IsBounded.isCompact_frontier`), as a closed subset of its compact closure.

Two functions with bounded ranges are at finite uniform distance
(`Bornology.IsBounded.iSup_edist_ne_top`).

The distances from a point to the points of a bounded set `S` are bounded above
(`Bornology.IsBounded.bddAbove_range_dist`), and when `S` is also nonempty its *circumradius*
`x ↦ ⨆ a : S, dist x a` is `1`-Lipschitz (`Bornology.IsBounded.lipschitzWith_iSup_dist`).

In a proper pseudometric space, closed balls are compact and hence totally bounded, so any
function whose distance from a base point is uniformly bounded has totally bounded range
(`Metric.totallyBounded_range_of_dist_le`). In any pseudometric space, the range of a family is
totally bounded exactly when, at every scale, finitely many of its members approximate all of them
(`Metric.totallyBounded_range_iff`).

Finitely many points converging to a common limit have diameter tending to `0`
(`Metric.tendsto_diam_image_finset_of_tendsto`).
-/

public section

open scoped Topology

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- Any two points of a bounded set are within its diameter. -/
theorem edist_le_diam_of_mem {s : Set X} (hs : Bornology.IsBounded s) {x y : X} (hx : x ∈ s)
    (hy : y ∈ s) : edist x y ≤ ((diam s).toNNReal : ENNReal) := by
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (dist_le_diam_of_mem hs hx hy)

/-- In a bounded space any two points are within the diameter of the whole space. -/
theorem edist_le_diam_univ [BoundedSpace X] (x y : X) :
    edist x y ≤ ((diam (Set.univ : Set X)).toNNReal : ENNReal) :=
  edist_le_diam_of_mem (Bornology.isBounded_univ.2 inferInstance) (Set.mem_univ x)
    (Set.mem_univ y)

/-- If every fibre of a map `a` on a bounded space has diameter less than `ε`, then two points with
the same image under `a` are at distance less than `ε`. -/
theorem dist_lt_of_forall_diam_preimage_singleton_lt [BoundedSpace X] {ι : Type*} {a : X → ι}
    {ε : ℝ} (ha : ∀ i, diam (a ⁻¹' {i}) < ε) {x y : X} (hxy : a x = a y) : dist x y < ε :=
  (dist_le_diam_of_mem (Bornology.IsBounded.all _) (Set.mem_preimage.2 hxy)
    (Set.mem_preimage.2 (Set.mem_singleton _))).trans_lt (ha (a y))

/-- Closed balls of a fixed radius tend to infinity with their centres: as `x` tends to infinity
in the cobounded filter, `closedBall x r` is eventually contained in each set whose complement is
bounded. -/
theorem tendsto_closedBall_cobounded_smallSets (r : ℝ) :
    Filter.Tendsto (fun x : X ↦ closedBall x r) (Bornology.cobounded X)
      (Bornology.cobounded X).smallSets := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨c⟩⟩
  · simp [Filter.filter_eq_bot_of_isEmpty]
  refine ((hasBasis_cobounded_compl_closedBall c).smallSets).tendsto_right_iff.2 fun s _ ↦ ?_
  refine (hasBasis_cobounded_compl_closedBall c).eventually_iff.2
    ⟨s + r, trivial, fun x hx y hy ↦ ?_⟩
  simp only [Set.mem_compl_iff, mem_closedBall, not_le] at hx ⊢
  linarith [dist_triangle x y c, mem_closedBall'.1 hy]

/-- A property holds near every point of a neighbourhood of infinity exactly when it holds on a
neighbourhood of infinity: the cobounded filter has a basis of open sets. -/
theorem eventually_cobounded_eventually_nhds {p : X → Prop} :
    (∀ᶠ x in Bornology.cobounded X, ∀ᶠ y in 𝓝 x, p y) ↔ ∀ᶠ x in Bornology.cobounded X, p x := by
  refine ⟨fun h ↦ h.mono fun _ hx ↦ hx.self_of_nhds, fun h ↦ ?_⟩
  filter_upwards [(tendsto_closedBall_cobounded_smallSets 1).eventually
    (Filter.eventually_smallSets_subset.2 h)] with x hx
  exact Filter.mem_of_superset (closedBall_mem_nhds x one_pos) hx

/-- In a proper pseudometric space, the range of a function bounded in distance from a base point
is totally bounded. -/
theorem totallyBounded_range_of_dist_le [ProperSpace X] {ι : Type*} {f : ι → X} {c : X} {M : ℝ}
    (hM : ∀ i, dist (f i) c ≤ M) : TotallyBounded (Set.range f) :=
  (isCompact_closedBall c M).totallyBounded.subset
    (Set.range_subset_iff.2 fun i ↦ mem_closedBall.2 (hM i))

/-- The range of a family in a pseudometric space is totally bounded exactly when, for every
`ε > 0`, finitely many members of the family are such that every member is at distance less than `ε`
from one of them. This is the real form of `EMetric.totallyBounded_range_iff`. -/
theorem totallyBounded_range_iff {ι : Type*} {f : ι → X} :
    TotallyBounded (Set.range f) ↔
      ∀ ε > 0, ∃ t : Set ι, t.Finite ∧ ∀ i, ∃ j ∈ t, dist (f i) (f j) < ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ↦ EMetric.totallyBounded_range_iff.2 fun ε hε ↦ ?_⟩
  · simpa only [edist_lt_ofReal] using
      EMetric.totallyBounded_range_iff.1 h (.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  · obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    obtain ⟨t, ht, H⟩ := h δ (by exact_mod_cast hδ)
    exact ⟨t, ht, fun i ↦ (H i).imp fun j hj ↦ ⟨hj.1, (edist_lt_coe.2 hj.2).trans hδε⟩⟩

/-- Finitely many points converging to a common limit have diameter tending to `0`. -/
theorem tendsto_diam_image_finset_of_tendsto {ι β : Type*} {l : Filter β} {z : ι → β → X}
    {T : Finset ι} {z₀ : X} (hz : ∀ k ∈ T, Filter.Tendsto (z k) l (𝓝 z₀)) :
    Filter.Tendsto (fun n ↦ diam ((z · n) '' T)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [(Filter.eventually_all_finset T).2 fun k hk ↦
    hz k hk (closedBall_mem_nhds z₀ (by positivity : 0 < ε / 3))] with n hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg diam_nonneg]
  refine (diam_le_of_subset_closedBall (x := z₀) (r := ε / 3) (by positivity) ?_).trans_lt
    (by linarith)
  rintro _ ⟨k, hk, rfl⟩
  exact hn k hk

end Metric

/-- A nonempty compact set in a pseudometric space attains its diameter at some pair of its
points. -/
theorem IsCompact.exists_mem_diam_eq_dist {X : Type*} [PseudoMetricSpace X] {s : Set X}
    (hs : IsCompact s) (hne : s.Nonempty) : ∃ x ∈ s, ∃ y ∈ s, Metric.diam s = dist x y := by
  obtain ⟨x, hx, y, hy, h⟩ := hs.exists_mem_ediam_eq_edist hne
  exact ⟨x, hx, y, hy, by rw [Metric.diam, h, dist_edist]⟩

/-- In a proper space the frontier of a bounded set is compact. -/
theorem Bornology.IsBounded.isCompact_frontier {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {s : Set X} (hs : Bornology.IsBounded s) : IsCompact (frontier s) :=
  hs.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

/-- Two functions with bounded ranges are at finite uniform distance. -/
theorem Bornology.IsBounded.iSup_edist_ne_top {X : Type*} [PseudoMetricSpace X] {ι : Sort*}
    {f g : ι → X} (hf : Bornology.IsBounded (Set.range f))
    (hg : Bornology.IsBounded (Set.range g)) : ⨆ i, edist (f i) (g i) ≠ ⊤ :=
  ne_top_of_le_ne_top (hf.union hg).ediam_ne_top (iSup_le fun i ↦
    Metric.edist_le_ediam_of_mem (Or.inl (Set.mem_range_self i)) (Or.inr (Set.mem_range_self i)))

/-- The distances from a point to the points of a bounded set are bounded above. -/
theorem Bornology.IsBounded.bddAbove_range_dist {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hS : Bornology.IsBounded S) (x : X) : BddAbove (Set.range fun a : S ↦ dist x a) := by
  obtain ⟨r, hr⟩ := hS.subset_closedBall x
  exact ⟨r, by rintro _ ⟨a, rfl⟩; exact Metric.mem_closedBall'.1 (hr a.property)⟩

/-- The circumradius `x ↦ ⨆ a : S, dist x a` of a nonempty bounded set `S` is `1`-Lipschitz. -/
theorem Bornology.IsBounded.lipschitzWith_iSup_dist {X : Type*} [PseudoMetricSpace X]
    {S : Set X} (hS : Bornology.IsBounded S) (hne : S.Nonempty) :
    LipschitzWith 1 fun x : X ↦ ⨆ a : S, dist x a := by
  have := hne.to_subtype
  refine LipschitzWith.of_le_add fun x y ↦ ciSup_le fun a ↦ ?_
  linarith [dist_triangle x y a, le_ciSup (hS.bddAbove_range_dist y) a]
