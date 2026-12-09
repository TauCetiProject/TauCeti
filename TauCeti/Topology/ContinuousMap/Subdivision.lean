/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval
import TauCeti.Topology.MetricSpace.Lebesgue
import TauCeti.Topology.UnitInterval.Mesh

/-!
# Subdividing a continuous-map square under a cover

A continuous square whose image points each have a neighbourhood in a given family of sets (for
example an open cover) admits a finite grid subdivision such that every closed grid cell maps into
one member of the family. This is useful, in particular, for turning a homotopy between paths
into relations among paths lying in members of an open cover.

The grid construction adapts `coveredPartwise_exists` from
`LeanPool.DirectedTopologyLean4.DihomotopyCover.lean` (LeanPool commit
`34ba5ae88508eccb9d88380a7126a595e3796832`, Apache-2.0; copyright (c) 2026 Dominique Lawson,
Henning Basold, and Peter Bruin). The general form follows Mathlib's
`exists_monotone_Icc_subset_open_cover_unitInterval_prod_self`.
-/

public section

open Set
open scoped Topology unitInterval

namespace ContinuousMap

/-- A continuous map from the unit square can be subdivided into a finite grid whose cells each
map into one member of any given family of sets that are neighbourhoods of its image points (for
example an open cover of its image). The times are monotone, start at `0`, and are eventually
constant at `1`; `m` is a bound after which they are constant. -/
theorem exists_grid_subdivision {X : Type*} [TopologicalSpace X] {ι : Sort*}
    (K : C(I × I, X)) (U : ι → Set X)
    (hU : ∀ x, ∃ i, U i ∈ 𝓝 (K x)) :
    ∃ (m : ℕ) (t : ℕ → I), t 0 = 0 ∧ Monotone t ∧
      (∀ n, m ≤ n → t n = 1) ∧
      ∀ j k, ∃ i, MapsTo K (Icc (t j) (t (j + 1)) ×ˢ Icc (t k) (t (k + 1))) (U i) := by
  obtain ⟨t, ht0, hmono, ⟨m, htail⟩, hcell⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
      (fun i => isOpen_interior.preimage K.continuous) fun x _ =>
        mem_iUnion.2 ((hU x).imp fun _ => mem_interior_iff_mem_nhds.2)
  exact ⟨m, t, ht0, hmono, htail, fun j k =>
    (hcell j k).imp fun _ h => Subset.trans h (preimage_mono interior_subset)⟩

/-! ### Square grids with prescribed and forbidden times

Adapted from `Mei/Topology/ContinuousMap/Subdivision.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2020 Patrick Massot and 2026 Mei contributors.
The mesh-size argument follows Mathlib's
`exists_monotone_Icc_subset_open_cover_unitInterval_prod_self`
(Patrick Massot and Kim Morrison, Apache 2.0).
-/

/-- Subdivide a continuous square under a cover by neighbourhoods, choosing every mesh time
outside a countable exceptional set and passing through finitely many prescribed
times. The endpoints and the prescribed times must avoid that set. -/
theorem exists_grid_subdivision_avoiding {X : Type*} {ι : Sort*} [TopologicalSpace X]
    (f : C(I × I, X))
    (U : ι → Set X) (hU : ∀ x, ∃ j, U j ∈ 𝓝 (f x))
    (S : Set ℝ) (hS : S.Countable) (h0 : 0 ∉ S) (h1 : 1 ∉ S)
    (T : Finset unitInterval) (hT : ∀ τ ∈ T, (τ : ℝ) ∉ S) :
    ∃ (m : ℕ) (t : ℕ → unitInterval), t 0 = 0 ∧ Monotone t ∧
      (∀ n, m ≤ n → t n = 1) ∧ (∀ n, (t n : ℝ) ∉ S) ∧ (∀ τ ∈ T, ∃ a, t a = τ) ∧
      ∀ a b, ∃ j, MapsTo f (Icc (t a) (t (a + 1)) ×ˢ Icc (t b) (t (b + 1))) (U j) := by
  obtain ⟨ε, hε, hball⟩ := TauCeti.lebesgue_number_lemma_of_metric_of_mem_nhds
    (c := fun j => f ⁻¹' U j) isCompact_univ fun x _ =>
      (hU x).imp fun _ hj => f.continuous.continuousAt.preimage_mem_nhds hj
  obtain ⟨δ, hδ, havoid⟩ := hS.exists_pos_addNSMul_notMem h0 h1 hε
  let t := Icc.addNSMul (zero_le_one : (0 : ℝ) ≤ 1) δ
  obtain ⟨m, hm⟩ := Icc.addNSMul_eq_right (zero_le_one : (0 : ℝ) ≤ 1) hδ.1
  have ht0 : t 0 = 0 := Subtype.ext (Icc.addNSMul_zero _)
  -- Every cell of the uniform mesh lies in one member of the cover.
  have huniform (a b : ℕ) :
      ∃ j, MapsTo f (Icc (t a) (t (a + 1)) ×ˢ Icc (t b) (t (b + 1))) (U j) := by
    obtain ⟨j, hj⟩ := hball (t a, t b) (mem_univ _)
    refine ⟨j, fun x hx => hj ?_⟩
    exact Metric.mem_ball.mpr ((max_le
      (Icc.abs_sub_addNSMul_le _ hδ.1.le a hx.1)
      (Icc.abs_sub_addNSMul_le _ hδ.1.le b hx.2)).trans_lt hδ.2)
  -- Refining the uniform mesh by the prescribed times keeps every cell inside an old cell.
  obtain ⟨m', t', ht'0, hmono', htail', hvert, hT', hcell⟩ :=
    unitInterval.exists_monotone_refinement t ht0 (fun n hn => Subtype.ext (hm n hn)) T
  refine ⟨m', t', ht'0, hmono', htail', fun n => ?_, hT', fun a b => ?_⟩
  · rcases hvert n with ⟨c, hc⟩ | hc
    · exact hc ▸ havoid c
    · exact hT _ hc
  · obtain ⟨c, hc₁, hc₂⟩ := hcell a
    obtain ⟨d, hd₁, hd₂⟩ := hcell b
    obtain ⟨j, hj⟩ := huniform c d
    exact ⟨j, hj.mono_left (prod_mono (Icc_subset_Icc hc₁ hc₂) (Icc_subset_Icc hd₁ hd₂))⟩

/-- A square admits a grid with a positive margin for perturbing its vertices. The mesh contains
the prescribed times and avoids the countable forbidden set. Each patch is sent into a ball of
radius `ε`, and the concentric ball of radius `2 * ε` lies in one member of the cover. -/
theorem exists_grid_subdivision_ball {V : Type*} {ι : Sort*} [PseudoMetricSpace V]
    (f : C(I × I, V)) (U : ι → Set V) (hU : ∀ x, ∃ j, U j ∈ 𝓝 (f x))
    (S : Set ℝ) (hS : S.Countable) (h0 : 0 ∉ S) (h1 : 1 ∉ S)
    (T : Finset I) (hT : ∀ τ ∈ T, (τ : ℝ) ∉ S) :
    ∃ (n : ℕ) (t : ℕ → I), 0 < n ∧ t 0 = 0 ∧ Monotone t ∧ t n = 1 ∧
      (∀ a, (t a : ℝ) ∉ S) ∧ (∀ τ ∈ T, ∃ a ≤ n, t a = τ) ∧
      ∃ ε > 0, ∀ a b : Fin n, ∃ x j,
        MapsTo f (Icc (t a) (t (a + 1)) ×ˢ Icc (t b) (t (b + 1))) (Metric.ball x ε) ∧
        Metric.ball x (2 * ε) ⊆ U j := by
  obtain ⟨δ, hδ, hball⟩ := TauCeti.lebesgue_number_lemma_of_metric_of_mem_nhds
    (isCompact_range f.continuous) (by rintro _ ⟨x, rfl⟩; exact hU x)
  obtain ⟨m, t, ht0, hmono, htail, havoid, hT', hgrid⟩ := f.exists_grid_subdivision_avoiding
    (fun x => Metric.ball (f x) (δ / 2))
    (fun x => ⟨x, Metric.ball_mem_nhds _ (half_pos hδ)⟩) S hS h0 h1 T hT
  refine ⟨m + 1, t, by omega, ht0, hmono, htail _ (by omega), havoid, ?_,
    δ / 2, half_pos hδ, fun a b => ?_⟩
  · intro τ hτ
    obtain ⟨a, ha⟩ := hT' τ hτ
    refine ⟨min a m, by omega, ?_⟩
    rcases le_total a m with h | h
    · simpa only [min_eq_left h] using ha
    · rw [min_eq_right h, htail _ le_rfl, ← htail a h, ha]
  · obtain ⟨x, hx⟩ := hgrid a b
    obtain ⟨j, hj⟩ := hball (f x) (mem_range_self x)
    have hδeq : 2 * (δ / 2) = δ := by ring
    exact ⟨f x, j, hx, hδeq.symm ▸ hj⟩

end ContinuousMap
