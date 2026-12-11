/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Push
import Mathlib.Topology.Sequences

/-!
# Cluster points of real sequences with vanishing increments

The cluster points of a real sequence `u` along `atTop` lie between its lower and upper limits,
taken in `EReal`, and the finite lower and upper limits are themselves cluster points. When the
increments `u (n + 1) - u n` tend to `0`, every real number in between is a cluster point too: the
sequence cannot pass from below `c` to above `c` without landing near `c`. So the set of real
cluster points of such a sequence is the whole interval between its lower and upper limits.

For instance, in the law of the iterated logarithm the normalised partial sums of independent,
identically distributed square-integrable variables have increments tending to `0` almost surely,
so their cluster set is the full interval between their lower and upper limits.

## Main results

* `TauCeti.exists_strictMono_le_or_le_neg_of_not_tendsto_zero`: a real sequence failing to
  tend to zero has a subsequence bounded away from zero on one side.

* `TauCeti.mapClusterPt_atTop_of_frequently_le_of_frequently_ge`: a real sequence with vanishing
  increments that is frequently at most `c` and frequently at least `c` clusters at `c`.
* `TauCeti.mapClusterPt_atTop_iff_of_tendsto_sub`: for a real sequence with vanishing increments,
  `c` is a cluster point if and only if it lies between the lower and upper limits in `EReal`.
-/

public section

open Filter Topology

namespace TauCeti

/-- **A sequence with vanishing increments clusters at every value it crosses infinitely often.**
If the increments of a real sequence `u` tend to `0`, and `u n ≤ c` and `c ≤ u n` each hold for
infinitely many `n`, then `c` is a cluster point of `u`. -/
theorem mapClusterPt_atTop_of_frequently_le_of_frequently_ge {u : ℕ → ℝ} {c : ℝ}
    (hu : Tendsto (fun n ↦ u (n + 1) - u n) atTop (𝓝 0))
    (hle : ∃ᶠ n in atTop, u n ≤ c) (hge : ∃ᶠ n in atTop, c ≤ u n) :
    MapClusterPt c atTop u := by
  rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
  intro ε hε
  rw [frequently_atTop]
  intro N
  obtain ⟨M, hM⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hu ε hε)
  obtain ⟨n, hn, hun⟩ := frequently_atTop.1 hle (max N M)
  obtain ⟨m, hm, hum⟩ := frequently_atTop.1 hge n
  -- Between an index `n` with `u n ≤ c` and a later index `m` with `c ≤ u m`, the first index
  -- with `c ≤ u k` is within one increment of `c`.
  have key : ∀ m, n ≤ m → c ≤ u m → ∃ k ≥ N, u k ∈ Metric.ball c ε := by
    intro m hm hum
    induction m, hm using Nat.le_induction with
    | base => exact ⟨n, le_of_max_le_left hn, by simp [le_antisymm hun hum, hε]⟩
    | succ m hnm ih =>
      by_cases hcm : c ≤ u m
      · exact ih hcm
      · refine ⟨m + 1, (le_of_max_le_left hn).trans (hnm.trans m.le_succ), ?_⟩
        have hstep := hM m ((le_of_max_le_right hn).trans hnm)
        rw [Real.dist_eq, sub_zero, abs_lt] at hstep
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
  exact key m hm hum

/-- **The cluster points of a sequence with vanishing increments form an interval.** If the
increments of a real sequence `u` tend to `0`, then `c` is a cluster point of `u` along `atTop` if
and only if `c` lies between the lower and upper limits of `u`, taken in `EReal`. -/
theorem mapClusterPt_atTop_iff_of_tendsto_sub {u : ℕ → ℝ}
    (hu : Tendsto (fun n ↦ u (n + 1) - u n) atTop (𝓝 0)) {c : ℝ} :
    MapClusterPt c atTop u ↔
      liminf (fun n ↦ (u n : EReal)) atTop ≤ c ∧
        (c : EReal) ≤ limsup (fun n ↦ (u n : EReal)) atTop := by
  have hcoe {d : ℝ} : MapClusterPt d atTop u ↔
      MapClusterPt (d : EReal) atTop (fun n ↦ (u n : EReal)) := by
    rw [← Function.comp_def, mapClusterPt_comp, EReal.isEmbedding_coe.isInducing.mapClusterPt_iff,
      mapClusterPt_def]
  refine ⟨fun h ↦ ⟨(hcoe.1 h).liminf_le, (hcoe.1 h).le_limsup⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  rcases hhi.lt_or_eq with hhi | hhi
  · rcases hlo.lt_or_eq with hlo | hlo
    · refine mapClusterPt_atTop_of_frequently_le_of_frequently_ge hu ?_ ?_
      · exact (frequently_lt_of_liminf_lt (by isBoundedDefault) hlo).mono fun n hn ↦
          (EReal.coe_lt_coe_iff.1 hn).le
      · exact (frequently_lt_of_lt_limsup (by isBoundedDefault) hhi).mono fun n hn ↦
          (EReal.coe_lt_coe_iff.1 hn).le
    · exact hcoe.2 (hlo ▸ MapClusterPt.liminf)
  · exact hcoe.2 (hhi ▸ MapClusterPt.limsup)

end TauCeti

/-- A real sequence that fails to tend to zero has a subsequence bounded away from zero
on one side. -/
theorem TauCeti.exists_strictMono_le_or_le_neg_of_not_tendsto_zero {a : ℕ → ℝ}
    (h : ¬Tendsto a atTop (𝓝 0)) :
    ∃ ε > 0, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∀ k, ε ≤ a (σ k)) ∨ (∀ k, a (σ k) ≤ -ε)) := by
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨ε, hε, hfreq⟩ := h
  have hfr : ∃ᶠ n in atTop, ε ≤ a n ∨ a n ≤ -ε := by
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, hdist⟩ := hfreq N
    rw [Real.dist_eq, sub_zero] at hdist
    exact ⟨n, hn, (le_abs'.1 hdist).symm⟩
  rcases frequently_or_distrib.1 hfr with h | h
  · obtain ⟨σ, hσ, hσ'⟩ := extraction_of_frequently_atTop h
    exact ⟨ε, hε, σ, hσ, Or.inl hσ'⟩
  · obtain ⟨σ, hσ, hσ'⟩ := extraction_of_frequently_atTop h
    exact ⟨ε, hε, σ, hσ, Or.inr hσ'⟩
