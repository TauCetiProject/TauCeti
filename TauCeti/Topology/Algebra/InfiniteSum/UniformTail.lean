/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.UniformSpace.Dini

/-!
# Series with uniformly small tails

Dini's theorem for series: a pointwise convergent series of nonnegative continuous functions with
a continuous sum converges in `C(D, ℝ)`, so uniformly on a compact space. Hence, if the diagonal
series `∑ n, ‖c n x‖ ^ 2` on a compact space has a continuous sum, the off-diagonal series
`∑ n, ‖c n x‖ * ‖c n y‖` has uniformly small tails, since `2 a b ≤ a ^ 2 + b ^ 2`. Uniformly small
tails make a pointwise convergent series uniformly convergent.

## Main results

* `ContinuousMap.hasSum_of_nonneg_of_forall_hasSum`: Dini's theorem for series.
* `TauCeti.exists_forall_tail_sum_norm_mul_norm_lt_of_hasSum_norm_sq`: uniformly small absolute
  tails from a continuous diagonal.
* `TauCeti.hasSumUniformlyOn_of_forall_exists_tail_norm_sum_lt`: uniform convergence from uniformly
  small tails.

## References

The second result is adapted from B. Braams, `lean-CKMA`
(<https://github.com/bjbraams/lean-CKMA>), `CKMA/Analysis/IntegralEquation/Mercer.lean`.
-/

public section

open Filter Topology

/-- **Dini's theorem for series**: a family of nonnegative continuous functions with a pointwise
sum that is continuous has this sum in `C(D, ℝ)`, with the compact-open topology. On a compact
space the convergence is thus uniform. -/
theorem ContinuousMap.hasSum_of_nonneg_of_forall_hasSum {ι D : Type*} [TopologicalSpace D]
    {q : ι → C(D, ℝ)} {f : C(D, ℝ)} (hq : ∀ i x, 0 ≤ q i x)
    (h : ∀ x, HasSum (fun i ↦ q i x) (f x)) : HasSum q f := by
  refine ContinuousMap.tendsto_of_monotone_of_pointwise (fun s t hst ↦ ?_) fun x ↦ ?_
  · rw [ContinuousMap.le_def]
    intro x
    simp only [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg hst fun i _ _ ↦ hq i x
  · simpa only [FunLike.coe_sum, Finset.sum_apply, HasSum, SummationFilter.unconditional_filter]
      using h x

namespace TauCeti

/-- **Uniform absolute tails from a continuous diagonal.** Let `c n` be continuous functions on a
compact space with `∑ n, ‖c n x‖ ^ 2 = d x` for a continuous `d`. Then for every `ε > 0` there is
an `N` such that `∑ n ∈ s, ‖c n x‖ * ‖c n y‖ < ε` for all `x`, `y` and every finite set `s` of
indices `≥ N`. -/
theorem exists_forall_tail_sum_norm_mul_norm_lt_of_hasSum_norm_sq {D E : Type*}
    [TopologicalSpace D] [CompactSpace D] [SeminormedAddCommGroup E] {c : ℕ → D → E}
    (hc : ∀ n, Continuous (c n)) {d : D → ℝ} (hd : Continuous d)
    (hdiag : ∀ x, HasSum (fun n ↦ ‖c n x‖ ^ 2) (d x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s : Finset ℕ, (∀ n ∈ s, N ≤ n) → ∀ x y, ∑ n ∈ s, ‖c n x‖ * ‖c n y‖ < ε := by
  let q (n : ℕ) : C(D, ℝ) := ⟨fun x ↦ ‖c n x‖ ^ 2, (hc n).norm.pow 2⟩
  have hq : HasSum q ⟨d, hd⟩ :=
    ContinuousMap.hasSum_of_nonneg_of_forall_hasSum (fun _ _ ↦ sq_nonneg _) hdiag
  obtain ⟨t, ht⟩ := hq.summable.vanishing (Metric.ball_mem_nhds 0 hε)
  obtain ⟨N, hN⟩ := t.exists_nat_subset_range
  refine ⟨N, fun s hs x y ↦ ?_⟩
  have hst : Disjoint s t := Finset.disjoint_left.2 fun n hn hn' ↦
    (hs n hn).not_gt (Finset.mem_range.1 (hN hn'))
  have hlt (z : D) : ∑ n ∈ s, ‖c n z‖ ^ 2 < ε := by
    have h := (ContinuousMap.norm_coe_le_norm (∑ n ∈ s, q n) z).trans_lt
      (mem_ball_zero_iff.1 (ht s hst))
    simp only [FunLike.coe_sum, Finset.sum_apply] at h
    exact (le_abs_self _).trans_lt h
  calc ∑ n ∈ s, ‖c n x‖ * ‖c n y‖ ≤ ∑ n ∈ s, (‖c n x‖ ^ 2 + ‖c n y‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun n _ ↦ by linarith [two_mul_le_add_sq ‖c n x‖ ‖c n y‖]
    _ = (∑ n ∈ s, ‖c n x‖ ^ 2 + ∑ n ∈ s, ‖c n y‖ ^ 2) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ < ε := by linarith [hlt x, hlt y]

/-- A pointwise convergent series converges uniformly on `s` if every finite sum outside
a sufficiently large finite set has uniformly small norm on `s`. -/
theorem hasSumUniformlyOn_of_forall_exists_tail_norm_sum_lt {ι D E : Type*}
    [SeminormedAddCommGroup E] {f : ι → D → E} {g : D → E} {s : Set D}
    (hfg : ∀ x ∈ s, HasSum (fun n ↦ f n x) (g x))
    (htail : ∀ ε > 0, ∃ u : Finset ι, ∀ t : Finset ι, Disjoint t u → ∀ x ∈ s,
      ‖∑ n ∈ t, f n x‖ < ε) :
    HasSumUniformlyOn f g s := by
  classical
  rw [hasSumUniformlyOn_iff_tendstoUniformlyOn]
  refine UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto ?_ hfg
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨u₀, hu₀⟩ := htail (ε / 2) (half_pos hε)
  have hdist {t : Finset ι} (ht : u₀ ⊆ t) {x : D} (hx : x ∈ s) :
      dist (∑ n ∈ t, f n x) (∑ n ∈ u₀, f n x) < ε / 2 := by
    rw [dist_eq_norm, ← Finset.sum_sdiff ht, add_sub_cancel_right]
    exact hu₀ _ Finset.sdiff_disjoint x hx
  refine ⟨u₀, fun t ht u hu x hx ↦ ?_⟩
  calc _ ≤ _ := dist_triangle_right _ _ (∑ n ∈ u₀, f n x)
    _ < ε / 2 + ε / 2 := add_lt_add (hdist ht hx) (hdist hu hx)
    _ = ε := add_halves ε

end TauCeti
