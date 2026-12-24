/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact

/-!
# Uniform closeness of monotone functions to a continuous function

A monotone real function on a compact linear order which is close to a continuous function `g` at
finitely many suitable points is close to `g` everywhere, and the points can be chosen from `g`
alone (`Continuous.exists_finset_forall_monotone_abs_sub_le`). This is the argument of Pólya's
theorem, that pointwise convergence of monotone functions to a continuous function is uniform. The
finite set of points makes it usable for random functions, where closeness at each point only holds
with high probability. For distribution functions, `TauCeti.Probability.Cdf.Polya` runs the same
argument on a grid of quantiles.

## References

* G. Pólya, *Über den zentralen Grenzwertsatz der Wahrscheinlichkeitsrechnung und das
  Momentenproblem*, Math. Z. 8 (1920), 171–181.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Lemma 2.11.
-/

public section

open Set Topology

/-- **Pólya's argument.** Let `g` be a continuous real function on a compact linear order and
`ε > 0`. There is a finite set `s` such that every monotone function `f` which is within `δ` of `g`
at the points of `s` is within `δ + ε` of `g` everywhere. -/
theorem Continuous.exists_finset_forall_monotone_abs_sub_le {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [CompactSpace α] {g : α → ℝ} (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset α, ∀ (f : α → ℝ) (δ : ℝ), Monotone f → (∀ t ∈ s, |f t - g t| ≤ δ) →
      ∀ t, |f t - g t| ≤ δ + ε := by
  classical
  -- Every point has a neighbourhood `[u, v]` on which `g` oscillates little; `s` consists of the
  -- endpoints of finitely many of these which cover the space.
  have hloc (t : α) : ∃ u v : α, Icc u v ∈ 𝓝 t ∧ ∀ x ∈ Icc u v, |g x - g t| < ε / 2 := by
    obtain ⟨u, v, -, hmem, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
      (hg.continuousAt.eventually (Metric.ball_mem_nhds (g t) (half_pos hε)))
    exact ⟨u, v, hmem, fun x hx ↦ by simpa [Real.dist_eq] using hsub hx⟩
  choose u v hmem hosc using hloc
  obtain ⟨F, hF⟩ := CompactSpace.elim_nhds_subcover _ hmem
  refine ⟨F.image u ∪ F.image v, fun f δ hf hs x ↦ ?_⟩
  obtain ⟨t, ht, hx⟩ := mem_iUnion₂.1 (hF.ge (mem_univ x))
  have hu := abs_le.1 (hs (u t) (by grind))
  have hv := abs_le.1 (hs (v t) (by grind))
  have hgx := abs_lt.1 (hosc t x hx)
  have hgu := abs_lt.1 (hosc t (u t) (left_mem_Icc.2 (hx.1.trans hx.2)))
  have hgv := abs_lt.1 (hosc t (v t) (right_mem_Icc.2 (hx.1.trans hx.2)))
  exact abs_le.2 ⟨by linarith [hf hx.1], by linarith [hf hx.2]⟩
