/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.Basic

import TauCeti.Algebra.BigOperators.Finset.List

/-!
# Weights on the vertices of a graph-directed system

Let `G : TauCeti.GraphIFS V ι X` be a graph-directed system with finitely many edges, `s` a real
number and `h` a family of weights on the vertices. This file compares the weight `h v` with the sum
`∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e)` over the edges leaving `v`.

* If the weights are positive, the sum is at most `h v` for every `v`, and every vertex is the
  source of an edge, then `s` is nonnegative (`TauCeti.GraphIFS.nonneg_of_sum_ratio_rpow_mul_le`).
* If the sum is at least `h v` for every `v`, then the weight of a vertex splits along the walks
  from it: if every walk of a fixed length from `v` begins with a list in a finite set `T`, then
  `h v` is at most the largest weight times the sum of the `s`-th powers of the ratios of the lists
  in `T` (`TauCeti.GraphIFS.le_mul_sum_wordRatio_rpow`).

These inequalities are used in the upper and lower bounds for the Hausdorff measure of the sets of
an attractor.
-/

public section

open Function
open scoped NNReal

namespace TauCeti.GraphIFS

variable {V ι X : Type*} [DecidableEq V] [Fintype ι] [MetricSpace X] {G : GraphIFS V ι X} {s : ℝ}
  {h : V → ℝ≥0}

/-- If positive weights `h` on the vertices satisfy
`∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e) ≤ h v` for every vertex `v`, and every vertex is
the source of an edge, then `s` is nonnegative. -/
theorem nonneg_of_sum_ratio_rpow_mul_le [Nonempty V] (hsrc : Surjective G.src)
    (hpos : ∀ v, 0 < h v)
    (hs : ∀ v, ∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e) ≤ h v) : 0 ≤ s := by
  -- Consider an edge leaving a vertex of least weight.
  have := Finite.of_surjective G.src hsrc
  obtain ⟨v, hv⟩ := Finite.exists_min h
  obtain ⟨e, rfl⟩ := hsrc v
  have hle : G.ratio e ^ s * h (G.tgt e) ≤ h (G.tgt e) :=
    (Finset.single_le_sum (f := fun e ↦ G.ratio e ^ s * h (G.tgt e)) (fun _ _ ↦ zero_le)
      (by simp)).trans ((hs _).trans (hv _))
  by_contra! hneg
  exact hle.not_gt (lt_mul_of_one_lt_left (hpos _)
    (NNReal.one_lt_rpow_of_pos_of_lt_one_of_neg (G.ratio_pos e) (G.ratio_lt_one e) hneg))

/-- **Splitting a weight along walks.** Let the weights `h` on the vertices be at most `H` and
satisfy `h v ≤ ∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e)` for every vertex `v`. If every walk
of length `n` from `v` begins with a list in the finite set `T`, then `h v` is at most `H` times the
sum of the `s`-th powers of the ratios of the lists in `T`. -/
theorem le_mul_sum_wordRatio_rpow {H : ℝ≥0} (hH : ∀ v, h v ≤ H)
    (hs : ∀ v, h v ≤ ∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e)) {n : ℕ} {v : V}
    {T : Finset (List ι)}
    (hT : ∀ w σ, G.IsWalk v w σ → σ.length = n → ∃ τ ∈ T, τ <+: σ) :
    h v ≤ H * ∑ τ ∈ T, G.wordRatio τ ^ s := by
  classical
  have hnil_mem {v : V} {T : Finset (List ι)} (hT : [] ∈ T) :
      h v ≤ H * ∑ τ ∈ T, G.wordRatio τ ^ s :=
    calc h v ≤ H * G.wordRatio [] ^ s := by simpa using hH v
      _ ≤ H * ∑ τ ∈ T, G.wordRatio τ ^ s := by
        gcongr
        exact Finset.single_le_sum (f := fun τ ↦ G.wordRatio τ ^ s) (fun _ _ ↦ zero_le) hT
  induction n generalizing v T with
  | zero =>
    obtain ⟨τ, hτ, hτn⟩ := hT v [] (.nil v) rfl
    obtain rfl := List.prefix_nil.1 hτn
    exact hnil_mem hτ
  | succ n ih =>
    by_cases hnil : [] ∈ T
    · exact hnil_mem hnil
    -- `S e` is the set of the lists `σ` with `e :: σ ∈ T`.
    let S (e : ι) : Finset (List ι) := T.preimage (e :: ·) List.cons_injective.injOn
    have hS (e : ι) (he : e ∈ G.outEdges v) : h (G.tgt e) ≤ H * ∑ σ ∈ S e, G.wordRatio σ ^ s := by
      refine ih fun w σ hσ hn ↦ ?_
      obtain ⟨τ, hτ, hτσ⟩ := hT w (e :: σ)
        (MultiDigraph.isWalk_cons.2 ⟨(G.mem_outEdges).1 he, hσ⟩) (by simp [hn])
      obtain rfl | ⟨τ, rfl, _⟩ := List.prefix_cons_iff.1 hτσ
      · exact absurd hτ hnil
      · exact ⟨τ, Finset.mem_preimage.2 hτ, (List.cons_prefix_cons.1 hτσ).2⟩
    calc h v ≤ ∑ e ∈ G.outEdges v, G.ratio e ^ s * h (G.tgt e) := hs v
      _ ≤ ∑ e ∈ G.outEdges v, G.ratio e ^ s * (H * ∑ σ ∈ S e, G.wordRatio σ ^ s) := by
        gcongr with e he
        exact hS e he
      _ ≤ ∑ e, G.ratio e ^ s * (H * ∑ σ ∈ S e, G.wordRatio σ ^ s) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = H * ∑ τ ∈ T, G.wordRatio τ ^ s := by
        rw [sum_eq_sum_sum_preimage_cons hnil]
        simp only [S, Finset.mul_sum, IFS.wordRatio_cons, NNReal.mul_rpow, mul_left_comm]

end TauCeti.GraphIFS
