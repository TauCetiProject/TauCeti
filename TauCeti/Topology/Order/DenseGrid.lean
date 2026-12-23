/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Compact
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Sequences

/-!
# Grids which become dense in an ordered interval

On a linear order there may be no mesh with which to measure how fine a grid is, and consecutive
points `a ⋖ b` cannot be separated by refining a grid. The grids of this file are fine in the sense
of the order: a sequence of grids in `[S, T]` *becomes dense* if every nonempty open interval with
endpoints in `[S, T]` contains a point which belongs to all but finitely many grids. Such sequences
exist on every separable order (`TauCeti.exists_seq_monotone_grid_mem_Ioo`).

Let `f` be continuous on `[S, T]`, with `f a = f b` whenever `a ⋖ b`. A càdlàg function satisfies
this exactly when it has no jumps, where the jump at a time with an immediate predecessor is the
increment from this predecessor. The second condition is empty on a densely ordered set such as
`ℝ` or `ℝ≥0`; on `ℕ` it says that `f` is constant on `[S, T]`. Along grids which become dense, the
largest increment of `f` tends to zero (`ContinuousOn.eventually_forall_dist_lt_of_grid`).

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and
  CRC Press, 1992, Chapter VI.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι]

/-- In a separable order, there is a sequence of finite grids `S = u k 0 ≤ ⋯ ≤ u k (k + 1) = T`
such that every nonempty open interval with endpoints in `[S, T]` contains a point which belongs to
`u k` for all large `k`. -/
theorem exists_seq_monotone_grid_mem_Ioo [OrderClosedTopology ι]
    [TopologicalSpace.SeparableSpace ι] {S T : ι} (hST : S ≤ T) :
    ∃ u : ℕ → ℕ → ι, (∀ k, Monotone (u k)) ∧ (∀ k, u k 0 = S) ∧ (∀ k, u k (k + 1) = T) ∧
      (∀ k i, u k i ∈ Icc S T) ∧
      ∀ a ∈ Icc S T, ∀ b ∈ Icc S T, (Ioo a b).Nonempty →
        ∃ d ∈ Ioo a b, ∀ᶠ k in atTop, ∃ i ≤ k + 1, u k i = d := by
  have : Nonempty ι := ⟨S⟩
  let d := TopologicalSpace.denseSeq ι
  -- The `k`-th grid sorts `S`, `T` and the projections to `[S, T]` of `d 0, …, d (k - 1)`.
  let p (k : ℕ) : Fin (k + 2) → ι := Fin.cons S (Fin.cons T fun j : Fin k ↦ max S (min T (d j)))
  have hp (k : ℕ) (i : Fin (k + 2)) : p k i ∈ Icc S T := by
    refine Fin.cases (left_mem_Icc.2 hST) (fun i ↦ ?_) i
    exact Fin.cases (right_mem_Icc.2 hST) (fun j ↦ by simp [p, hST]) i
  let u (k i : ℕ) : ι := p k (Tuple.sort (p k) ⟨min i (k + 1), by omega⟩)
  have hmono (k : ℕ) : Monotone (u k) := fun i j hij ↦
    Tuple.monotone_sort (p k) (Fin.mk_le_mk.2 (min_le_min_right _ hij))
  have hmem (k i : ℕ) : u k i ∈ Icc S T := hp k _
  -- Every value of `p k` is a grid point.
  have hsurj (k : ℕ) (j : Fin (k + 2)) : ∃ i ≤ k + 1, u k i = p k j := by
    refine ⟨((Tuple.sort (p k)).symm j).val, by omega, ?_⟩
    have : (⟨min ((Tuple.sort (p k)).symm j).val (k + 1), by omega⟩ : Fin (k + 2)) =
        (Tuple.sort (p k)).symm j := Fin.ext (min_eq_left (by omega))
    simp only [u, this, Equiv.apply_symm_apply]
  refine ⟨u, hmono, fun k ↦ ?_, fun k ↦ ?_, hmem, fun a ha b hb hab ↦ ?_⟩
  · obtain ⟨i, -, hi⟩ := hsurj k 0
    exact le_antisymm ((hmono k (Nat.zero_le i)).trans_eq hi) (hmem k 0).1
  · obtain ⟨i, hik, hi⟩ := hsurj k 1
    exact le_antisymm (hmem k _).2 (hi.symm.trans_le (hmono k hik))
  · obtain ⟨m, hx⟩ :=
      (TopologicalSpace.denseRange_denseSeq ι).exists_mem_open isOpen_Ioo hab
    refine ⟨d m, hx, ?_⟩
    filter_upwards [eventually_gt_atTop m] with k hk
    obtain ⟨i, hik, hi⟩ := hsurj k (Fin.succ (Fin.succ ⟨m, hk⟩))
    refine ⟨i, hik, hi.trans ?_⟩
    simp only [p, Fin.cons_succ]
    rw [min_eq_right (hx.2.le.trans hb.2), max_eq_right (ha.1.trans hx.1.le)]

end TauCeti

variable {ι E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [CompactIccSpace ι] [FirstCountableTopology ι] [PseudoMetricSpace E]
  {f : ι → E} {S T : ι} {n : ℕ → ℕ} {u : ℕ → ℕ → ι}

/-- Let `f` be continuous on `[S, T]`, with equal values at the ends of every gap `a ⋖ b` of
`[S, T]`. Along a sequence of grids of `[S, T]` which becomes dense, all the increments of `f` are
eventually smaller than any `ε > 0`. -/
theorem ContinuousOn.eventually_forall_dist_lt_of_grid (hf : ContinuousOn f (Icc S T))
    (hgap : ∀ a ∈ Icc S T, ∀ b ∈ Icc S T, a ⋖ b → f a = f b)
    (hu : ∀ k, MonotoneOn (u k) (Iic (n k))) (hmem : ∀ k, ∀ i ≤ n k, u k i ∈ Icc S T)
    (hdense : ∀ a ∈ Icc S T, ∀ b ∈ Icc S T, (Ioo a b).Nonempty →
      ∃ d ∈ Ioo a b, ∀ᶠ k in atTop, ∃ i ≤ n k, u k i = d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ i < n k, dist (f (u k (i + 1))) (f (u k i)) < ε := by
  by_contra hcon
  simp only [not_eventually, not_forall, not_lt] at hcon
  -- Otherwise large increments occur on cells whose endpoints converge along a subsequence.
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hcon
  choose i hi hdist using hbad
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, ψ, hψ, hlim⟩ :=
    IsCompact.tendsto_subseq
      ((isCompact_Icc (a := S) (b := T)).prod (isCompact_Icc (a := S) (b := T)))
      (x := fun k ↦ (u (φ k) (i k), u (φ k) (i k + 1)))
      fun k ↦ ⟨hmem _ _ (hi k).le, hmem _ _ (hi k)⟩
  rw [nhds_prod_eq, tendsto_prod_iff'] at hlim
  obtain ⟨hla, hlb⟩ := hlim
  have hle : a ≤ b := le_of_tendsto_of_tendsto' hla hlb fun k ↦
    hu _ (hi _).le (hi _) (Nat.le_succ _)
  have hfa := (hf a ha).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hla, Eventually.of_forall fun k ↦ hmem _ _ (hi _).le⟩)
  have hfb := (hf b hb).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hlb, Eventually.of_forall fun k ↦ hmem _ _ (hi _)⟩)
  have hfab : ε ≤ dist (f b) (f a) :=
    ge_of_tendsto' (hfb.dist hfa) fun k ↦ hdist (ψ k)
  suffices f a = f b by simp [this, hε.not_ge] at hfab
  obtain rfl | hlt := hle.eq_or_lt
  · rfl
  refine hgap a ha b hb ⟨hlt, fun c hac hcb ↦ ?_⟩
  -- A point of the grid strictly between `a` and `b` would split the cell.
  obtain ⟨d, ⟨had, hdb⟩, hd⟩ := hdense a ha b hb ⟨c, hac, hcb⟩
  obtain ⟨k, ⟨j, hj, rfl⟩, hka, hkb⟩ := (((hφ.comp hψ).tendsto_atTop.eventually hd).and
    ((hla.eventually (eventually_lt_nhds had)).and
      (hlb.eventually (eventually_gt_nhds hdb)))).exists
  have h₁ : i (ψ k) < j := (hu _).reflect_lt (hi _).le hj hka
  have h₂ : j < i (ψ k) + 1 := (hu _).reflect_lt hj (hi _) hkb
  omega
