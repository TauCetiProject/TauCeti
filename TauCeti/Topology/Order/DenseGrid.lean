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

/-!
# Grids which become dense in an ordered interval

On a linear order there may be no mesh with which to measure how fine a grid is, and consecutive
points `a ⋖ b` cannot be separated by refining a grid. The grids of this file are fine in the sense
of the order: a family of grids in `[S, T]` *becomes dense* along a filter if every nonempty open
interval with endpoints in `[S, T]` eventually contains a grid point. The grids of equal steps in an
interval of `ℝ` become dense as the step tends to zero. On every separable order there is a sequence
of grids which becomes dense, and even such that each of these open intervals contains a point which
belongs to all but finitely many grids (`TauCeti.exists_seq_monotone_grid_mem_Ioo`).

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

variable {ι κ E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]

/-- If `a < c`, some point of `[a, c)` is an upper bound of a neighborhood of `a`. -/
private theorem exists_mem_Ico_eventually_le_nhds {a c : ι} (hac : a < c) :
    ∃ d ∈ Ico a c, ∀ᶠ x in 𝓝 a, x ≤ d := by
  by_cases h : a ⋖ c
  · exact ⟨a, left_mem_Ico.2 hac, (eventually_lt_nhds hac).mono fun _ ↦ h.le_of_lt⟩
  · obtain ⟨d, had, hdc⟩ := (not_covBy_iff hac).1 h
    exact ⟨d, ⟨had.le, hdc⟩, eventually_le_nhds had⟩

/-- If `c < b`, some point of `(c, b]` is a lower bound of a neighborhood of `b`. -/
private theorem exists_mem_Ioc_eventually_ge_nhds {b c : ι} (hcb : c < b) :
    ∃ d ∈ Ioc c b, ∀ᶠ x in 𝓝 b, d ≤ x := by
  obtain ⟨d, ⟨hbd, hdc⟩, hd⟩ := exists_mem_Ico_eventually_le_nhds (ι := ιᵒᵈ) hcb.dual
  exact ⟨d.ofDual, ⟨hdc, hbd⟩, hd⟩

variable [CompactIccSpace ι] [PseudoMetricSpace E] {f : ι → E} {S T : ι} {l : Filter κ}
  {n : κ → ℕ} {u : κ → ℕ → ι}

/-- Let `f` be continuous on `[S, T]`, with equal values at the ends of every gap `a ⋖ b` of
`[S, T]`. Along grids of `[S, T]` which become dense, all the increments of `f` are eventually
smaller than any `ε > 0`. -/
theorem ContinuousOn.eventually_forall_dist_lt_of_grid (hf : ContinuousOn f (Icc S T))
    (hgap : ∀ a ∈ Icc S T, ∀ b ∈ Icc S T, a ⋖ b → f a = f b)
    (hu : ∀ k, MonotoneOn (u k) (Iic (n k))) (hmem : ∀ k, ∀ i ≤ n k, u k i ∈ Icc S T)
    (hdense : ∀ a ∈ Icc S T, ∀ b ∈ Icc S T, (Ioo a b).Nonempty →
      ∀ᶠ k in l, ∃ i ≤ n k, u k i ∈ Ioo a b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l, ∀ i < n k, dist (f (u k (i + 1))) (f (u k i)) < ε := by
  by_contra hcon
  let B : Set κ := {k | ∃ i < n k, ε ≤ dist (f (u k (i + 1))) (f (u k i))}
  have hB : ∃ᶠ k in l, k ∈ B := by simpa [B, not_eventually] using hcon
  -- Large increments occur on cells whose endpoints converge along an ultrafilter.
  have := frequently_mem_iff_neBot.1 hB
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (l ⊓ 𝓟 B)
  obtain ⟨hUl, hUB⟩ := le_inf_iff.1 hU
  obtain ⟨i, hi⟩ := Eventually.choice (l := (U : Filter κ)) (le_principal_iff.1 hUB)
  have hmemL : ∀ᶠ k in U, u k (i k) ∈ Icc S T := hi.mono fun k h ↦ hmem _ _ h.1.le
  have hmemR : ∀ᶠ k in U, u k (i k + 1) ∈ Icc S T := hi.mono fun k h ↦ hmem _ _ h.1
  obtain ⟨a, ha, hla⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map fun k ↦ u k (i k)) hmemL
  obtain ⟨b, hb, hlb⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map fun k ↦ u k (i k + 1)) hmemR
  replace hla : Tendsto (fun k ↦ u k (i k)) U (𝓝 a) := hla
  replace hlb : Tendsto (fun k ↦ u k (i k + 1)) U (𝓝 b) := hlb
  have hle : a ≤ b := le_of_tendsto_of_tendsto hla hlb <| hi.mono fun k h ↦
    hu k h.1.le h.1 (Nat.le_succ _)
  have hfab : ε ≤ dist (f b) (f a) := ge_of_tendsto
    (((hf b hb).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlb, hmemR⟩)).dist
      ((hf a ha).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hla, hmemL⟩))) (hi.mono fun k h ↦ h.2)
  suffices f a = f b by simp [this, hε.not_ge] at hfab
  obtain rfl | hlt := hle.eq_or_lt
  · rfl
  refine hgap a ha b hb ⟨hlt, fun c hac hcb ↦ ?_⟩
  -- A point of the grid strictly between `a'` and `b'` would split the cell.
  obtain ⟨a', ⟨haa', ha'c⟩, ha'⟩ := exists_mem_Ico_eventually_le_nhds hac
  obtain ⟨b', ⟨hcb', hb'b⟩, hb'⟩ := exists_mem_Ioc_eventually_ge_nhds hcb
  have hgrid := (hdense a' ⟨ha.1.trans haa', (ha'c.trans hcb).le.trans hb.2⟩ b'
    ⟨ha.1.trans (hac.trans hcb').le, hb'b.trans hb.2⟩ ⟨c, ha'c, hcb'⟩).filter_mono hUl
  obtain ⟨k, ⟨j, hj, hja, hjb⟩, hk, hka, hkb⟩ :=
    (hgrid.and (hi.and ((hla.eventually ha').and (hlb.eventually hb')))).exists
  have h₁ : i k < j := (hu k).reflect_lt hk.1.le hj (hka.trans_lt hja)
  have h₂ : j < i k + 1 := (hu k).reflect_lt hj hk.1 (hjb.trans_le hkb)
  omega
