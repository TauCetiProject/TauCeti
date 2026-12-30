/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Count
public import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.Data.Nat.Count
import TauCeti.Data.Set.FiniteExhaustion

/-!
# Finite grids approximating points from the right

In a second-countable linear order `ι` with the order topology, there are finite sets
`D 0 ⊆ D 1 ⊆ …` in `Set.Iic T`, containing `T`, such that every interval `[t, b)` with `t ≤ T`
contains a point of `D n` for `n` large (`TauCeti.exists_grids`). As a consequence, the least point
of `D n` above `t` converges to `t` (`TauCeti.tendsto_of_forall_isLeast`). These sets replace the
dyadic grids of the real line.

The intervals are closed on the left because `t` may be isolated from the right: such a `t` has to
belong to the grids. There are only countably many of them.

For a grid enumerated as a monotone sequence `g 0 ≤ g 1 ≤ ⋯ ≤ g N` with `t ≤ g N`, the least point
above `t` is `g j`, where `j` is the number of indices `k < N` with `g k < t`; its convergence to
`t` is `TauCeti.tendsto_apply_count`.

For the points of a grid enumerated as a monotone sequence, in a set with a least element, see
`IsLeast.exists_seq_monotone_grid` in `TauCeti.Topology.Order.FineGrid`.

## Provenance

`exists_grids` is adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion),
commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/BichtelerDellacherie/Main.lean` by Rémy Degenne, declaration `exists_grids`.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]

/-- **Finite grids**: for `T` in a second-countable linear order, there are finite subsets `D n` of
`Set.Iic T`, increasing in `n` and containing `T`, such that every interval `[t, b)` with `t ≤ T`
contains a point of `D n` for `n` large. -/
theorem exists_grids [SecondCountableTopology ι] (T : ι) :
    ∃ D : ℕ → Finset ι, Monotone D ∧ (∀ n, ∀ d ∈ D n, d ≤ T) ∧ (∀ n, T ∈ D n) ∧
      ∀ t ≤ T, ∀ b, t < b → ∀ᶠ n in atTop, ∃ d ∈ D n, d ∈ Ico t b := by
  classical
  -- a countable subset of `Iic T` meeting every interval `[t, b)` with `t ≤ T`
  obtain ⟨S, hST, hS_count, hS⟩ := exists_countable_subset_mem_closure_inter_Ici (Iic T)
  obtain ⟨F, hF, hFS, hSF⟩ := hS_count.exists_monotone_finset_exhaustion
  refine ⟨fun n ↦ insert T (F n), fun m n hmn ↦ Finset.insert_subset_insert _ (hF hmn),
    fun n d hd ↦ ?_, fun n ↦ Finset.mem_insert_self _ _, fun t ht b htb ↦ ?_⟩
  · obtain rfl | hd := Finset.mem_insert.1 hd
    exacts [le_rfl, hST (hFS n hd)]
  · obtain ⟨s, hsb, hsS, hts⟩ := mem_closure_iff.1 (hS t ht) _ isOpen_Iio htb
    obtain ⟨k, hk⟩ := hSF s hsS
    filter_upwards [eventually_ge_atTop k] with n hn
    exact ⟨s, Finset.mem_insert_of_mem (hF hn hk), hts, hsb⟩

/-- If every interval `[t, b)` contains a point of `D n` for `n` large, then the least points of
`D n` above `t` converge to `t`. -/
theorem tendsto_of_forall_isLeast {α : Type*} {l : Filter α} {D : α → Set ι} {t : ι} {x : α → ι}
    (hD : ∀ b, t < b → ∀ᶠ n in l, ∃ d ∈ D n, d ∈ Ico t b)
    (hx : ∀ n, IsLeast (D n ∩ Ici t) (x n)) : Tendsto x l (𝓝 t) := by
  refine tendsto_order.2 ⟨fun a hat ↦ .of_forall fun n ↦ hat.trans_le (hx n).1.2, fun b htb ↦ ?_⟩
  filter_upwards [hD b htb] with n ⟨d, hd, htd, hdb⟩
  exact ((hx n).2 ⟨hd, htd⟩).trans_lt hdb

/-- Let `g i` be monotone grids from which points of every interval `[t, b)` with `b ≤ T` are
eventually taken, and which end at `T ≥ t`. Then the first grid point which is at least `t`
converges to `t`. This is `TauCeti.tendsto_of_forall_isLeast` for grids given as sequences. -/
theorem tendsto_apply_count {α : Type*} {l : Filter α} {g : α → ℕ → ι} {N : α → ℕ} {t T : ι}
    (hg : ∀ i, Monotone (g i)) (hgN : ∀ i, g i (N i) = T) (htT : t ≤ T)
    (h : ∀ b, t < b → b ≤ T → ∀ᶠ i in l, ∃ k, g i k ∈ Ico t b) :
    Tendsto (fun i ↦ g i (Nat.count (g i · < t) (N i))) l (𝓝 t) := by
  refine tendsto_of_forall_isLeast (D := fun i ↦ range (g i)) (fun b hb ↦ ?_) fun i ↦
    ⟨⟨mem_range_self _, (hg i).le_apply_count (htT.trans (hgN i).ge)⟩, ?_⟩
  · simp only [exists_range_iff]
    rcases le_or_gt b T with hbT | hTb
    · exact h b hb hbT
    · exact .of_forall fun i ↦ ⟨N i, (hgN i).symm ▸ ⟨htT, hTb⟩⟩
  · rintro _ ⟨⟨k, rfl⟩, hk⟩
    exact (hg i).apply_count_le hk _

end TauCeti
