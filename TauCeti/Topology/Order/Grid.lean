/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Finite grids approximating points from the right

In a second-countable linear order `ι` with the order topology, there are finite sets
`D 0 ⊆ D 1 ⊆ …` in `Set.Iic T`, containing `T`, such that every interval `[t, b)` with `t ≤ T`
contains a point of `D n` for `n` large (`TauCeti.exists_grids`). As a consequence, the least point
of `D n` above `t` converges to `t` (`TauCeti.tendsto_of_forall_isLeast`). These sets replace the
dyadic grids of the real line.

The intervals are closed on the left because `t` may be isolated from the right: such a `t` has to
belong to the grids. There are only countably many of them.

Rounding up to a finite set `D` containing `T`, that is sending `s` to the least point of `D` above
`min s T`, is a monotone map (`TauCeti.exists_monotone_isLeast`).

## Provenance

`exists_grids` is adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion),
commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/BichtelerDellacherie/Main.lean` by Rémy Degenne, declaration `exists_grids`.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

/-- **Rounding up to a finite set** `D`: for `T ∈ D`, there is a monotone map sending every `s` to
the least point of `D` above `min s T`. -/
theorem exists_monotone_isLeast {ι : Type*} [LinearOrder ι] {D : Finset ι} {T : ι}
    (hT : T ∈ D) :
    ∃ φ : ι → ι, Monotone φ ∧ ∀ s, IsLeast (↑D ∩ Ici (min s T)) (φ s) := by
  have h (s : ι) : ∃ x, IsLeast (↑D ∩ Ici (min s T)) x := by
    have hne : (D.filter fun d ↦ min s T ≤ d).Nonempty :=
      ⟨T, Finset.mem_filter.2 ⟨hT, min_le_right _ _⟩⟩
    have := Finset.isLeast_min' _ hne
    rw [Finset.coe_filter] at this
    exact ⟨_, this⟩
  choose φ hφ using h
  exact ⟨φ, fun s t hst ↦ (hφ s).2
    ⟨(hφ t).1.1, (min_le_min_right T hst).trans (hφ t).1.2⟩, hφ⟩

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]

/-- **Finite grids**: for `T` in a second-countable linear order, there are finite subsets `D n` of
`Set.Iic T`, increasing in `n` and containing `T`, such that every interval `[t, b)` with `t ≤ T`
contains a point of `D n` for `n` large. -/
theorem exists_grids [SecondCountableTopology ι] (T : ι) :
    ∃ D : ℕ → Finset ι, Monotone D ∧ (∀ n, ∀ d ∈ D n, d ≤ T) ∧ (∀ n, T ∈ D n) ∧
      ∀ t ≤ T, ∀ b, t < b → ∀ᶠ n in atTop, ∃ d ∈ D n, d ∈ Ico t b := by
  classical
  -- a countable set meeting every nonempty interval `[a, b)`
  obtain ⟨S, hS_count, hS⟩ : ∃ S : Set ι, S.Countable ∧ ∀ ⦃a b⦄, a < b → ∃ d ∈ S, d ∈ Ico a b := by
    obtain ⟨S, hS_count, hS⟩ := TopologicalSpace.exists_countable_dense ι
    refine ⟨S ∪ {x | 𝓝[>] x = ⊥}, hS_count.union countable_setOfPred_isolated_right,
      fun a b hab ↦ ?_⟩
    rcases (Ioo a b).eq_empty_or_nonempty with h | h
    · refine ⟨a, .inr ?_, left_mem_Ico.2 hab⟩
      rw [mem_ofPred_eq, ← empty_mem_iff_bot, ← h]
      exact Ioo_mem_nhdsGT hab
    · obtain ⟨d, hd, hdS⟩ := hS.exists_mem_open isOpen_Ioo h
      exact ⟨d, .inl hd, Ioo_subset_Ico_self hdS⟩
  obtain ⟨d, hd⟩ :=
    ((hS_count.mono inter_subset_left).insert T).exists_eq_range (insert_nonempty T (S ∩ Iic T))
  have hdT (k : ℕ) : d k ≤ T := by
    obtain h | h : d k ∈ insert T (S ∩ Iic T) := hd ▸ mem_range_self k
    exacts [h.le, h.2]
  refine ⟨fun n ↦ insert T ((Finset.range n).image d), fun m n hmn ↦ ?_, fun n s hs ↦ ?_,
    fun n ↦ Finset.mem_insert_self _ _, fun t ht b htb ↦ ?_⟩
  · exact Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.range_mono hmn))
  · obtain rfl | hs := Finset.mem_insert.1 hs
    · exact le_rfl
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs
      exact hdT k
  · rcases ht.eq_or_lt with rfl | htT
    · exact .of_forall fun n ↦ ⟨t, Finset.mem_insert_self _ _, left_mem_Ico.2 htb⟩
    obtain ⟨s, hsS, hts, hsb⟩ := hS (lt_min htb htT)
    obtain ⟨k, rfl⟩ : s ∈ range d :=
      hd ▸ mem_insert_of_mem _ ⟨hsS, (hsb.trans_le (min_le_right _ _)).le⟩
    filter_upwards [eventually_gt_atTop k] with n hn
    exact ⟨d k, Finset.mem_insert_of_mem (Finset.mem_image_of_mem d (Finset.mem_range.2 hn)), hts,
      hsb.trans_le (min_le_left _ _)⟩

/-- If every interval `[t, b)` contains a point of `D n` for `n` large, then the least points of
`D n` above `t` converge to `t`. -/
theorem tendsto_of_forall_isLeast {α : Type*} {l : Filter α} {D : α → Set ι} {t : ι} {x : α → ι}
    (hD : ∀ b, t < b → ∀ᶠ n in l, ∃ d ∈ D n, d ∈ Ico t b)
    (hx : ∀ n, IsLeast (D n ∩ Ici t) (x n)) : Tendsto x l (𝓝 t) := by
  refine tendsto_order.2 ⟨fun a hat ↦ .of_forall fun n ↦ hat.trans_le (hx n).1.2, fun b htb ↦ ?_⟩
  filter_upwards [hD b htb] with n ⟨d, hd, htd, hdb⟩
  exact ((hx n).2 ⟨hd, htd⟩).trans_lt hdb

end TauCeti
