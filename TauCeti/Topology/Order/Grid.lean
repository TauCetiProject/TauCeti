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
  obtain ⟨d, hd⟩ := (hS_count.insert T).exists_eq_range (insert_nonempty T S)
  have hdT (k : ℕ) : d k ≤ T := insert_subset self_mem_Iic hST (hd ▸ mem_range_self k)
  refine ⟨fun n ↦ insert T ((Finset.range n).image d), fun m n hmn ↦ ?_, fun n s hs ↦ ?_,
    fun n ↦ Finset.mem_insert_self _ _, fun t ht b htb ↦ ?_⟩
  · exact Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.range_mono hmn))
  · obtain rfl | hs := Finset.mem_insert.1 hs
    · exact le_rfl
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs
      exact hdT k
  · obtain ⟨s, hsb, hsS, hts⟩ := mem_closure_iff.1 (hS t ht) _ isOpen_Iio htb
    obtain ⟨k, rfl⟩ : s ∈ range d := hd ▸ mem_insert_of_mem _ hsS
    filter_upwards [eventually_gt_atTop k] with n hn
    exact ⟨d k, Finset.mem_insert_of_mem (Finset.mem_image_of_mem d (Finset.mem_range.2 hn)), hts,
      hsb⟩

/-- If every interval `[t, b)` contains a point of `D n` for `n` large, then the least points of
`D n` above `t` converge to `t`. -/
theorem tendsto_of_forall_isLeast {α : Type*} {l : Filter α} {D : α → Set ι} {t : ι} {x : α → ι}
    (hD : ∀ b, t < b → ∀ᶠ n in l, ∃ d ∈ D n, d ∈ Ico t b)
    (hx : ∀ n, IsLeast (D n ∩ Ici t) (x n)) : Tendsto x l (𝓝 t) := by
  refine tendsto_order.2 ⟨fun a hat ↦ .of_forall fun n ↦ hat.trans_le (hx n).1.2, fun b htb ↦ ?_⟩
  filter_upwards [hD b htb] with n ⟨d, hd, htd, hdb⟩
  exact ((hx n).2 ⟨hd, htd⟩).trans_lt hdb

end TauCeti
