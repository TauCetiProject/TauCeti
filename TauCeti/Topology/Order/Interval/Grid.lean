/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Topology.EMetricSpace.PartitionVariation
import TauCeti.Topology.Order.Interval.Exhaustion

/-!
# Fine grids exhausting an interval

`Set.OrdConnected.exists_grids_mesh_le`: a nonempty interval, that is, an order-connected subset of
`ℝ`, contains a sequence of finite grids with prescribed mesh bounds, such that every point of the
interval lies between the endpoints of all but finitely many of them. The interval may be unbounded
and need not contain its endpoints. The grids refine the closed intervals of
`Set.OrdConnected.exists_iUnion_Icc_eq`.
-/

public section

open Filter Set

/-- For every sequence of positive mesh bounds `δ n`, a nonempty order-connected set `I` contains
grids `u n 0 ≤ ⋯ ≤ u n (k n)` with gaps at most `δ n`, such that every point of `I` lies in all but
finitely many of the intervals `[u n 0, u n (k n)]`. -/
theorem Set.OrdConnected.exists_grids_mesh_le {I : Set ℝ} (hI : I.OrdConnected)
    (hne : I.Nonempty) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) :
    ∃ (k : ℕ → ℕ) (u : ℕ → ℕ → ℝ), (∀ n, Monotone (u n)) ∧ (∀ n i, u n i ∈ I) ∧
      (∀ n, ∀ i < k n, u n (i + 1) - u n i ≤ δ n) ∧
      ∀ ξ ∈ I, ∀ᶠ n in atTop, ξ ∈ Icc (u n 0) (u n (k n)) := by
  obtain ⟨a, b, ha, hb, hab⟩ := hI.exists_iUnion_Icc_eq hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨N, hN⟩ := mem_iUnion.1 (hab.symm.subset hx)
  -- From the index `N` on, the compact intervals contain `x`, so they are nonempty.
  have hle (n : ℕ) : a (n + N) ≤ b (n + N) :=
    (ha (Nat.le_add_left N n)).trans ((hN.1.trans hN.2).trans (hb (Nat.le_add_left N n)))
  have hgrid (n : ℕ) : ∃ (k : ℕ) (u : ℕ → ℝ), Monotone u ∧ (u 0 = a (n + N) ∧ u k = b (n + N)) ∧
      (∀ i, u i ∈ Icc (a (n + N)) (b (n + N))) ∧ ∀ i < k, u (i + 1) - u i ≤ δ n := by
    obtain ⟨k, u, hu, -, hends, hmem, -, hmesh, -⟩ :=
      TauCeti.exists_nested_grids_tendsto_sum_edist (fun _ ↦ (0 : ℝ)) (hle n) (fun _ ↦ δ n)
        fun _ ↦ hδ n
    exact ⟨k 0, u 0, hu 0, hends 0, hmem 0, hmesh 0⟩
  choose k u hu hends hmem hmesh using hgrid
  refine ⟨k, u, hu, fun n i ↦ hab.subset (mem_iUnion.2 ⟨n + N, hmem n i⟩), hmesh, fun ξ hξ ↦ ?_⟩
  obtain ⟨K, hK⟩ := mem_iUnion.1 (hab.symm.subset hξ)
  filter_upwards [eventually_ge_atTop K] with n hn
  rw [(hends n).1, (hends n).2]
  exact ⟨(ha (by omega)).trans hK.1, hK.2.trans (hb (by omega))⟩
