/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Ascoli
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Arzelà–Ascoli for uniformly Lipschitz families

A sequence of maps from a compact pseudo-emetric space into a compact pseudo-emetric space with a
common Lipschitz constant has a convergent subsequence in the compact-open topology. This is the
Lipschitz form of Arzelà–Ascoli, obtained from
`TauCeti.isCompact_setOfPred_lipschitzWith`. The varying-constant version derives the uniform
bound from the convergence of the Lipschitz constants.
-/

public section

open Filter Set
open scoped Topology NNReal

namespace TauCeti

/-- A uniformly `C`-Lipschitz sequence of maps from a compact space into a compact space has a
convergent subsequence in `C(X, M)`. -/
theorem exists_tendsto_subseq_of_lipschitzWith {X M : Type*} [PseudoEMetricSpace X] [CompactSpace X]
    [PseudoEMetricSpace M] [CompactSpace M] {C : ℝ≥0} {u : ℕ → C(X, M)}
    (hu : ∀ n, LipschitzWith C (u n)) :
    ∃ (φ : ℕ → ℕ) (q : C(X, M)), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 q) := by
  obtain ⟨q, -, φ, hφ, h⟩ :=
    (TauCeti.isCompact_setOfPred_lipschitzWith (X := X) (Y := M) C).tendsto_subseq
      (x := u) (fun n => hu n)
  exact ⟨φ, q, hφ, h⟩

/-- For maps that are `l n`-Lipschitz with `l n → L`, a subsequence converges in `C(X, M)`.
No separate bound on the Lipschitz constants is needed: boundedness follows from convergence. -/
theorem exists_tendsto_subseq_of_lipschitzWith_of_tendsto {X M : Type*} [PseudoEMetricSpace X]
    [CompactSpace X] [PseudoEMetricSpace M] [CompactSpace M] {l : ℕ → ℝ} (hl : ∀ n, 0 ≤ l n)
    {L : ℝ} (hl_tendsto : Tendsto l atTop (𝓝 L)) {q : ℕ → C(X, M)}
    (hq_lip : ∀ n, LipschitzWith (NNReal.mk (l n) (hl n)) (q n)) :
    ∃ (φ : ℕ → ℕ) (qlim : C(X, M)), StrictMono φ ∧
      Tendsto (q ∘ φ) atTop (𝓝 qlim) ∧ Tendsto (fun k => l (φ k)) atTop (𝓝 L) := by
  obtain ⟨B, hB⟩ := hl_tendsto.bddAbove_range
  let C : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  have hqC : ∀ n, LipschitzWith C (q n) := fun n => by
    refine (hq_lip n).weaken ?_
    refine NNReal.coe_le_coe.mp ?_
    rw [NNReal.coe_mk]
    change l n ≤ max B 0
    exact (hB ⟨n, rfl⟩).trans (le_max_left B 0)
  obtain ⟨φ, qlim, hφ, hconv⟩ :=
    exists_tendsto_subseq_of_lipschitzWith (X := X) (M := M) (C := C) hqC
  exact ⟨φ, qlim, hφ, hconv, hl_tendsto.comp hφ.tendsto_atTop⟩

end TauCeti
