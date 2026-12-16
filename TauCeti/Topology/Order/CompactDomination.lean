/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Group

/-!
# Domination by a nonnegative function on a compact set

Let `F` and `P` be functions with values in a linearly ordered field such as `ℝ`, continuous on a
compact set `K`, with `P ≥ 0`. If `F` vanishes wherever `P` does, then for every `ε > 0` there is a
constant `C` with `|F| ≤ ε + C P` on `K` (`IsCompact.exists_abs_le_add_mul`). This is the
compactness step in the proof of Korovkin's theorem.
-/

public section

open Set

/-- If `P ≥ 0` and `F` are continuous on a compact set and `F` vanishes wherever `P` does, then for
every `ε > 0` there is `C ≥ 0` with `|F| ≤ ε + C P` on the set. -/
theorem IsCompact.exists_abs_le_add_mul {X 𝕜 : Type*} [TopologicalSpace X] [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {K : Set X}
    (hK : IsCompact K) {F P : X → 𝕜} (hF : ContinuousOn F K) (hP : ContinuousOn P K)
    (hP0 : ∀ x ∈ K, 0 ≤ P x) (hFP : ∀ x ∈ K, P x = 0 → F x = 0) {ε : 𝕜} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, |F x| ≤ ε + C * P x := by
  -- On the compact set where `|F| ≥ ε`, the function `P` is bounded below by some `m > 0`.
  obtain ⟨T, hT, hKT⟩ := continuousOn_iff_isClosed.mp hF.abs (Ici ε) isClosed_Ici
  have hmem {x : X} (hx : x ∈ K) : x ∈ T ↔ ε ≤ |F x| := by
    have h := Set.ext_iff.mp hKT x
    simp only [mem_inter_iff, mem_preimage, mem_Ici, hx, and_true] at h
    exact h.symm
  obtain ⟨m, hm, hmP⟩ := (hK.inter_right hT).exists_forall_le' (hP.mono inter_subset_left)
    (a := 0) fun x hx ↦ (hP0 x hx.1).lt_of_ne fun h ↦ by
      have h1 := (hmem hx.1).mp hx.2
      rw [hFP x hx.1 h.symm, abs_zero] at h1
      exact h1.not_gt hε
  obtain ⟨M, hM⟩ := hK.bddAbove_image hF.abs
  refine ⟨|M| / m, by positivity, fun x hx ↦ ?_⟩
  have hC : 0 ≤ |M| / m := by positivity
  by_cases hxε : ε ≤ |F x|
  · calc |F x| ≤ |M| := (hM (mem_image_of_mem _ hx)).trans (le_abs_self M)
      _ = |M| / m * m := (div_mul_cancel₀ _ hm.ne').symm
      _ ≤ |M| / m * P x := mul_le_mul_of_nonneg_left (hmP x ⟨hx, (hmem hx).mpr hxε⟩) hC
      _ ≤ ε + |M| / m * P x := le_add_of_nonneg_left hε.le
  · exact (not_le.mp hxε).le.trans (le_add_of_nonneg_right (mul_nonneg hC (hP0 x hx)))
