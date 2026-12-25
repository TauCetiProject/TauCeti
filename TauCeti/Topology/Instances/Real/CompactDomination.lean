/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Domination by a function on a compact space

On a compact space, a continuous real function `F` that vanishes wherever a nonnegative continuous
function `P` vanishes is dominated by `P` up to any `ε > 0`: `|F| ≤ ε + C P` for some `C ≥ 0`
(`TauCeti.exists_abs_le_add_mul`). On the compact set where `|F| ≥ ε` the function `P` has a
positive minimum, and `|F|` is bounded.
-/

public section

namespace TauCeti

/-- On a compact space, a continuous function `F` that vanishes wherever the nonnegative
continuous function `P` vanishes is bounded by `ε + C P` for every `ε > 0` and some `C ≥ 0`. -/
theorem exists_abs_le_add_mul {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] {F P : Z → ℝ}
    (hF : Continuous F) (hP : Continuous P) (hP₀ : ∀ z, 0 ≤ P z)
    (hFP : ∀ z, P z = 0 → F z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ z, |F z| ≤ ε + C * P z := by
  -- On the compact set where `|F| ≥ ε` the function `P` has a positive minimum.
  set K := {z | ε ≤ |F z|}
  have hK : IsCompact K := (isClosed_le continuous_const hF.abs).isCompact
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨0, le_rfl, fun z ↦ ?_⟩
    have : z ∉ K := hKe ▸ Set.notMem_empty z
    simp only [K, Set.mem_ofPred_eq, not_le] at this
    linarith
  obtain ⟨z₀, hz₀K, hz₀⟩ := hK.exists_isMinOn hKne hP.continuousOn
  have hPz₀ : 0 < P z₀ := (hP₀ z₀).lt_of_ne fun h ↦ by
    have := hz₀K
    simp only [K, Set.mem_ofPred_eq, hFP z₀ h.symm, abs_zero] at this
    linarith
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hB' (z : Z) : |F z| ≤ B := by simpa using hB z (Set.mem_univ z)
  have hC : 0 ≤ B / P z₀ := div_nonneg ((abs_nonneg _).trans (hB' z₀)) hPz₀.le
  refine ⟨B / P z₀, hC, fun z ↦ ?_⟩
  by_cases hz : z ∈ K
  · calc |F z| ≤ B := hB' z
      _ = B / P z₀ * P z₀ := (div_mul_cancel₀ B hPz₀.ne').symm
      _ ≤ B / P z₀ * P z := mul_le_mul_of_nonneg_left (hz₀ hz) hC
      _ ≤ ε + B / P z₀ * P z := le_add_of_nonneg_left hε.le
  · simp only [K, Set.mem_ofPred_eq, not_le] at hz
    have := mul_nonneg hC (hP₀ z)
    linarith

end TauCeti
