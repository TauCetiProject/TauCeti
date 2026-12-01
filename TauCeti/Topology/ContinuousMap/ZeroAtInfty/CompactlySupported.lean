/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.UrysohnsLemma

/-!
# Compactly supported approximation of functions vanishing at infinity

* `CompactlySupportedContinuousMap.coe_zeroAtInfty_apply`: coercing a compactly supported
  function into `C₀(X, β)` keeps its values.
* `ZeroAtInftyContinuousMap.exists_compactlySupported_norm_sub_le`: on a locally compact regular
  space, every `g : C₀(X, E)` is uniformly within `ε` of a compactly supported function, obtained by
  cutting `g` off outside a compact set.
-/

public section

open Filter Topology
open scoped ZeroAtInfty CompactlySupported

namespace CompactlySupportedContinuousMap

variable {X β : Type*} [TopologicalSpace X] [TopologicalSpace β] [Zero β]

/-- Coercing a compactly supported function into `C₀(X, β)` keeps its values. -/
@[simp]
theorem coe_zeroAtInfty_apply (f : C_c(X, β)) (x : X) : (f : C₀(X, β)) x = f x :=
  (rfl)

end CompactlySupportedContinuousMap

namespace ZeroAtInftyContinuousMap

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [RegularSpace X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every `g : C₀(X, E)` is uniformly within `ε` of a compactly supported function. -/
theorem exists_compactlySupported_norm_sub_le (g : C₀(X, E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : C_c(X, E), ∀ x, ‖h x - g x‖ ≤ ε := by
  obtain ⟨K, hK, hKg⟩ := mem_cocompact.1 <|
    g.zero_at_infty'.eventually (Metric.ball_mem_nhds (0 : E) hε)
  obtain ⟨φ, hφK, -, hφc, hφ01⟩ := exists_continuous_one_zero_of_isCompact hK
    isClosed_empty (Set.disjoint_empty K)
  refine ⟨⟨⟨fun x ↦ φ x • g x, φ.continuous.smul g.continuous⟩, hφc.smul_right⟩, fun x ↦ ?_⟩
  rw [CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk]
  by_cases hx : x ∈ K
  · simp [hφK hx, hε.le]
  · have hgx : ‖g x‖ < ε := by simpa using hKg hx
    rw [show φ x • g x - g x = (φ x - 1) • g x by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hφ01 x).2)]
    nlinarith [norm_nonneg (g x), (hφ01 x).1, (hφ01 x).2]

end ZeroAtInftyContinuousMap
