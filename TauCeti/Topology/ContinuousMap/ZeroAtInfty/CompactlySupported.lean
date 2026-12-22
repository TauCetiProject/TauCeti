/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Compactly supported approximation of functions vanishing at infinity

* `ZeroAtInftyContinuousMap.exists_compactlySupported_norm_sub_le`: on a locally compact regular
  space, every `g : C₀(X, E)` is uniformly within `ε` of a compactly supported function, obtained by
  cutting `g` off outside a compact set.
* `IsCompact.exists_zeroAtInfty_eqOn_one_norm_le_one`: on a locally compact regular space, every
  compact set carries a function vanishing at infinity, with values in a real normed space with an
  element `1` of norm one, that equals `1` on the set and has norm at most `1`;
  `ZeroAtInftyContinuousMap.exists_eventually_eq_one_norm_le_one` is the version equal to `1` near
  a point.
-/

public section

open Filter Topology
open scoped ZeroAtInfty CompactlySupported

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

section Cutoff

variable {R : Type*} [SeminormedAddCommGroup R] [NormedSpace ℝ R] [One R] [NormOneClass R]

/-- **Urysohn cutoffs vanishing at infinity.** On a locally compact regular space, every compact
set `K` carries a function vanishing at infinity, with values in a real normed space with an
element `1` of norm one, that equals `1` on `K` and has norm at most `1`. -/
theorem _root_.IsCompact.exists_zeroAtInfty_eqOn_one_norm_le_one {K : Set X} (hK : IsCompact K) :
    ∃ u : C₀(X, R), Set.EqOn u 1 K ∧ ‖u‖ ≤ 1 := by
  obtain ⟨φ, hφK, -, hφc, hφ01⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (Set.disjoint_empty K)
  refine ⟨⟨⟨fun x ↦ φ x • (1 : R), φ.continuous.smul continuous_const⟩,
    (hφc.smul_right (f' := fun _ ↦ (1 : R))).is_zero_at_infty⟩, fun x hx ↦ ?_,
    (norm_le zero_le_one).2 fun x ↦ ?_⟩
  · simp [hφK hx]
  · simpa [norm_smul, abs_of_nonneg (hφ01 x).1] using (hφ01 x).2

/-- **Urysohn cutoffs near a point.** On a locally compact regular space, every point carries a
function vanishing at infinity, with values in a real normed space with an element `1` of norm
one, that equals `1` near the point and has norm at most `1`. -/
theorem exists_eventually_eq_one_norm_le_one (x : X) :
    ∃ u : C₀(X, R), (∀ᶠ y in 𝓝 x, u y = 1) ∧ ‖u‖ ≤ 1 := by
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨u, hu, hu1⟩ := hK.exists_zeroAtInfty_eqOn_one_norm_le_one (R := R)
  exact ⟨u, eventually_of_mem hKx hu, hu1⟩

end Cutoff

end ZeroAtInftyContinuousMap
