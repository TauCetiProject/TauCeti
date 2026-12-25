/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Compactly supported approximation of functions vanishing at infinity

* `ZeroAtInftyContinuousMap.exists_compactlySupported_norm_sub_le`: on any topological space `X`,
  every `g : C₀(X, E)` is uniformly within `ε` of a compactly supported function, obtained by
  scaling `g` to zero where its norm is at most `ε`.
* `IsCompact.exists_zeroAtInfty_eqOn_one_norm_le_one`: on a locally compact regular space, every
  compact set carries a function vanishing at infinity, with values in a real normed space with an
  element `1` of norm one, that equals `1` on the set and has norm at most `1`;
  `ZeroAtInftyContinuousMap.exists_eventually_eq_one_norm_le_one` is the version equal to `1` near
  a point.
* `ZeroAtInftyContinuousMap.compactlySupportedIdeal`: the two-sided ideal of compactly supported
  functions in `C₀(X, R)`, for a topological ring `R`. It is dense when `R` is a seminormed
  ring that is a real normed space
  (`ZeroAtInftyContinuousMap.dense_compactlySupportedIdeal`).
-/

public section

open Filter Topology
open scoped ZeroAtInfty CompactlySupported

namespace ZeroAtInftyContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- Every `g : C₀(X, E)` is uniformly within `ε` of a compactly supported function. -/
theorem exists_compactlySupported_norm_sub_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (g : C₀(X, E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : C_c(X, E), ∀ x, ‖h x - g x‖ ≤ ε := by
  obtain ⟨K, hK, hKg⟩ := mem_cocompact.1 <|
    g.zero_at_infty'.eventually (Metric.ball_mem_nhds (0 : E) hε)
  -- Scale `g x` by the factor `c x`, which vanishes where `‖g x‖ ≤ ε`.
  have hm (x : X) : 0 < max ‖g x‖ ε := lt_max_of_lt_right hε
  let c : X → ℝ := fun x ↦ max (‖g x‖ - ε) 0 / max ‖g x‖ ε
  have hc : Continuous c := ((g.continuous.norm.sub continuous_const).max continuous_const).div
    (g.continuous.norm.max continuous_const) fun x ↦ (hm x).ne'
  have hsupp : tsupport (fun x ↦ c x • g x) ⊆ {x | ε ≤ ‖g x‖} := by
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_le continuous_const g.continuous.norm)
    by_contra hgx
    have hgx' : ‖g x‖ ≤ ε := (not_le.mp (Set.notMem_ofPred_iff.mp hgx)).le
    exact hx (by simp [c, hgx'])
  have hK' : {x | ε ≤ ‖g x‖} ⊆ K := fun x hx ↦ by
    by_contra hxK
    exact absurd (by simpa using hKg hxK) (not_lt.mpr hx)
  have hcs : HasCompactSupport fun x ↦ c x • g x :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hsupp.trans hK')
  refine ⟨⟨⟨fun x ↦ c x • g x, hc.smul g.continuous⟩, hcs⟩, fun x ↦ ?_⟩
  rw [CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk]
  rcases le_total ‖g x‖ ε with hx | hx
  · simp [c, hx]
  · have hg : 0 < ‖g x‖ := hε.trans_le hx
    have hcx : c x - 1 = -(ε / ‖g x‖) := by
      simp only [c, max_eq_left hx, max_eq_left (sub_nonneg.mpr hx)]
      field_simp
      ring
    have hsub : c x • g x - g x = (c x - 1) • g x := by rw [sub_smul, one_smul]
    rw [hsub, hcx, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hg.ne']

section Cutoff

variable [LocallyCompactSpace X] [RegularSpace X]
  {R : Type*} [SeminormedAddCommGroup R] [NormedSpace ℝ R] [One R] [NormOneClass R]

/-- **Urysohn cutoffs vanishing at infinity.** On a locally compact regular space, every compact
set `K` carries a function vanishing at infinity, with values in a real normed space with an
element `1` of norm one, that equals `1` on `K` and has norm at most `1`. -/
theorem _root_.IsCompact.exists_zeroAtInfty_eqOn_one_norm_le_one {K : Set X} (hK : IsCompact K) :
    ∃ u : C₀(X, R), Set.EqOn u 1 K ∧ ‖u‖ ≤ 1 := by
  obtain ⟨φ, hφK, -, hφc, hφ01⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (Set.disjoint_empty K)
  let ψ : C₀(X, ℝ) := ⟨⟨φ, φ.continuous⟩, hφc.is_zero_at_infty⟩
  refine ⟨ψ.smulConst (1 : R), fun x hx ↦ ?_, (norm_le zero_le_one).2 fun x ↦ ?_⟩
  · simp [ψ, hφK hx]
  · simpa [ψ, norm_smul, abs_of_nonneg (hφ01 x).1] using (hφ01 x).2

/-- **Urysohn cutoffs near a point.** On a locally compact regular space, every point carries a
function vanishing at infinity, with values in a real normed space with an element `1` of norm
one, that equals `1` near the point and has norm at most `1`. -/
theorem exists_eventually_eq_one_norm_le_one (x : X) :
    ∃ u : C₀(X, R), (∀ᶠ y in 𝓝 x, u y = 1) ∧ ‖u‖ ≤ 1 := by
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨u, hu, hu1⟩ := hK.exists_zeroAtInfty_eqOn_one_norm_le_one (R := R)
  exact ⟨u, eventually_of_mem hKx hu, hu1⟩

end Cutoff

section Ideal

/-- The two-sided ideal of compactly supported functions in `C₀(X, R)`. -/
def compactlySupportedIdeal (X R : Type*) [TopologicalSpace X] [TopologicalSpace R]
    [NonUnitalNonAssocRing R] [IsTopologicalRing R] : TwoSidedIdeal C₀(X, R) :=
  .mk' {f | HasCompactSupport f} .zero .add .neg .mul_left .mul_right

/-- A function lies in `compactlySupportedIdeal X R` exactly when it has compact support. -/
@[simp]
theorem mem_compactlySupportedIdeal {X R : Type*} [TopologicalSpace X] [TopologicalSpace R]
    [NonUnitalNonAssocRing R] [IsTopologicalRing R] {f : C₀(X, R)} :
    f ∈ compactlySupportedIdeal X R ↔ HasCompactSupport f :=
  TwoSidedIdeal.mem_mk' {f : C₀(X, R) | HasCompactSupport f} .zero .add .neg .mul_left .mul_right f

/-- The compactly supported functions are dense in `C₀(X, R)`. -/
theorem dense_compactlySupportedIdeal {R : Type*} [NonUnitalSeminormedRing R] [NormedSpace ℝ R] :
    Dense (compactlySupportedIdeal X R : Set C₀(X, R)) := by
  refine Metric.dense_iff.mpr fun g ε hε ↦ ?_
  obtain ⟨h, hh⟩ := g.exists_compactlySupported_norm_sub_le (half_pos hε)
  refine ⟨⟨h.toContinuousMap, h.hasCompactSupport.is_zero_at_infty⟩, ?_,
    mem_compactlySupportedIdeal.mpr h.hasCompactSupport⟩
  rw [mem_ball_iff_norm]
  exact ((norm_le (half_pos hε).le).mpr hh).trans_lt (half_lt_self hε)

end Ideal

end ZeroAtInftyContinuousMap
