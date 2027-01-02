/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.ContinuousMap
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Urysohn cutoffs of continuous maps, and bump functions

In a normal space, a map into a topological real module that is continuous on an open set `Ω`
agrees on each closed subset `K ⊆ Ω` with a map continuous everywhere
(`ContinuousOn.exists_continuous_eqOn_of_isClosed`): multiply it by a Urysohn cutoff equal to `1`
on `K` and to `0` off an open `W ⊇ K` with `closure W ⊆ Ω`.

In a locally compact regular space, a continuous map `ψ` into a real normed space tending to `0`
at infinity is uniformly approximated by continuous compactly supported maps `χ • ψ` of no larger
norm (`Continuous.exists_hasCompactSupport_norm_sub_le`), where `0 ≤ χ ≤ 1` is a compactly
supported Urysohn cutoff equal to `1` on a compact set outside which `‖ψ‖ < ε`. In the same way a
nonnegative continuous real function agrees on each compact set `K` with a compactly supported
continuous function lying between `0` and itself
(`ContinuousMap.exists_compactlySupported_eqOn_nonneg_le`).

Along a compact exhaustion `K` of an `R1Space`, Urysohn cutoffs `ψ n` equal to `1` on `K n` and
with topological support in the interior of `K (n + 1)` increase with `n`
(`CompactExhaustion.exists_monotone_cutoff`). The sum of the functions `1 - ψ n` is a continuous
function at distance at most one from `x ↦ K.find x`
(`CompactExhaustion.exists_continuousMap_find_le`).

In a completely regular space, every point `x` of an open set `U` carries an `RCLike`-valued Urysohn
function `g` with `‖g‖ ≤ 1`, `g x = 1` and `g = 0` off `U` (`TauCeti.exists_bump_of_isOpen`).

A cutoff `0 ≤ φ ≤ 1` equal to `1` on `K` and to `0` off `U` differs from the indicator of any `s`
with `K ⊆ s ⊆ U` by at most the indicator of `U \ K`
(`TauCeti.abs_indicator_one_sub_le_indicator_sdiff`).
-/

public section

open Set Filter Topology
open scoped CompactlySupported

/-- A map continuous on an open set `Ω` of a normal space agrees on each closed subset `K ⊆ Ω` with
a map continuous everywhere, namely its product with a Urysohn cutoff equal to `1` on `K` and to `0`
near `Ωᶜ`. -/
theorem ContinuousOn.exists_continuous_eqOn_of_isClosed {X E : Type*} [TopologicalSpace X]
    [NormalSpace X] [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] [ContinuousSMul ℝ E]
    {u : X → E} {Ω K : Set X} (hu : ContinuousOn u Ω) (hΩ : IsOpen Ω) (hK : IsClosed K)
    (hKΩ : K ⊆ Ω) : ∃ g : X → E, Continuous g ∧ EqOn g u K := by
  -- The cutoff `χ` is `1` on `K` and `0` off an open `W ⊇ K` with `closure W ⊆ Ω`.
  obtain ⟨W, hW, hKW, hWΩ⟩ := normal_exists_closure_subset hK hΩ hKΩ
  obtain ⟨χ, hχW, hχK, -⟩ := exists_continuous_zero_one_of_isClosed hW.isClosed_compl hK
    (disjoint_compl_left_iff_subset.2 hKW)
  have hχ : Function.support χ ⊆ W := fun x hx ↦ by_contra fun h ↦ hx (hχW h)
  -- The product is continuous on `Ω` and supported in `closure W ⊆ Ω`.
  exact ⟨fun x ↦ χ x • u x, (χ.continuous.continuousOn.smul hu).continuous_of_tsupport_subset hΩ
    (((tsupport_smul_subset_left _ _).trans (closure_mono hχ)).trans hWΩ),
    fun x hx ↦ by simp [hχK hx]⟩

/-- **Compactly supported approximation of maps vanishing at infinity.** In a locally compact
regular space, a continuous map `ψ` into a real normed space tending to `0` at infinity is
uniformly within `ε` of a continuous compactly supported map `ψ'` with `‖ψ' x‖ ≤ ‖ψ x‖`. It is
`χ • ψ` for a continuous compactly supported cutoff `0 ≤ χ ≤ 1` equal to `1` on a compact set
outside which `‖ψ‖ < ε`. -/
theorem Continuous.exists_hasCompactSupport_norm_sub_le {X E : Type*} [TopologicalSpace X]
    [RegularSpace X] [LocallyCompactSpace X] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : X → E} (hψ : Continuous ψ) (hψ0 : Tendsto ψ (cocompact X) (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ψ' : X → E, Continuous ψ' ∧ HasCompactSupport ψ' ∧ (∀ x, ‖ψ' x‖ ≤ ‖ψ x‖) ∧
      ∀ x, ‖ψ x - ψ' x‖ ≤ ε := by
  obtain ⟨K, hKc, hK⟩ := mem_cocompact.1 (hψ0 (Metric.ball_mem_nhds (0 : E) hε))
  obtain ⟨χ, hχ1, -, hχc, hχI⟩ := exists_continuous_one_zero_of_isCompact hKc isClosed_empty
    (disjoint_empty _)
  refine ⟨fun x ↦ χ x • ψ x, χ.continuous.smul hψ, hχc.smul_right, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (hχI x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχI x).2
  · by_cases hx : x ∈ K
    · simp [hχ1 hx, hε.le]
    · rw [show ψ x - χ x • ψ x = (1 - χ x) • ψ x by rw [sub_smul, one_smul], norm_smul,
        Real.norm_of_nonneg (sub_nonneg.2 (hχI x).2)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hχI x).1])).trans ?_
      exact (mem_ball_zero_iff.1 (hK hx)).le

/-- In a locally compact regular space, a nonnegative continuous real function `f` agrees on a
compact set `K` with a compactly supported continuous function lying between `0` and `f`: the
product of `f` with a compactly supported Urysohn cutoff `0 ≤ φ ≤ 1` equal to `1` on `K`. -/
theorem ContinuousMap.exists_compactlySupported_eqOn_nonneg_le {X : Type*} [TopologicalSpace X]
    [RegularSpace X] [LocallyCompactSpace X] (f : C(X, ℝ)) (hf : 0 ≤ f) {K : Set X}
    (hK : IsCompact K) :
    ∃ ψ : C_c(X, ℝ), EqOn ψ f K ∧ (∀ x, 0 ≤ ψ x) ∧ ∀ x, ψ x ≤ f x := by
  obtain ⟨φ, hφK, -, hφc, hφ01⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  refine ⟨⟨f * φ, hφc.mul_left⟩, fun x hx ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp [hφK hx]
  · simpa using mul_nonneg (ContinuousMap.le_def.1 hf x) (hφ01 x).1
  · simpa using mul_le_of_le_one_right (ContinuousMap.le_def.1 hf x) (hφ01 x).2

/-- Increasing Urysohn cutoffs along a compact exhaustion `K` of an `R1Space`: a
monotone sequence of compactly supported continuous functions `ψ n` with values in `[0, 1]` such
that `ψ n = 1` on `K n` and `tsupport (ψ n) ⊆ interior (K (n + 1))`. -/
theorem CompactExhaustion.exists_monotone_cutoff {X : Type*} [TopologicalSpace X] [R1Space X]
    (K : CompactExhaustion X) :
    ∃ ψ : ℕ → C(X, ℝ), (∀ n, HasCompactSupport (ψ n)) ∧
      (∀ n, tsupport (ψ n) ⊆ interior (K (n + 1))) ∧ (∀ n x, ψ n x ∈ Icc 0 1) ∧
      (∀ n, EqOn (ψ n) 1 (K n)) ∧ ∀ x, Monotone fun n ↦ ψ n x := by
  -- a compact exhaustion gives every point a compact neighborhood
  have : WeaklyLocallyCompactSpace X :=
    ⟨fun x ↦ (K.exists_mem_nhds x).elim fun n hn ↦ ⟨K n, K.isCompact n, hn⟩⟩
  have h (n : ℕ) := exists_continuousMap_one_of_isCompact_subset_isOpen (K.isCompact n)
    isOpen_interior (K.subset_interior_succ n)
  choose ψ h_one h_cpt h_supp h_mem using h
  refine ⟨ψ, h_cpt, h_supp, h_mem, h_one, fun x ↦ monotone_nat_of_le_succ fun n ↦ ?_⟩
  by_cases hx : x ∈ tsupport (ψ n)
  · rw [h_one (n + 1) (interior_subset (h_supp n hx))]
    exact (h_mem n x).2
  · rw [image_eq_zero_of_notMem_tsupport hx]
    exact (h_mem (n + 1) x).1

/-- The function `x ↦ K.find x` of a compact exhaustion `K` is at distance at most one from a
continuous function. -/
theorem CompactExhaustion.exists_continuousMap_find_le {X : Type*} [TopologicalSpace X] [R1Space X]
    (K : CompactExhaustion X) :
    ∃ l : C(X, ℝ), ∀ x, (K.find x : ℝ) ≤ l x + 1 ∧ l x ≤ K.find x := by
  obtain ⟨ψ, -, hsupp, h01, hone, -⟩ := K.exists_monotone_cutoff
  have hzero {n : ℕ} {x : X} (h : K.find x ≤ n) : 1 - ψ n x = 0 := by
    rw [hone n (K.mem_iff_find_le.2 h), Pi.one_apply, sub_self]
  have hsum (x : X) : ∑ᶠ n, (1 - ψ n x) = ∑ n ∈ Finset.range (K.find x), (1 - ψ n x) :=
    finsum_eq_sum_of_support_subset _ fun n hn ↦ by
      simpa using lt_of_not_ge fun h ↦ hn (hzero h)
  refine ⟨⟨fun x ↦ ∑ᶠ n, (1 - ψ n x), continuous_finsum (fun n ↦ by fun_prop) fun x ↦
    ⟨interior (K (K.find x + 1)),
      isOpen_interior.mem_nhds (K.subset_interior_succ _ (K.mem_find x)),
      (finite_Iic (K.find x)).subset ?_⟩⟩, fun x ↦ ?_⟩
  · rintro n ⟨y, hy, hyx⟩
    by_contra h
    exact hy (hzero ((K.mem_iff_find_le.1 (interior_subset hyx)).trans (by simpa using h)))
  · rw [ContinuousMap.coe_mk, hsum]
    constructor
    · rcases Nat.eq_zero_or_pos (K.find x) with h | h
      · simp [h]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
        have h1 (n) (hn : n ∈ Finset.range m) : 1 - ψ n x = 1 := by
          have hx : x ∉ tsupport (ψ n) := fun hx ↦ by
            have := K.mem_iff_find_le.1 (interior_subset (hsupp n hx))
            have := Finset.mem_range.1 hn
            omega
          rw [image_eq_zero_of_notMem_tsupport hx, sub_zero]
        rw [hm, Finset.sum_range_succ, Finset.sum_congr rfl h1]
        simpa using (h01 m x).2
    · exact (Finset.sum_le_card_nsmul _ _ 1 fun n _ ↦ by linarith [(h01 n x).1]).trans (by simp)

namespace TauCeti

/-- A function `φ` with values in `[0, 1]`, equal to `1` on `K` and to `0` outside `U`, differs
from the indicator of any `s` with `K ⊆ s ⊆ U` by at most the indicator of `U \ K`. -/
theorem abs_indicator_one_sub_le_indicator_sdiff {α : Type*} {s K U : Set α} {φ : α → ℝ}
    (hKs : K ⊆ s) (hsU : s ⊆ U) (hφK : EqOn φ 1 K) (hφU : EqOn φ 0 Uᶜ)
    (hφ01 : ∀ x, φ x ∈ Icc 0 1) (x : α) :
    |s.indicator 1 x - φ x| ≤ (U \ K).indicator 1 x := by
  by_cases hxK : x ∈ K
  · rw [indicator_of_notMem fun h : x ∈ U \ K ↦ h.2 hxK]
    simp [hKs hxK, hφK hxK]
  by_cases hxU : x ∈ U
  · rw [indicator_of_mem (mem_sdiff_of_mem hxU hxK), Pi.one_apply, abs_le]
    have := hφ01 x
    by_cases hxs : x ∈ s
    · simp only [hxs, indicator_of_mem, Pi.one_apply, mem_Icc] at this ⊢
      constructor <;> linarith
    · simp only [hxs, not_false_eq_true, indicator_of_notMem, mem_Icc] at this ⊢
      constructor <;> linarith
  · have hxs : x ∉ s := fun h ↦ hxU (hsU h)
    simp [hxs, hxU, hφU hxU]

/-- An Urysohn function at `x`: `‖g‖ ≤ 1`, `g x = 1`, and `g` vanishes off the open set `U ∋ x`. -/
theorem exists_bump_of_isOpen {X 𝕜 : Type*} [TopologicalSpace X] [CompletelyRegularSpace X]
    [RCLike 𝕜] {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ g : C(X, 𝕜), (∀ x', ‖g x'‖ ≤ 1) ∧ g x = 1 ∧ ∀ x', g x' ≠ 0 → x' ∈ U := by
  obtain ⟨f, hf, hfx, hfU⟩ := CompletelyRegularSpace.completely_regular_isOpen x U hU hx
  -- The bump is `1 - f`, which is `1` at `x` and `0` off `U`.
  refine ⟨ContinuousMap.realToRCLike 𝕜 ⟨fun x' ↦ 1 - (f x' : ℝ), by fun_prop⟩, fun x' ↦ ?_,
    by simp [hfx], fun x' hx' ↦ by_contra fun hU' ↦ hx' (by simp [hfU hU'])⟩
  rw [ContinuousMap.realToRCLike_apply, RCLike.norm_ofReal]
  exact abs_sub_le_of_nonneg_of_le zero_le_one le_rfl (unitInterval.nonneg _)
    (unitInterval.le_one _)

end TauCeti
