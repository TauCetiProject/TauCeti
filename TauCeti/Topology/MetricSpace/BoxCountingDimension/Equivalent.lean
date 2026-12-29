/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import TauCeti.Topology.MetricSpace.BoxCountingDimension
public import TauCeti.Topology.MetricSpace.CoveringNumbers
import Mathlib.Data.EReal.Inv
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.Inv
import TauCeti.Data.EReal.Operations
import TauCeti.Topology.Algebra.Order.Field

/-!
# Logarithmic and equivalent characterizations of box-counting dimensions

This file gives the logarithmic limit formulas for the upper and lower box-counting dimensions
and shows that neither dimension changes when the internal covering number
`Metric.coveringNumber` is replaced by:

* the external covering number `Metric.externalCoveringNumber`,
* the packing number `Metric.packingNumber`,
* the minimum cardinality of a cover by sets of extended diameter at most `ε`
  (`TauCeti.diamCoverNumber`),
* evaluation along a geometric sequence of scales `c * ρ ^ k` with `0 < c` and `0 < ρ < 1`, or
* in `ι → ℝ` with finite `ι`, the number of half-open grid cubes of side `ε` meeting the set
  (`TauCeti.gridCubeCount`), either as `ε → 0⁺` or along a geometric sequence.

## Main results

* `TauCeti.iInf_eventually_le_inv_rpow_eq_limsup` and
  `TauCeti.iInf_frequently_le_inv_rpow_eq_liminf`: general logarithmic `limsup` and `liminf`
  identities for the exponent infima defining box-counting dimensions, together with their
  `Real.log` versions `TauCeti.iInf_eventually_le_inv_rpow_eq_limsup_log` and
  `TauCeti.iInf_frequently_le_inv_rpow_eq_liminf_log` for eventually finite `ℕ∞`-valued counts.
* `TauCeti.upperBoxDim_eq_limsup_ennrealLog` and `TauCeti.lowerBoxDim_eq_liminf_ennrealLog`:
  unconditional logarithmic formulas via `ENNReal.log`.
* `TotallyBounded.upperBoxDim_eq_limsup_log` and `TotallyBounded.lowerBoxDim_eq_liminf_log`:
  the classical `Real.log` formulas for totally bounded sets.
* `TauCeti.upperBoxDim_eq_iInf_externalCoveringNumber`,
  `TauCeti.lowerBoxDim_eq_iInf_externalCoveringNumber`,
  `TauCeti.upperBoxDim_eq_iInf_packingNumber`, `TauCeti.lowerBoxDim_eq_iInf_packingNumber`,
  `TauCeti.upperBoxDim_eq_iInf_diamCoverNumber`, `TauCeti.lowerBoxDim_eq_iInf_diamCoverNumber`:
  invariance under changing the covering or packing scheme.
* `TauCeti.upperBoxDim_eq_iInf_geometric`, `TauCeti.lowerBoxDim_eq_iInf_geometric`,
  `TotallyBounded.upperBoxDim_eq_limsup_log_geometric`,
  `TotallyBounded.lowerBoxDim_eq_liminf_log_geometric`: restriction to geometric sequences of
  scales `c * ρ ^ k`.
* `TauCeti.upperBoxDim_eq_iInf_gridCubeCount`, `TauCeti.lowerBoxDim_eq_iInf_gridCubeCount`,
  `TauCeti.upperBoxDim_eq_iInf_gridCubeCount_geometric`,
  `TauCeti.lowerBoxDim_eq_iInf_gridCubeCount_geometric`,
  `TotallyBounded.upperBoxDim_eq_limsup_log_gridCubeCount`,
  `TotallyBounded.lowerBoxDim_eq_liminf_log_gridCubeCount`: grid-cube characterizations in
  `ι → ℝ` for finite `ι`.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Sections 1.1 and 1.3, and
  inequalities (2.6.1) and (2.6.2).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Logarithmic characterizations -/

section Logarithmic

/-- For `0 < ε < 1`, the bound `N ≤ ε⁻¹ ^ d` is equivalent to `(log N / log ε⁻¹)⁺ ≤ d` in
`ℝ≥0∞`. -/
private theorem le_inv_rpow_iff_toENNReal_log_div_le {N : ℝ≥0∞} {ε d : ℝ≥0} (hε₀ : 0 < ε)
    (hε₁ : ε < 1) :
    N ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) ↔
      (ENNReal.log N / ENNReal.log (ε : ℝ≥0∞)⁻¹).toENNReal ≤ d := by
  have h1 : (1 : ℝ≥0∞) < (ε : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.coe_inv hε₀.ne']
    exact_mod_cast (one_lt_inv₀ hε₀).2 hε₁
  have hpos : 0 < ENNReal.log (ε : ℝ≥0∞)⁻¹ := ENNReal.zero_lt_log_iff.2 h1
  have htop : ENNReal.log (ε : ℝ≥0∞)⁻¹ ≠ ⊤ := by
    rw [ne_eq, ENNReal.log_eq_top_iff, ENNReal.inv_eq_top]
    exact ENNReal.coe_ne_zero.2 hε₀.ne'
  have hd : ((d : ℝ≥0∞) : EReal) = ((d : ℝ) : EReal) := by
    rw [← ENNReal.ofReal_coe_nnreal, EReal.coe_ennreal_ofReal, max_eq_left d.coe_nonneg]
  rw [EReal.toENNReal_le_iff, hd, EReal.div_le_iff_le_mul hpos htop, mul_comm,
    ← ENNReal.log_rpow, ENNReal.log_le_log_iff]

/-- For finite `n : ℕ∞` and `0 < ε < 1`, the truncated ratio of `ENNReal.log` values equals the
corresponding `ENNReal.ofReal` ratio of `Real.log` values. -/
private theorem toENNReal_log_div_eq_ofReal_log {n : ℕ∞} (hn : n ≠ ⊤) {ε : ℝ≥0} (hε₀ : 0 < ε)
    (hε₁ : ε < 1) :
    (ENNReal.log (n : ℝ≥0∞) / ENNReal.log (ε : ℝ≥0∞)⁻¹).toENNReal =
      ENNReal.ofReal (Real.log n.toNat / Real.log (ε : ℝ)⁻¹) := by
  have hεpos : (0 : ℝ) < ε := NNReal.coe_pos.2 hε₀
  have hlog_eq : ENNReal.log (ε : ℝ≥0∞)⁻¹ = (Real.log (ε : ℝ)⁻¹ : EReal) := by
    rw [← ENNReal.coe_inv hε₀.ne', ENNReal.log_of_nnreal (inv_ne_zero hε₀.ne'), NNReal.coe_inv]
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.1 hn
  rw [ENat.toNat_natCast, ENat.toENNReal_coe, hlog_eq]
  rcases eq_or_ne k 0 with rfl | hk
  · have hlog_pos : (0 : EReal) < (Real.log (ε : ℝ)⁻¹ : EReal) := by
      exact_mod_cast Real.log_pos ((one_lt_inv₀ hεpos).2 (NNReal.coe_lt_one.2 hε₁))
    have h0 : (⊥ / (Real.log (ε : ℝ)⁻¹ : EReal)).toENNReal = 0 :=
      nonpos_iff_eq_zero.1 <| EReal.toENNReal_le_iff.2 <|
        (EReal.div_le_iff_le_mul hlog_pos (EReal.coe_ne_top _)).2 (by simp)
    simp only [Nat.cast_zero, ENNReal.log_zero, Real.log_zero, zero_div, ENNReal.ofReal_zero, h0]
  · rw [ENNReal.log_pos_real (by exact_mod_cast hk) (ENNReal.natCast_ne_top k),
      ENNReal.toReal_natCast, ← EReal.coe_div, EReal.real_coe_toENNReal]

/-- General logarithmic `limsup` formula for the exponent infimum along any family of scales
tending to `0⁺`. -/
theorem iInf_eventually_le_inv_rpow_eq_limsup {α : Type*} {l : Filter α} {r : α → ℝ≥0}
    (hr : Tendsto r l (𝓝[>] 0)) (N : α → ℝ≥0∞) :
    (⨅ (d : ℝ≥0) (_ : ∀ᶠ a in l, N a ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) =
      limsup (fun a ↦ (ENNReal.log (N a) / ENNReal.log (r a : ℝ≥0∞)⁻¹).toENNReal) l := by
  have hIoo : ∀ᶠ a in l, r a ∈ Ioo (0 : ℝ≥0) 1 := hr.eventually (Ioo_mem_nhdsGT zero_lt_one)
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_nnreal_gt fun d hd ↦ iInf₂_le d ?_
    filter_upwards [hIoo, eventually_lt_of_limsup_lt hd] with a ha hlt
    exact (le_inv_rpow_iff_toENNReal_log_div_le ha.1 ha.2).2 hlt.le
  · refine ENNReal.le_of_forall_nnreal_gt fun d hd ↦ ?_
    simp only [iInf_lt_iff, exists_prop] at hd
    obtain ⟨d₀, hd₀, hlt⟩ := hd
    refine le_trans ?_ hlt.le
    rw [limsup_le_iff']
    intro y hy
    filter_upwards [hIoo, hd₀] with a ha hle
    exact ((le_inv_rpow_iff_toENNReal_log_div_le ha.1 ha.2).1 hle).trans hy.le

/-- General logarithmic `liminf` formula for the exponent infimum along any family of scales
tending to `0⁺`. -/
theorem iInf_frequently_le_inv_rpow_eq_liminf {α : Type*} {l : Filter α} {r : α → ℝ≥0}
    (hr : Tendsto r l (𝓝[>] 0)) (N : α → ℝ≥0∞) :
    (⨅ (d : ℝ≥0) (_ : ∃ᶠ a in l, N a ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) =
      liminf (fun a ↦ (ENNReal.log (N a) / ENNReal.log (r a : ℝ≥0∞)⁻¹).toENNReal) l := by
  have hIoo : ∀ᶠ a in l, r a ∈ Ioo (0 : ℝ≥0) 1 := hr.eventually (Ioo_mem_nhdsGT zero_lt_one)
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_nnreal_gt fun d hd ↦ iInf₂_le d ?_
    refine (frequently_lt_of_liminf_lt (h := hd)).mp (hIoo.mono fun a ha hlt ↦ ?_)
    exact (le_inv_rpow_iff_toENNReal_log_div_le ha.1 ha.2).2 hlt.le
  · refine ENNReal.le_of_forall_nnreal_gt fun d hd ↦ ?_
    simp only [iInf_lt_iff, exists_prop] at hd
    obtain ⟨d₀, hd₀, hlt⟩ := hd
    refine le_trans ?_ hlt.le
    rw [liminf_le_iff']
    intro y hy
    refine hd₀.mp (hIoo.mono fun a ha hle ↦ ?_)
    exact ((le_inv_rpow_iff_toENNReal_log_div_le ha.1 ha.2).1 hle).trans hy.le

/-- General `Real.log` `limsup` formula for an eventually finite `ℕ∞`-valued counting function
along any family of scales tending to `0⁺`. -/
theorem iInf_eventually_le_inv_rpow_eq_limsup_log {α : Type*} {l : Filter α} {r : α → ℝ≥0}
    (hr : Tendsto r l (𝓝[>] 0)) {N : α → ℕ∞} (hN : ∀ᶠ a in l, N a ≠ ⊤) :
    (⨅ (d : ℝ≥0) (_ : ∀ᶠ a in l, (N a : ℝ≥0∞) ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) =
      limsup (fun a ↦ ENNReal.ofReal (Real.log (N a).toNat / Real.log (r a : ℝ)⁻¹)) l := by
  rw [iInf_eventually_le_inv_rpow_eq_limsup hr fun a ↦ (N a : ℝ≥0∞)]
  refine limsup_congr ?_
  filter_upwards [hr.eventually (Ioo_mem_nhdsGT zero_lt_one), hN] with a ha hNa
  exact toENNReal_log_div_eq_ofReal_log hNa ha.1 ha.2

/-- General `Real.log` `liminf` formula for an eventually finite `ℕ∞`-valued counting function
along any family of scales tending to `0⁺`. -/
theorem iInf_frequently_le_inv_rpow_eq_liminf_log {α : Type*} {l : Filter α} {r : α → ℝ≥0}
    (hr : Tendsto r l (𝓝[>] 0)) {N : α → ℕ∞} (hN : ∀ᶠ a in l, N a ≠ ⊤) :
    (⨅ (d : ℝ≥0) (_ : ∃ᶠ a in l, (N a : ℝ≥0∞) ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) =
      liminf (fun a ↦ ENNReal.ofReal (Real.log (N a).toNat / Real.log (r a : ℝ)⁻¹)) l := by
  rw [iInf_frequently_le_inv_rpow_eq_liminf hr fun a ↦ (N a : ℝ≥0∞)]
  refine liminf_congr ?_
  filter_upwards [hr.eventually (Ioo_mem_nhdsGT zero_lt_one), hN] with a ha hNa
  exact toENNReal_log_div_eq_ofReal_log hNa ha.1 ha.2

private theorem upperBoxDim_eq_iInf {X : Type*} [PseudoEMetricSpace X] (A : Set X) :
    upperBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (coveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) :=
  le_antisymm
    (le_iInf₂ fun _ hd ↦ upperBoxDim_le_of_eventually hd)
    (ENNReal.le_of_forall_nnreal_gt fun d hd ↦
      iInf₂_le d (eventually_coveringNumber_le_of_upperBoxDim_lt hd))

private theorem lowerBoxDim_eq_iInf {X : Type*} [PseudoEMetricSpace X] (A : Set X) :
    lowerBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (coveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) :=
  le_antisymm
    (le_iInf₂ fun _ hd ↦ lowerBoxDim_le_of_frequently hd)
    (ENNReal.le_of_forall_nnreal_gt fun d hd ↦
      iInf₂_le d (frequently_coveringNumber_le_of_lowerBoxDim_lt hd))

/-- Unconditional logarithmic `limsup` formula for the upper box-counting dimension, using
`ENNReal.log`. -/
theorem upperBoxDim_eq_limsup_ennrealLog {X : Type*} [PseudoEMetricSpace X] (A : Set X) :
    upperBoxDim A =
      limsup (fun ε : ℝ≥0 ↦
        (ENNReal.log (coveringNumber ε A : ℝ≥0∞) / ENNReal.log (ε : ℝ≥0∞)⁻¹).toENNReal)
        (𝓝[>] 0) := by
  rw [upperBoxDim_eq_iInf]
  exact iInf_eventually_le_inv_rpow_eq_limsup tendsto_id fun ε ↦ (coveringNumber ε A : ℝ≥0∞)

/-- Unconditional logarithmic `liminf` formula for the lower box-counting dimension, using
`ENNReal.log`. -/
theorem lowerBoxDim_eq_liminf_ennrealLog {X : Type*} [PseudoEMetricSpace X] (A : Set X) :
    lowerBoxDim A =
      liminf (fun ε : ℝ≥0 ↦
        (ENNReal.log (coveringNumber ε A : ℝ≥0∞) / ENNReal.log (ε : ℝ≥0∞)⁻¹).toENNReal)
        (𝓝[>] 0) := by
  rw [lowerBoxDim_eq_iInf]
  exact iInf_frequently_le_inv_rpow_eq_liminf tendsto_id fun ε ↦ (coveringNumber ε A : ℝ≥0∞)

/-- For a totally bounded set `A`, the upper box-counting dimension is the `limsup` in `ℝ≥0∞` of
`log N(ε, A) / log (1 / ε)` as `ε → 0⁺`. For `A = ∅`, `Real.log 0 = 0` matches
`upperBoxDim ∅ = 0`. -/
theorem _root_.TotallyBounded.upperBoxDim_eq_limsup_log {X : Type*} [PseudoEMetricSpace X]
    {A : Set X} (hA : TotallyBounded A) :
    upperBoxDim A =
      limsup (fun ε : ℝ≥0 ↦ ENNReal.ofReal (Real.log (coveringNumber ε A).toNat /
        Real.log (ε : ℝ)⁻¹)) (𝓝[>] 0) := by
  rw [upperBoxDim_eq_iInf]
  exact iInf_eventually_le_inv_rpow_eq_limsup_log tendsto_id
    (eventually_of_mem self_mem_nhdsWithin fun (_ : ℝ≥0) hε ↦
      hA.coveringNumber_ne_top (NNReal.coe_ne_zero.1 hε.ne'))

/-- For a totally bounded set `A`, the lower box-counting dimension is the `liminf` in `ℝ≥0∞` of
`log N(ε, A) / log (1 / ε)` as `ε → 0⁺`. For `A = ∅`, `Real.log 0 = 0` matches
`lowerBoxDim ∅ = 0`. -/
theorem _root_.TotallyBounded.lowerBoxDim_eq_liminf_log {X : Type*} [PseudoEMetricSpace X]
    {A : Set X} (hA : TotallyBounded A) :
    lowerBoxDim A =
      liminf (fun ε : ℝ≥0 ↦ ENNReal.ofReal (Real.log (coveringNumber ε A).toNat /
        Real.log (ε : ℝ)⁻¹)) (𝓝[>] 0) := by
  rw [lowerBoxDim_eq_iInf]
  exact iInf_frequently_le_inv_rpow_eq_liminf_log tendsto_id
    (eventually_of_mem self_mem_nhdsWithin fun (_ : ℝ≥0) hε ↦
      hA.coveringNumber_ne_top (NNReal.coe_ne_zero.1 hε.ne'))

end Logarithmic

/-! ### Comparison lemmas for scale-counting functions -/

section Comparison

/-- Along any family of scales tending to `0⁺`, a constant-factor bound `N a ≤ C * M a` with
finite `C` compares the upper exponent infima. -/
theorem iInf_eventually_le_inv_rpow_le_of_le_const_mul {α : Type*} {l : Filter α}
    {r : α → ℝ≥0} (hr : Tendsto r l (𝓝[>] 0)) {N M : α → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ᶠ a in l, N a ≤ C * M a) :
    (⨅ (d : ℝ≥0) (_ : ∀ᶠ a in l, N a ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) ≤
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ a in l, M a ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  refine ENNReal.le_of_forall_nnreal_gt fun d hd ↦ ?_
  obtain ⟨d₀, hMd₀, hd₀d⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hd
  simp only [iInf_lt_iff, exists_prop] at hMd₀
  obtain ⟨d₁, hd₁, hd₁d₀⟩ := hMd₀
  have hlt : (d₁ : ℝ) < (d : ℝ) := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 (hd₁d₀.trans hd₀d))
  refine iInf₂_le d ?_
  filter_upwards [h, hd₁, hr.eventually (ENNReal.eventually_mul_inv_rpow_le hC hlt)] with
    a ha hMa hε
  exact ha.trans ((by gcongr : C * M a ≤ C * (r a : ℝ≥0∞)⁻¹ ^ (d₁ : ℝ)).trans hε)

/-- Along any family of scales tending to `0⁺`, a constant-factor bound `N a ≤ C * M a` with
finite `C` compares the lower exponent infima. -/
theorem iInf_frequently_le_inv_rpow_le_of_le_const_mul {α : Type*} {l : Filter α}
    {r : α → ℝ≥0} (hr : Tendsto r l (𝓝[>] 0)) {N M : α → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ᶠ a in l, N a ≤ C * M a) :
    (⨅ (d : ℝ≥0) (_ : ∃ᶠ a in l, N a ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) ≤
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ a in l, M a ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  refine ENNReal.le_of_forall_nnreal_gt fun d hd ↦ ?_
  obtain ⟨d₀, hMd₀, hd₀d⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hd
  simp only [iInf_lt_iff, exists_prop] at hMd₀
  obtain ⟨d₁, hd₁, hd₁d₀⟩ := hMd₀
  have hlt : (d₁ : ℝ) < (d : ℝ) := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 (hd₁d₀.trans hd₀d))
  refine iInf₂_le d (hd₁.mp ?_)
  filter_upwards [h, hr.eventually (ENNReal.eventually_mul_inv_rpow_le hC hlt)] with a ha hε hMa
  exact ha.trans ((by gcongr : C * M a ≤ C * (r a : ℝ≥0∞)⁻¹ ^ (d₁ : ℝ)).trans hε)

/-- A multiplicative bound `N ε ≤ C * M (a * ε)` for small `ε > 0`, with finite `C` and `a > 0`,
compares the upper exponent infima. -/
theorem iInf_eventually_le_inv_rpow_le_of_le_mul {N M : ℝ≥0 → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ∞)
    {a : ℝ≥0} (ha : 0 < a) (h : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, N ε ≤ C * M (a * ε)) :
    (⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, N ε ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) ≤
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, M ε ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  refine ENNReal.le_of_forall_nnreal_gt fun d hd ↦ ?_
  obtain ⟨d₀, hMd₀, hd₀d⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hd
  simp only [iInf_lt_iff, exists_prop] at hMd₀
  obtain ⟨d₁, hd₁, hd₁d₀⟩ := hMd₀
  have hlt : (d₁ : ℝ) < (d : ℝ) := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 (hd₁d₀.trans hd₀d))
  have hC' : C * (a : ℝ≥0∞)⁻¹ ^ (d₁ : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg d₁.coe_nonneg
      (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 ha.ne')))
  refine iInf₂_le d ?_
  filter_upwards [h, (tendsto_const_mul_nhdsGT_zero ha).eventually hd₁,
    ENNReal.eventually_mul_inv_rpow_le hC' hlt] with ε hε hMε hpow
  calc N ε ≤ C * ((a * ε : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₁ : ℝ) :=
        hε.trans (by gcongr)
    _ = C * (a : ℝ≥0∞)⁻¹ ^ (d₁ : ℝ) * (ε : ℝ≥0∞)⁻¹ ^ (d₁ : ℝ) := by
        rw [ENNReal.coe_mul, ENNReal.mul_inv (.inl (ENNReal.coe_ne_zero.2 ha.ne'))
          (.inl ENNReal.coe_ne_top), ENNReal.mul_rpow_of_nonneg _ _ d₁.coe_nonneg, mul_assoc]
    _ ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) := hpow

/-- A multiplicative bound `N ε ≤ C * M (a * ε)` for small `ε > 0`, with finite `C` and `a > 0`,
compares the lower exponent infima. -/
theorem iInf_frequently_le_inv_rpow_le_of_le_mul {N M : ℝ≥0 → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ∞)
    {a : ℝ≥0} (ha : 0 < a) (h : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, N ε ≤ C * M (a * ε)) :
    (⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, N ε ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) ≤
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, M ε ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  refine ENNReal.le_of_forall_nnreal_gt fun d hd ↦ ?_
  obtain ⟨d₀, hMd₀, hd₀d⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hd
  simp only [iInf_lt_iff, exists_prop] at hMd₀
  obtain ⟨d₁, hd₁, hd₁d₀⟩ := hMd₀
  have hlt : (d₁ : ℝ) < (d : ℝ) := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 (hd₁d₀.trans hd₀d))
  have hC' : C * (a : ℝ≥0∞)⁻¹ ^ (d₁ : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg d₁.coe_nonneg
      (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 ha.ne')))
  have hfreq : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, M (a * ε) ≤ ((a * ε : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₁ : ℝ) :=
    (tendsto_const_mul_nhdsGT_zero (inv_pos.2 ha)).frequently
      (p := fun ε : ℝ≥0 ↦ M (a * ε) ≤ ((a * ε : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₁ : ℝ))
      (by simpa [mul_inv_cancel_left₀ ha.ne'] using hd₁)
  refine iInf₂_le d (hfreq.mp ?_)
  filter_upwards [h, ENNReal.eventually_mul_inv_rpow_le hC' hlt] with ε hε hpow hMε
  calc N ε ≤ C * ((a * ε : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₁ : ℝ) :=
        hε.trans (by gcongr)
    _ = C * (a : ℝ≥0∞)⁻¹ ^ (d₁ : ℝ) * (ε : ℝ≥0∞)⁻¹ ^ (d₁ : ℝ) := by
        rw [ENNReal.coe_mul, ENNReal.mul_inv (.inl (ENNReal.coe_ne_zero.2 ha.ne'))
          (.inl ENNReal.coe_ne_top), ENNReal.mul_rpow_of_nonneg _ _ d₁.coe_nonneg, mul_assoc]
    _ ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) := hpow

end Comparison

/-! ### Equivalent covering and packing schemes -/

section CountingSchemes

variable {X : Type*} [PseudoEMetricSpace X]

/-- The upper box-counting dimension is unchanged when the internal covering number is replaced by
the external covering number. -/
theorem upperBoxDim_eq_iInf_externalCoveringNumber (A : Set X) :
    upperBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (externalCoveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  rw [upperBoxDim_eq_iInf]
  refine le_antisymm
    (iInf_eventually_le_inv_rpow_le_of_le_mul (C := 1) ENNReal.one_ne_top (a := 2⁻¹) (by positivity)
      (Eventually.of_forall fun ε ↦ by
        simpa [mul_comm, ← div_eq_mul_inv, mul_div_cancel₀] using
          ENat.toENNReal_le.2 (coveringNumber_two_mul_le_externalCoveringNumber (ε / 2) A)))
    (iInf_eventually_le_inv_rpow_le_of_le_const_mul tendsto_id (C := 1) ENNReal.one_ne_top
      (Eventually.of_forall fun ε ↦ by
        simpa using ENat.toENNReal_le.2 (externalCoveringNumber_le_coveringNumber ε A)))

/-- The lower box-counting dimension is unchanged when the internal covering number is replaced by
the external covering number. -/
theorem lowerBoxDim_eq_iInf_externalCoveringNumber (A : Set X) :
    lowerBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (externalCoveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  rw [lowerBoxDim_eq_iInf]
  refine le_antisymm
    (iInf_frequently_le_inv_rpow_le_of_le_mul (C := 1) ENNReal.one_ne_top (a := 2⁻¹) (by positivity)
      (Eventually.of_forall fun ε ↦ by
        simpa [mul_comm, ← div_eq_mul_inv, mul_div_cancel₀] using
          ENat.toENNReal_le.2 (coveringNumber_two_mul_le_externalCoveringNumber (ε / 2) A)))
    (iInf_frequently_le_inv_rpow_le_of_le_const_mul tendsto_id (C := 1) ENNReal.one_ne_top
      (Eventually.of_forall fun ε ↦ by
        simpa using ENat.toENNReal_le.2 (externalCoveringNumber_le_coveringNumber ε A)))

/-- The upper box-counting dimension is unchanged when the covering number is replaced by the
packing number. -/
theorem upperBoxDim_eq_iInf_packingNumber (A : Set X) :
    upperBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (packingNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  rw [upperBoxDim_eq_iInf]
  refine le_antisymm
    (iInf_eventually_le_inv_rpow_le_of_le_const_mul tendsto_id (C := 1) ENNReal.one_ne_top
      (Eventually.of_forall fun ε ↦ by
        simpa using ENat.toENNReal_le.2 (coveringNumber_le_packingNumber ε A)))
    (iInf_eventually_le_inv_rpow_le_of_le_mul (C := 1) ENNReal.one_ne_top (a := 2⁻¹) (by positivity)
      (Eventually.of_forall fun ε ↦ by
        have h := (packingNumber_two_mul_le_externalCoveringNumber (ε / 2) A).trans
          (externalCoveringNumber_le_coveringNumber (ε / 2) A)
        simpa [mul_comm, ← div_eq_mul_inv, mul_div_cancel₀] using ENat.toENNReal_le.2 h))

/-- The lower box-counting dimension is unchanged when the covering number is replaced by the
packing number. -/
theorem lowerBoxDim_eq_iInf_packingNumber (A : Set X) :
    lowerBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (packingNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  rw [lowerBoxDim_eq_iInf]
  refine le_antisymm
    (iInf_frequently_le_inv_rpow_le_of_le_const_mul tendsto_id (C := 1) ENNReal.one_ne_top
      (Eventually.of_forall fun ε ↦ by
        simpa using ENat.toENNReal_le.2 (coveringNumber_le_packingNumber ε A)))
    (iInf_frequently_le_inv_rpow_le_of_le_mul (C := 1) ENNReal.one_ne_top (a := 2⁻¹) (by positivity)
      (Eventually.of_forall fun ε ↦ by
        have h := (packingNumber_two_mul_le_externalCoveringNumber (ε / 2) A).trans
          (externalCoveringNumber_le_coveringNumber (ε / 2) A)
        simpa [mul_comm, ← div_eq_mul_inv, mul_div_cancel₀] using ENat.toENNReal_le.2 h))

/-- The upper box-counting dimension is unchanged when the covering number is replaced by the
minimum number of sets of extended diameter at most `ε` covering `A`. -/
theorem upperBoxDim_eq_iInf_diamCoverNumber (A : Set X) :
    upperBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (diamCoverNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  rw [upperBoxDim_eq_iInf]
  refine le_antisymm
    (iInf_eventually_le_inv_rpow_le_of_le_const_mul tendsto_id (C := 1) ENNReal.one_ne_top
      (Eventually.of_forall fun ε ↦ by
        simpa using ENat.toENNReal_le.2 (coveringNumber_le_diamCoverNumber ε A)))
    (iInf_eventually_le_inv_rpow_le_of_le_mul (C := 1) ENNReal.one_ne_top (a := 2⁻¹) (by positivity)
      (Eventually.of_forall fun ε ↦ by
        have h := (diamCoverNumber_two_mul_le_externalCoveringNumber (ε / 2) A).trans
          (externalCoveringNumber_le_coveringNumber (ε / 2) A)
        simpa [mul_comm, ← div_eq_mul_inv, mul_div_cancel₀] using ENat.toENNReal_le.2 h))

/-- The lower box-counting dimension is unchanged when the covering number is replaced by the
minimum number of sets of extended diameter at most `ε` covering `A`. -/
theorem lowerBoxDim_eq_iInf_diamCoverNumber (A : Set X) :
    lowerBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (diamCoverNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  rw [lowerBoxDim_eq_iInf]
  refine le_antisymm
    (iInf_frequently_le_inv_rpow_le_of_le_const_mul tendsto_id (C := 1) ENNReal.one_ne_top
      (Eventually.of_forall fun ε ↦ by
        simpa using ENat.toENNReal_le.2 (coveringNumber_le_diamCoverNumber ε A)))
    (iInf_frequently_le_inv_rpow_le_of_le_mul (C := 1) ENNReal.one_ne_top (a := 2⁻¹) (by positivity)
      (Eventually.of_forall fun ε ↦ by
        have h := (diamCoverNumber_two_mul_le_externalCoveringNumber (ε / 2) A).trans
          (externalCoveringNumber_le_coveringNumber (ε / 2) A)
        simpa [mul_comm, ← div_eq_mul_inv, mul_div_cancel₀] using ENat.toENNReal_le.2 h))

end CountingSchemes

/-! ### Geometric sequences of scales -/

section Geometric

variable {X : Type*} [PseudoEMetricSpace X]

/-- A geometric sequence `c * ρ ^ k` with `0 < c` and `0 < ρ < 1` tends to `0` from the right. -/
private theorem tendsto_mul_pow_nhdsGT_zero {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    Tendsto (fun k : ℕ ↦ c * ρ ^ k) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2
    ⟨by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ₁).const_mul c,
      Eventually.of_forall fun k ↦ mem_Ioi.2 (mul_pos hc (pow_pos hρ₀ k))⟩

/-- The upper box-counting dimension is unchanged when the scale `ε` is restricted to a geometric
sequence `c * ρ ^ k` with `0 < c` and `0 < ρ < 1`. -/
theorem upperBoxDim_eq_iInf_geometric (A : Set X) {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) :
    upperBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ k : ℕ in atTop,
        (coveringNumber (c * ρ ^ k) A : ℝ≥0∞) ≤ ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ)),
        (d : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun d hd ↦
      upperBoxDim_le_of_eventually_geometric_le_mul hc hρ₀ hρ₁ ENNReal.one_ne_top ?_
    simpa using hd
  · refine ENNReal.le_of_forall_nnreal_gt fun d hd ↦ iInf₂_le d ?_
    exact (tendsto_mul_pow_nhdsGT_zero hc hρ₀ hρ₁).eventually
      (eventually_coveringNumber_le_of_upperBoxDim_lt hd)

/-- The lower box-counting dimension is unchanged when the scale `ε` is restricted to a geometric
sequence `c * ρ ^ k` with `0 < c` and `0 < ρ < 1`. -/
theorem lowerBoxDim_eq_iInf_geometric (A : Set X) {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) :
    lowerBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ k : ℕ in atTop,
        (coveringNumber (c * ρ ^ k) A : ℝ≥0∞) ≤ ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ)),
        (d : ℝ≥0∞) := by
  have hlim := tendsto_mul_pow_nhdsGT_zero hc hρ₀ hρ₁
  refine le_antisymm
    (le_iInf₂ fun d hd ↦ lowerBoxDim_le_of_frequently (hlim.frequently hd))
    (ENNReal.le_of_forall_nnreal_gt fun d hd ↦ ?_)
  obtain ⟨d₀, hAd₀, hd₀d⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hd
  have hρfin : (ρ : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg d₀.coe_nonneg
      (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 hρ₀.ne'))
  have hlt : (d₀ : ℝ) < (d : ℝ) := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hd₀d)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
    (hlim.eventually (ENNReal.eventually_mul_inv_rpow_le hρfin hlt))
  refine iInf₂_le d (frequently_atTop.2 fun M ↦ ?_)
  set M' := max M K₀
  have hfreq := (frequently_coveringNumber_le_of_lowerBoxDim_lt hAd₀).and_eventually
    (Ioo_mem_nhdsGT (mul_pos hc (pow_pos hρ₀ M')))
  obtain ⟨ε, hεN, hε₀, hε⟩ := hfreq.exists
  obtain ⟨k, hk₁, hk₂⟩ := exists_nat_pow_near_of_lt_one (x := ε / c) (div_pos hε₀ hc)
    ((div_lt_iff₀' hc).2 (hε.trans_le (mul_le_mul_right (pow_le_one₀ hρ₀.le hρ₁.le) c))).le hρ₀ hρ₁
  rw [lt_div_iff₀' hc] at hk₁
  rw [div_le_iff₀' hc] at hk₂
  have hM'k : M' ≤ k := by
    have hpow := (pow_lt_pow_iff_right_of_lt_one₀ hρ₀ hρ₁).1
      (lt_of_mul_lt_mul_left (hk₁.trans hε) hc.le)
    omega
  refine ⟨k, (le_max_left M K₀).trans hM'k, ?_⟩
  have hinv : (ε : ℝ≥0∞)⁻¹ ≤ (ρ : ℝ≥0∞)⁻¹ * ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (.inr ENNReal.coe_ne_top) (.inl ENNReal.coe_ne_top), ← ENNReal.coe_mul]
    refine ENNReal.inv_le_inv.2 (ENNReal.coe_le_coe.2 ?_)
    calc ρ * (c * ρ ^ k) = c * ρ ^ (k + 1) := by ring
      _ ≤ ε := hk₁.le
  calc (coveringNumber (c * ρ ^ k) A : ℝ≥0∞)
      ≤ coveringNumber ε A := ENat.toENNReal_le.2 (coveringNumber_anti hk₂)
    _ ≤ (ε : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) := hεN
    _ ≤ ((ρ : ℝ≥0∞)⁻¹ * ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹) ^ (d₀ : ℝ) := by gcongr
    _ = (ρ : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) * ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ d₀.coe_nonneg
    _ ≤ ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) := hK₀ k ((le_max_right M K₀).trans hM'k)

/-- Logarithmic `limsup` formula for the upper box-counting dimension of a totally bounded set
along a geometric sequence of scales `c * ρ ^ k` (`0 < c`, `0 < ρ < 1`). -/
theorem _root_.TotallyBounded.upperBoxDim_eq_limsup_log_geometric {A : Set X}
    (hA : TotallyBounded A) {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    upperBoxDim A =
      limsup (fun k : ℕ ↦ ENNReal.ofReal
        (Real.log (coveringNumber (c * ρ ^ k) A).toNat / Real.log ((c * ρ ^ k : ℝ≥0) : ℝ)⁻¹))
        atTop := by
  rw [upperBoxDim_eq_iInf_geometric A hc hρ₀ hρ₁]
  exact iInf_eventually_le_inv_rpow_eq_limsup_log (tendsto_mul_pow_nhdsGT_zero hc hρ₀ hρ₁)
    (Eventually.of_forall fun k ↦ hA.coveringNumber_ne_top (mul_pos hc (pow_pos hρ₀ k)).ne')

/-- Logarithmic `liminf` formula for the lower box-counting dimension of a totally bounded set
along a geometric sequence of scales `c * ρ ^ k` (`0 < c`, `0 < ρ < 1`). -/
theorem _root_.TotallyBounded.lowerBoxDim_eq_liminf_log_geometric {A : Set X}
    (hA : TotallyBounded A) {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    lowerBoxDim A =
      liminf (fun k : ℕ ↦ ENNReal.ofReal
        (Real.log (coveringNumber (c * ρ ^ k) A).toNat / Real.log ((c * ρ ^ k : ℝ≥0) : ℝ)⁻¹))
        atTop := by
  rw [lowerBoxDim_eq_iInf_geometric A hc hρ₀ hρ₁]
  exact iInf_frequently_le_inv_rpow_eq_liminf_log (tendsto_mul_pow_nhdsGT_zero hc hρ₀ hρ₁)
    (Eventually.of_forall fun k ↦ hA.coveringNumber_ne_top (mul_pos hc (pow_pos hρ₀ k)).ne')

end Geometric

/-! ### Grid-cube characterizations in `ι → ℝ` -/

section GridCube

variable {ι : Type*} [Fintype ι]

/-- In `ι → ℝ` with finite `ι`, the upper box-counting dimension is unchanged when the covering
number is replaced by the grid-cube count `TauCeti.gridCubeCount`. -/
theorem upperBoxDim_eq_iInf_gridCubeCount (A : Set (ι → ℝ)) :
    upperBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (gridCubeCount ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  rw [upperBoxDim_eq_iInf]
  have hC : ((3 ^ Fintype.card ι : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  refine le_antisymm
    (iInf_eventually_le_inv_rpow_le_of_le_const_mul tendsto_id (C := 1) ENNReal.one_ne_top
      (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ by
        simpa using ENat.toENNReal_le.2 (coveringNumber_le_gridCubeCount hε A)))
    (iInf_eventually_le_inv_rpow_le_of_le_const_mul tendsto_id hC
      (Eventually.of_forall fun ε ↦ by
        have h : gridCubeCount ε A ≤ 3 ^ Fintype.card ι * coveringNumber ε A :=
          (gridCubeCount_le_three_pow_mul_externalCoveringNumber ε A).trans
            (mul_le_mul' le_rfl (externalCoveringNumber_le_coveringNumber ε A))
        simpa using ENat.toENNReal_le.2 h))

/-- In `ι → ℝ` with finite `ι`, the lower box-counting dimension is unchanged when the covering
number is replaced by the grid-cube count `TauCeti.gridCubeCount`. -/
theorem lowerBoxDim_eq_iInf_gridCubeCount (A : Set (ι → ℝ)) :
    lowerBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (gridCubeCount ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  rw [lowerBoxDim_eq_iInf]
  have hC : ((3 ^ Fintype.card ι : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  refine le_antisymm
    (iInf_frequently_le_inv_rpow_le_of_le_const_mul tendsto_id (C := 1) ENNReal.one_ne_top
      (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ by
        simpa using ENat.toENNReal_le.2 (coveringNumber_le_gridCubeCount hε A)))
    (iInf_frequently_le_inv_rpow_le_of_le_const_mul tendsto_id hC
      (Eventually.of_forall fun ε ↦ by
        have h : gridCubeCount ε A ≤ 3 ^ Fintype.card ι * coveringNumber ε A :=
          (gridCubeCount_le_three_pow_mul_externalCoveringNumber ε A).trans
            (mul_le_mul' le_rfl (externalCoveringNumber_le_coveringNumber ε A))
        simpa using ENat.toENNReal_le.2 h))

/-- In `ι → ℝ` with finite `ι`, the upper box-counting dimension is computed by grid-cube counts
along any geometric sequence of side lengths `c * ρ ^ k` (`0 < c`, `0 < ρ < 1`). -/
theorem upperBoxDim_eq_iInf_gridCubeCount_geometric (A : Set (ι → ℝ)) {c ρ : ℝ≥0} (hc : 0 < c)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    upperBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ k : ℕ in atTop,
        (gridCubeCount (c * ρ ^ k) A : ℝ≥0∞) ≤ ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ)),
        (d : ℝ≥0∞) := by
  rw [upperBoxDim_eq_iInf_geometric A hc hρ₀ hρ₁]
  have hlim := tendsto_mul_pow_nhdsGT_zero hc hρ₀ hρ₁
  have hC : ((3 ^ Fintype.card ι : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  refine le_antisymm
    (iInf_eventually_le_inv_rpow_le_of_le_const_mul hlim (C := 1) ENNReal.one_ne_top
      (Eventually.of_forall fun k ↦ by
        simpa using ENat.toENNReal_le.2
          (coveringNumber_le_gridCubeCount (mul_pos hc (pow_pos hρ₀ k)) A)))
    (iInf_eventually_le_inv_rpow_le_of_le_const_mul hlim hC
      (Eventually.of_forall fun k ↦ by
        have h : gridCubeCount (c * ρ ^ k) A ≤
            3 ^ Fintype.card ι * coveringNumber (c * ρ ^ k) A :=
          (gridCubeCount_le_three_pow_mul_externalCoveringNumber (c * ρ ^ k) A).trans
            (mul_le_mul' le_rfl (externalCoveringNumber_le_coveringNumber (c * ρ ^ k) A))
        simpa using ENat.toENNReal_le.2 h))

/-- In `ι → ℝ` with finite `ι`, the lower box-counting dimension is computed by grid-cube counts
along any geometric sequence of side lengths `c * ρ ^ k` (`0 < c`, `0 < ρ < 1`). -/
theorem lowerBoxDim_eq_iInf_gridCubeCount_geometric (A : Set (ι → ℝ)) {c ρ : ℝ≥0} (hc : 0 < c)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    lowerBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ k : ℕ in atTop,
        (gridCubeCount (c * ρ ^ k) A : ℝ≥0∞) ≤ ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ)),
        (d : ℝ≥0∞) := by
  rw [lowerBoxDim_eq_iInf_geometric A hc hρ₀ hρ₁]
  have hlim := tendsto_mul_pow_nhdsGT_zero hc hρ₀ hρ₁
  have hC : ((3 ^ Fintype.card ι : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  refine le_antisymm
    (iInf_frequently_le_inv_rpow_le_of_le_const_mul hlim (C := 1) ENNReal.one_ne_top
      (Eventually.of_forall fun k ↦ by
        simpa using ENat.toENNReal_le.2
          (coveringNumber_le_gridCubeCount (mul_pos hc (pow_pos hρ₀ k)) A)))
    (iInf_frequently_le_inv_rpow_le_of_le_const_mul hlim hC
      (Eventually.of_forall fun k ↦ by
        have h : gridCubeCount (c * ρ ^ k) A ≤
            3 ^ Fintype.card ι * coveringNumber (c * ρ ^ k) A :=
          (gridCubeCount_le_three_pow_mul_externalCoveringNumber (c * ρ ^ k) A).trans
            (mul_le_mul' le_rfl (externalCoveringNumber_le_coveringNumber (c * ρ ^ k) A))
        simpa using ENat.toENNReal_le.2 h))

/-- Logarithmic `limsup` formula for the upper box-counting dimension of a totally bounded subset
of `ι → ℝ` using grid-cube counts of side length `ε`. -/
theorem _root_.TotallyBounded.upperBoxDim_eq_limsup_log_gridCubeCount {A : Set (ι → ℝ)}
    (hA : TotallyBounded A) :
    upperBoxDim A =
      limsup (fun ε : ℝ≥0 ↦ ENNReal.ofReal (Real.log (gridCubeCount ε A).toNat /
        Real.log (ε : ℝ)⁻¹)) (𝓝[>] 0) := by
  rw [upperBoxDim_eq_iInf_gridCubeCount A]
  exact iInf_eventually_le_inv_rpow_eq_limsup_log tendsto_id
    (eventually_of_mem self_mem_nhdsWithin fun (_ : ℝ≥0) hε ↦
      hA.gridCubeCount_ne_top (NNReal.coe_ne_zero.1 hε.ne'))

/-- Logarithmic `liminf` formula for the lower box-counting dimension of a totally bounded subset
of `ι → ℝ` using grid-cube counts of side length `ε`. -/
theorem _root_.TotallyBounded.lowerBoxDim_eq_liminf_log_gridCubeCount {A : Set (ι → ℝ)}
    (hA : TotallyBounded A) :
    lowerBoxDim A =
      liminf (fun ε : ℝ≥0 ↦ ENNReal.ofReal (Real.log (gridCubeCount ε A).toNat /
        Real.log (ε : ℝ)⁻¹)) (𝓝[>] 0) := by
  rw [lowerBoxDim_eq_iInf_gridCubeCount A]
  exact iInf_frequently_le_inv_rpow_eq_liminf_log tendsto_id
    (eventually_of_mem self_mem_nhdsWithin fun (_ : ℝ≥0) hε ↦
      hA.gridCubeCount_ne_top (NNReal.coe_ne_zero.1 hε.ne'))

end GridCube

end TauCeti
