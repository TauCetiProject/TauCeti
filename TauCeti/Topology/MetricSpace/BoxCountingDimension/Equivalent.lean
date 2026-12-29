/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import TauCeti.Topology.MetricSpace.BoxCountingDimension
public import TauCeti.Topology.MetricSpace.CoveringNumbers
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.GrowthExponent
import TauCeti.Data.ENat.ENNReal
import TauCeti.Topology.Algebra.Order.Field

/-!
# Logarithmic and equivalent characterizations of box-counting dimensions

This file gives the logarithmic limit formulas for the upper and lower box-counting dimensions
and shows that neither dimension changes when the internal covering number
`Metric.coveringNumber` is replaced by:

* the external covering number `Metric.externalCoveringNumber`,
* the packing number `Metric.packingNumber`,
* the minimum cardinality of a cover by sets of extended diameter at most `ε`
  (`TauCeti.diamCoveringNumber`),
* evaluation along a geometric sequence of scales `c * ρ ^ k` with `0 < c` and `0 < ρ < 1`, or
* in `ι → ℝ` with finite `ι`, the grid-cube count `TauCeti.gridCubeCount` (for `ε > 0`, the
  number of half-open grid cubes of side `ε` meeting the set), either as `ε → 0⁺` or along a
  geometric sequence.

The general logarithmic identities live in
`TauCeti/Analysis/SpecialFunctions/Log/ENNRealLog/Basic.lean` and the general exponent-comparison
lemmas live in `TauCeti/Analysis/SpecialFunctions/Pow/GrowthExponent.lean`.

## Main results

* `Set.upperBoxDim_eq_limsup_ennrealLog` and `Set.lowerBoxDim_eq_liminf_ennrealLog`:
  unconditional logarithmic formulas via `ENNReal.log`.
* `TotallyBounded.upperBoxDim_eq_limsup_log` and `TotallyBounded.lowerBoxDim_eq_liminf_log`:
  the classical `Real.log` formulas for totally bounded sets.
* `Set.upperBoxDim_eq_iInf_externalCoveringNumber`,
  `Set.lowerBoxDim_eq_iInf_externalCoveringNumber`,
  `Set.upperBoxDim_eq_iInf_packingNumber`, `Set.lowerBoxDim_eq_iInf_packingNumber`,
  `Set.upperBoxDim_eq_iInf_diamCoveringNumber`, `Set.lowerBoxDim_eq_iInf_diamCoveringNumber`:
  invariance under changing the covering or packing scheme.
* `Set.upperBoxDim_eq_iInf_geometric`, `Set.lowerBoxDim_eq_iInf_geometric`,
  `TotallyBounded.upperBoxDim_eq_limsup_log_geometric`,
  `TotallyBounded.lowerBoxDim_eq_liminf_log_geometric`: restriction to geometric sequences of
  scales `c * ρ ^ k`.
* `Filter.Tendsto.iInf_eventually_coveringNumber_eq_gridCubeCount` and
  `Filter.Tendsto.iInf_frequently_coveringNumber_eq_gridCubeCount`: invariance of exponent infima
  between `Metric.coveringNumber` and `TauCeti.gridCubeCount` along any scale family tending to
  `0⁺`.
* `Set.upperBoxDim_eq_iInf_gridCubeCount`, `Set.lowerBoxDim_eq_iInf_gridCubeCount`,
  `Set.upperBoxDim_eq_iInf_gridCubeCount_geometric`,
  `Set.lowerBoxDim_eq_iInf_gridCubeCount_geometric`,
  `TotallyBounded.upperBoxDim_eq_limsup_log_gridCubeCount`,
  `TotallyBounded.lowerBoxDim_eq_liminf_log_gridCubeCount`,
  `TotallyBounded.upperBoxDim_eq_limsup_log_gridCubeCount_geometric`,
  `TotallyBounded.lowerBoxDim_eq_liminf_log_gridCubeCount_geometric`: grid-cube characterizations
  in `ι → ℝ` for finite `ι`.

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

/-- Unconditional logarithmic `limsup` formula for the upper box-counting dimension, using
`ENNReal.log`. -/
theorem _root_.Set.upperBoxDim_eq_limsup_ennrealLog {X : Type*} [PseudoEMetricSpace X]
    (A : Set X) :
    upperBoxDim A =
      limsup (fun ε : ℝ≥0 ↦
        (ENNReal.log (coveringNumber ε A : ℝ≥0∞) / ENNReal.log (ε : ℝ≥0∞)⁻¹).toENNReal)
        (𝓝[>] 0) := by
  rw [A.upperBoxDim_def]
  exact Filter.Eventually.iInf_eventually_le_inv_rpow_eq_limsup (Ioo_mem_nhdsGT zero_lt_one)
    fun ε ↦ (coveringNumber ε A : ℝ≥0∞)

/-- Unconditional logarithmic `liminf` formula for the lower box-counting dimension, using
`ENNReal.log`. -/
theorem _root_.Set.lowerBoxDim_eq_liminf_ennrealLog {X : Type*} [PseudoEMetricSpace X]
    (A : Set X) :
    lowerBoxDim A =
      liminf (fun ε : ℝ≥0 ↦
        (ENNReal.log (coveringNumber ε A : ℝ≥0∞) / ENNReal.log (ε : ℝ≥0∞)⁻¹).toENNReal)
        (𝓝[>] 0) := by
  rw [A.lowerBoxDim_def]
  exact Filter.Eventually.iInf_frequently_le_inv_rpow_eq_liminf (Ioo_mem_nhdsGT zero_lt_one)
    fun ε ↦ (coveringNumber ε A : ℝ≥0∞)

/-- For a totally bounded set `A`, the upper box-counting dimension is the `limsup` in `ℝ≥0∞` of
`log N(ε, A) / log (1 / ε)` as `ε → 0⁺`. For `A = ∅`, `Real.log 0 = 0` matches
`upperBoxDim ∅ = 0`. -/
theorem _root_.TotallyBounded.upperBoxDim_eq_limsup_log {X : Type*} [PseudoEMetricSpace X]
    {A : Set X} (hA : TotallyBounded A) :
    upperBoxDim A =
      limsup (fun ε : ℝ≥0 ↦ ENNReal.ofReal (Real.log (coveringNumber ε A).toNat /
        Real.log (ε : ℝ)⁻¹)) (𝓝[>] 0) := by
  rw [A.upperBoxDim_def]
  simpa only [ENat.toReal_toENNReal] using
    Filter.Eventually.iInf_eventually_le_inv_rpow_eq_limsup_log (Ioo_mem_nhdsGT zero_lt_one)
      (N := fun ε ↦ (coveringNumber ε A : ℝ≥0∞))
      (eventually_of_mem self_mem_nhdsWithin fun (_ : ℝ≥0) hε ↦
        ENat.toENNReal_ne_top.2 (hA.coveringNumber_ne_top (mem_Ioi.mp hε).ne'))

/-- For a totally bounded set `A`, the lower box-counting dimension is the `liminf` in `ℝ≥0∞` of
`log N(ε, A) / log (1 / ε)` as `ε → 0⁺`. For `A = ∅`, `Real.log 0 = 0` matches
`lowerBoxDim ∅ = 0`. -/
theorem _root_.TotallyBounded.lowerBoxDim_eq_liminf_log {X : Type*} [PseudoEMetricSpace X]
    {A : Set X} (hA : TotallyBounded A) :
    lowerBoxDim A =
      liminf (fun ε : ℝ≥0 ↦ ENNReal.ofReal (Real.log (coveringNumber ε A).toNat /
        Real.log (ε : ℝ)⁻¹)) (𝓝[>] 0) := by
  rw [A.lowerBoxDim_def]
  simpa only [ENat.toReal_toENNReal] using
    Filter.Eventually.iInf_frequently_le_inv_rpow_eq_liminf_log (Ioo_mem_nhdsGT zero_lt_one)
      (N := fun ε ↦ (coveringNumber ε A : ℝ≥0∞))
      (eventually_of_mem self_mem_nhdsWithin fun (_ : ℝ≥0) hε ↦
        ENat.toENNReal_ne_top.2 (hA.coveringNumber_ne_top (mem_Ioi.mp hε).ne'))

end Logarithmic

/-! ### Equivalent covering and packing schemes -/

section CountingSchemes

variable {X : Type*} [PseudoEMetricSpace X]

/-- The upper box-counting dimension is unchanged when the internal covering number is replaced by
the external covering number. -/
theorem _root_.Set.upperBoxDim_eq_iInf_externalCoveringNumber (A : Set X) :
    upperBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (externalCoveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  rw [A.upperBoxDim_def]
  exact (iInf_eventually_le_inv_rpow_eq_of_le_of_mul_le two_pos
    (Eventually.of_forall fun ε ↦
      ENat.toENNReal_le.2 (externalCoveringNumber_le_coveringNumber ε A))
    (Eventually.of_forall fun ε ↦
      ENat.toENNReal_le.2 (coveringNumber_two_mul_le_externalCoveringNumber ε A))).symm

/-- The lower box-counting dimension is unchanged when the internal covering number is replaced by
the external covering number. -/
theorem _root_.Set.lowerBoxDim_eq_iInf_externalCoveringNumber (A : Set X) :
    lowerBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (externalCoveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  rw [A.lowerBoxDim_def]
  exact (iInf_frequently_le_inv_rpow_eq_of_le_of_mul_le two_pos
    (Eventually.of_forall fun ε ↦
      ENat.toENNReal_le.2 (externalCoveringNumber_le_coveringNumber ε A))
    (Eventually.of_forall fun ε ↦
      ENat.toENNReal_le.2 (coveringNumber_two_mul_le_externalCoveringNumber ε A))).symm

/-- The upper box-counting dimension is unchanged when the covering number is replaced by the
packing number. -/
theorem _root_.Set.upperBoxDim_eq_iInf_packingNumber (A : Set X) :
    upperBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (packingNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  rw [A.upperBoxDim_def]
  exact iInf_eventually_le_inv_rpow_eq_of_le_of_mul_le two_pos
    (Eventually.of_forall fun ε ↦ ENat.toENNReal_le.2 (coveringNumber_le_packingNumber ε A))
    (Eventually.of_forall fun ε ↦ ENat.toENNReal_le.2
      ((packingNumber_two_mul_le_externalCoveringNumber ε A).trans
        (externalCoveringNumber_le_coveringNumber ε A)))

/-- The lower box-counting dimension is unchanged when the covering number is replaced by the
packing number. -/
theorem _root_.Set.lowerBoxDim_eq_iInf_packingNumber (A : Set X) :
    lowerBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (packingNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  rw [A.lowerBoxDim_def]
  exact iInf_frequently_le_inv_rpow_eq_of_le_of_mul_le two_pos
    (Eventually.of_forall fun ε ↦ ENat.toENNReal_le.2 (coveringNumber_le_packingNumber ε A))
    (Eventually.of_forall fun ε ↦ ENat.toENNReal_le.2
      ((packingNumber_two_mul_le_externalCoveringNumber ε A).trans
        (externalCoveringNumber_le_coveringNumber ε A)))

/-- The upper box-counting dimension is unchanged when the covering number is replaced by the
minimum number of sets of extended diameter at most `ε` covering `A`. -/
theorem _root_.Set.upperBoxDim_eq_iInf_diamCoveringNumber (A : Set X) :
    upperBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (diamCoveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  rw [A.upperBoxDim_def]
  exact iInf_eventually_le_inv_rpow_eq_of_le_of_mul_le two_pos
    (Eventually.of_forall fun ε ↦ ENat.toENNReal_le.2 (coveringNumber_le_diamCoveringNumber ε A))
    (Eventually.of_forall fun ε ↦ ENat.toENNReal_le.2
      ((diamCoveringNumber_two_mul_le_externalCoveringNumber ε A).trans
        (externalCoveringNumber_le_coveringNumber ε A)))

/-- The lower box-counting dimension is unchanged when the covering number is replaced by the
minimum number of sets of extended diameter at most `ε` covering `A`. -/
theorem _root_.Set.lowerBoxDim_eq_iInf_diamCoveringNumber (A : Set X) :
    lowerBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (diamCoveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  rw [A.lowerBoxDim_def]
  exact iInf_frequently_le_inv_rpow_eq_of_le_of_mul_le two_pos
    (Eventually.of_forall fun ε ↦ ENat.toENNReal_le.2 (coveringNumber_le_diamCoveringNumber ε A))
    (Eventually.of_forall fun ε ↦ ENat.toENNReal_le.2
      ((diamCoveringNumber_two_mul_le_externalCoveringNumber ε A).trans
        (externalCoveringNumber_le_coveringNumber ε A)))

end CountingSchemes

/-! ### Geometric sequences of scales -/

section Geometric

variable {X : Type*} [PseudoEMetricSpace X]

/-- The upper box-counting dimension is unchanged when the scale `ε` is restricted to a geometric
sequence `c * ρ ^ k` with `0 < c` and `0 < ρ < 1`. -/
theorem _root_.Set.upperBoxDim_eq_iInf_geometric (A : Set X) {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) :
    upperBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ k : ℕ in atTop,
        (coveringNumber (c * ρ ^ k) A : ℝ≥0∞) ≤ ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ)),
        (d : ℝ≥0∞) := by
  rw [A.upperBoxDim_def]
  exact Antitone.iInf_eventually_le_inv_rpow_eq_geometric
    (fun _ _ h ↦ ENat.toENNReal_le.2 (coveringNumber_anti h)) hc hρ₀ hρ₁

/-- The lower box-counting dimension is unchanged when the scale `ε` is restricted to a geometric
sequence `c * ρ ^ k` with `0 < c` and `0 < ρ < 1`. -/
theorem _root_.Set.lowerBoxDim_eq_iInf_geometric (A : Set X) {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) :
    lowerBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ k : ℕ in atTop,
        (coveringNumber (c * ρ ^ k) A : ℝ≥0∞) ≤ ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ)),
        (d : ℝ≥0∞) := by
  rw [A.lowerBoxDim_def]
  exact Antitone.iInf_frequently_le_inv_rpow_eq_geometric
    (fun _ _ h ↦ ENat.toENNReal_le.2 (coveringNumber_anti h)) hc hρ₀ hρ₁

/-- Logarithmic `limsup` formula for the upper box-counting dimension of a totally bounded set
along a geometric sequence of scales `c * ρ ^ k` (`0 < c`, `0 < ρ < 1`). -/
theorem _root_.TotallyBounded.upperBoxDim_eq_limsup_log_geometric {A : Set X}
    (hA : TotallyBounded A) {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    upperBoxDim A =
      limsup (fun k : ℕ ↦ ENNReal.ofReal
        (Real.log (coveringNumber (c * ρ ^ k) A).toNat / Real.log ((c * ρ ^ k : ℝ≥0) : ℝ)⁻¹))
        atTop := by
  have hlim := (tendsto_const_mul_nhdsGT_zero hc).comp
    (tendsto_pow_atTop_nhdsWithin_zero_of_lt_one hρ₀ hρ₁)
  rw [A.upperBoxDim_eq_iInf_geometric hc hρ₀ hρ₁]
  simpa only [ENat.toReal_toENNReal, Function.comp_apply] using
    (hlim.eventually (Ioo_mem_nhdsGT zero_lt_one)).iInf_eventually_le_inv_rpow_eq_limsup_log
      (N := fun k ↦ (coveringNumber (c * ρ ^ k) A : ℝ≥0∞))
      (Eventually.of_forall fun k ↦
        ENat.toENNReal_ne_top.2 (hA.coveringNumber_ne_top (mul_pos hc (pow_pos hρ₀ k)).ne'))

/-- Logarithmic `liminf` formula for the lower box-counting dimension of a totally bounded set
along a geometric sequence of scales `c * ρ ^ k` (`0 < c`, `0 < ρ < 1`). -/
theorem _root_.TotallyBounded.lowerBoxDim_eq_liminf_log_geometric {A : Set X}
    (hA : TotallyBounded A) {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    lowerBoxDim A =
      liminf (fun k : ℕ ↦ ENNReal.ofReal
        (Real.log (coveringNumber (c * ρ ^ k) A).toNat / Real.log ((c * ρ ^ k : ℝ≥0) : ℝ)⁻¹))
        atTop := by
  have hlim := (tendsto_const_mul_nhdsGT_zero hc).comp
    (tendsto_pow_atTop_nhdsWithin_zero_of_lt_one hρ₀ hρ₁)
  rw [A.lowerBoxDim_eq_iInf_geometric hc hρ₀ hρ₁]
  simpa only [ENat.toReal_toENNReal, Function.comp_apply] using
    (hlim.eventually (Ioo_mem_nhdsGT zero_lt_one)).iInf_frequently_le_inv_rpow_eq_liminf_log
      (N := fun k ↦ (coveringNumber (c * ρ ^ k) A : ℝ≥0∞))
      (Eventually.of_forall fun k ↦
        ENat.toENNReal_ne_top.2 (hA.coveringNumber_ne_top (mul_pos hc (pow_pos hρ₀ k)).ne'))

end Geometric

/-! ### Grid-cube characterizations in `ι → ℝ` -/

section GridCube

variable {ι : Type*} [Fintype ι]

private theorem eventually_coveringNumber_le_one_mul_gridCubeCount {α : Type*} {l : Filter α}
    {r : α → ℝ≥0} (hr : Tendsto r l (𝓝[>] 0)) (A : Set (ι → ℝ)) :
    ∀ᶠ a in l, (coveringNumber (r a) A : ℝ≥0∞) ≤ 1 * (gridCubeCount (r a) A : ℝ≥0∞) :=
  (hr.eventually self_mem_nhdsWithin).mono fun a ha ↦ by
    simpa using ENat.toENNReal_le.2 (coveringNumber_le_gridCubeCount ha A)

private theorem gridCubeCount_le_three_pow_mul_coveringNumber_ennreal (ε : ℝ≥0)
    (A : Set (ι → ℝ)) :
    (gridCubeCount ε A : ℝ≥0∞) ≤
      ((3 ^ Fintype.card ι : ℕ) : ℝ≥0∞) * (coveringNumber ε A : ℝ≥0∞) := by
  have h : gridCubeCount ε A ≤ 3 ^ Fintype.card ι * coveringNumber ε A :=
    (gridCubeCount_le_three_pow_mul_externalCoveringNumber ε A).trans
      (mul_le_mul' le_rfl (externalCoveringNumber_le_coveringNumber ε A))
  simpa using ENat.toENNReal_le.2 h

/-- Along any family of scales tending to `0⁺`, replacing the internal covering number by
`TauCeti.gridCubeCount` in `ι → ℝ` (for finite `ι`) preserves the upper exponent infimum. -/
theorem _root_.Filter.Tendsto.iInf_eventually_coveringNumber_eq_gridCubeCount {α : Type*}
    {l : Filter α} {r : α → ℝ≥0} (hr : Tendsto r l (𝓝[>] 0)) (A : Set (ι → ℝ)) :
    (⨅ (d : ℝ≥0) (_ : ∀ᶠ a in l,
      (coveringNumber (r a) A : ℝ≥0∞) ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ a in l,
        (gridCubeCount (r a) A : ℝ≥0∞) ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) :=
  le_antisymm
    (hr.iInf_eventually_le_inv_rpow_le_of_le_const_mul (C := 1) ENNReal.one_ne_top
      (eventually_coveringNumber_le_one_mul_gridCubeCount hr A))
    (hr.iInf_eventually_le_inv_rpow_le_of_le_const_mul (ENNReal.natCast_ne_top _)
      (Eventually.of_forall fun a ↦ gridCubeCount_le_three_pow_mul_coveringNumber_ennreal (r a) A))

/-- Along any family of scales tending to `0⁺`, replacing the internal covering number by
`TauCeti.gridCubeCount` in `ι → ℝ` (for finite `ι`) preserves the lower exponent infimum. -/
theorem _root_.Filter.Tendsto.iInf_frequently_coveringNumber_eq_gridCubeCount {α : Type*}
    {l : Filter α} {r : α → ℝ≥0} (hr : Tendsto r l (𝓝[>] 0)) (A : Set (ι → ℝ)) :
    (⨅ (d : ℝ≥0) (_ : ∃ᶠ a in l,
      (coveringNumber (r a) A : ℝ≥0∞) ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ a in l,
        (gridCubeCount (r a) A : ℝ≥0∞) ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) :=
  le_antisymm
    (hr.iInf_frequently_le_inv_rpow_le_of_le_const_mul (C := 1) ENNReal.one_ne_top
      (eventually_coveringNumber_le_one_mul_gridCubeCount hr A))
    (hr.iInf_frequently_le_inv_rpow_le_of_le_const_mul (ENNReal.natCast_ne_top _)
      (Eventually.of_forall fun a ↦ gridCubeCount_le_three_pow_mul_coveringNumber_ennreal (r a) A))

/-- In `ι → ℝ` with finite `ι`, the upper box-counting dimension is unchanged when the covering
number is replaced by the grid-cube count `TauCeti.gridCubeCount`. -/
theorem _root_.Set.upperBoxDim_eq_iInf_gridCubeCount (A : Set (ι → ℝ)) :
    upperBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (gridCubeCount ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  rw [A.upperBoxDim_def]
  exact tendsto_id.iInf_eventually_coveringNumber_eq_gridCubeCount A

/-- In `ι → ℝ` with finite `ι`, the lower box-counting dimension is unchanged when the covering
number is replaced by the grid-cube count `TauCeti.gridCubeCount`. -/
theorem _root_.Set.lowerBoxDim_eq_iInf_gridCubeCount (A : Set (ι → ℝ)) :
    lowerBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (gridCubeCount ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  rw [A.lowerBoxDim_def]
  exact tendsto_id.iInf_frequently_coveringNumber_eq_gridCubeCount A

/-- In `ι → ℝ` with finite `ι`, the upper box-counting dimension is computed by grid-cube counts
along any geometric sequence of side lengths `c * ρ ^ k` (`0 < c`, `0 < ρ < 1`). -/
theorem _root_.Set.upperBoxDim_eq_iInf_gridCubeCount_geometric (A : Set (ι → ℝ)) {c ρ : ℝ≥0}
    (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    upperBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ k : ℕ in atTop,
        (gridCubeCount (c * ρ ^ k) A : ℝ≥0∞) ≤ ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ)),
        (d : ℝ≥0∞) := by
  rw [A.upperBoxDim_eq_iInf_geometric hc hρ₀ hρ₁]
  have hlim := (tendsto_const_mul_nhdsGT_zero hc).comp
    (tendsto_pow_atTop_nhdsWithin_zero_of_lt_one hρ₀ hρ₁)
  exact hlim.iInf_eventually_coveringNumber_eq_gridCubeCount A

/-- In `ι → ℝ` with finite `ι`, the lower box-counting dimension is computed by grid-cube counts
along any geometric sequence of side lengths `c * ρ ^ k` (`0 < c`, `0 < ρ < 1`). -/
theorem _root_.Set.lowerBoxDim_eq_iInf_gridCubeCount_geometric (A : Set (ι → ℝ)) {c ρ : ℝ≥0}
    (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    lowerBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ k : ℕ in atTop,
        (gridCubeCount (c * ρ ^ k) A : ℝ≥0∞) ≤ ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ)),
        (d : ℝ≥0∞) := by
  rw [A.lowerBoxDim_eq_iInf_geometric hc hρ₀ hρ₁]
  have hlim := (tendsto_const_mul_nhdsGT_zero hc).comp
    (tendsto_pow_atTop_nhdsWithin_zero_of_lt_one hρ₀ hρ₁)
  exact hlim.iInf_frequently_coveringNumber_eq_gridCubeCount A

/-- Logarithmic `limsup` formula for the upper box-counting dimension of a totally bounded subset
of `ι → ℝ` using grid-cube counts of side length `ε`. -/
theorem _root_.TotallyBounded.upperBoxDim_eq_limsup_log_gridCubeCount {A : Set (ι → ℝ)}
    (hA : TotallyBounded A) :
    upperBoxDim A =
      limsup (fun ε : ℝ≥0 ↦ ENNReal.ofReal (Real.log (gridCubeCount ε A).toNat /
        Real.log (ε : ℝ)⁻¹)) (𝓝[>] 0) := by
  rw [A.upperBoxDim_eq_iInf_gridCubeCount]
  simpa only [ENat.toReal_toENNReal] using
    Filter.Eventually.iInf_eventually_le_inv_rpow_eq_limsup_log (Ioo_mem_nhdsGT zero_lt_one)
      (N := fun ε ↦ (gridCubeCount ε A : ℝ≥0∞))
      (Eventually.of_forall fun ε ↦ ENat.toENNReal_ne_top.2 (hA.gridCubeCount_ne_top ε))

/-- Logarithmic `liminf` formula for the lower box-counting dimension of a totally bounded subset
of `ι → ℝ` using grid-cube counts of side length `ε`. -/
theorem _root_.TotallyBounded.lowerBoxDim_eq_liminf_log_gridCubeCount {A : Set (ι → ℝ)}
    (hA : TotallyBounded A) :
    lowerBoxDim A =
      liminf (fun ε : ℝ≥0 ↦ ENNReal.ofReal (Real.log (gridCubeCount ε A).toNat /
        Real.log (ε : ℝ)⁻¹)) (𝓝[>] 0) := by
  rw [A.lowerBoxDim_eq_iInf_gridCubeCount]
  simpa only [ENat.toReal_toENNReal] using
    Filter.Eventually.iInf_frequently_le_inv_rpow_eq_liminf_log (Ioo_mem_nhdsGT zero_lt_one)
      (N := fun ε ↦ (gridCubeCount ε A : ℝ≥0∞))
      (Eventually.of_forall fun ε ↦ ENat.toENNReal_ne_top.2 (hA.gridCubeCount_ne_top ε))

/-- Logarithmic `limsup` formula for the upper box-counting dimension of a totally bounded subset
of `ι → ℝ` using grid-cube counts along a geometric sequence of side lengths `c * ρ ^ k`
(`0 < c`, `0 < ρ < 1`). -/
theorem _root_.TotallyBounded.upperBoxDim_eq_limsup_log_gridCubeCount_geometric {A : Set (ι → ℝ)}
    (hA : TotallyBounded A) {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    upperBoxDim A =
      limsup (fun k : ℕ ↦ ENNReal.ofReal
        (Real.log (gridCubeCount (c * ρ ^ k) A).toNat / Real.log ((c * ρ ^ k : ℝ≥0) : ℝ)⁻¹))
        atTop := by
  have hlim := (tendsto_const_mul_nhdsGT_zero hc).comp
    (tendsto_pow_atTop_nhdsWithin_zero_of_lt_one hρ₀ hρ₁)
  rw [A.upperBoxDim_eq_iInf_gridCubeCount_geometric hc hρ₀ hρ₁]
  simpa only [ENat.toReal_toENNReal, Function.comp_apply] using
    (hlim.eventually (Ioo_mem_nhdsGT zero_lt_one)).iInf_eventually_le_inv_rpow_eq_limsup_log
      (N := fun k ↦ (gridCubeCount (c * ρ ^ k) A : ℝ≥0∞))
      (Eventually.of_forall fun k ↦
        ENat.toENNReal_ne_top.2 (hA.gridCubeCount_ne_top (c * ρ ^ k)))

/-- Logarithmic `liminf` formula for the lower box-counting dimension of a totally bounded subset
of `ι → ℝ` using grid-cube counts along a geometric sequence of side lengths `c * ρ ^ k`
(`0 < c`, `0 < ρ < 1`). -/
theorem _root_.TotallyBounded.lowerBoxDim_eq_liminf_log_gridCubeCount_geometric {A : Set (ι → ℝ)}
    (hA : TotallyBounded A) {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    lowerBoxDim A =
      liminf (fun k : ℕ ↦ ENNReal.ofReal
        (Real.log (gridCubeCount (c * ρ ^ k) A).toNat / Real.log ((c * ρ ^ k : ℝ≥0) : ℝ)⁻¹))
        atTop := by
  have hlim := (tendsto_const_mul_nhdsGT_zero hc).comp
    (tendsto_pow_atTop_nhdsWithin_zero_of_lt_one hρ₀ hρ₁)
  rw [A.lowerBoxDim_eq_iInf_gridCubeCount_geometric hc hρ₀ hρ₁]
  simpa only [ENat.toReal_toENNReal, Function.comp_apply] using
    (hlim.eventually (Ioo_mem_nhdsGT zero_lt_one)).iInf_frequently_le_inv_rpow_eq_liminf_log
      (N := fun k ↦ (gridCubeCount (c * ρ ^ k) A : ℝ≥0∞))
      (Eventually.of_forall fun k ↦
        ENat.toENNReal_ne_top.2 (hA.gridCubeCount_ne_top (c * ρ ^ k)))

end GridCube

end TauCeti
