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
import TauCeti.Analysis.SpecificLimits.Basic
import TauCeti.Data.ENat.ENNReal

/-!
# Equivalent characterizations of box-counting dimensions

The upper and lower box-counting dimensions `TauCeti.upperBoxDim` and `TauCeti.lowerBoxDim` are
defined as infima of exponents bounding the internal covering number `Metric.coveringNumber ε A`.
This module proves that the same values are obtained from:

* the `limsup` and `liminf` of `(ENNReal.log N / ENNReal.log ε⁻¹).toENNReal` as `ε → 0⁺`
  (unconditionally), and of `ENNReal.ofReal (Real.log N.toNat / Real.log ε⁻¹)` for totally
  bounded sets;
* `Metric.externalCoveringNumber`, `Metric.packingNumber`, and `TauCeti.diamCoverNumber` (the
  least cardinality of a cover by sets of extended diameter at most `ε`);
* `TauCeti.gridCubeCount` in `ι → ℝ` for finite `ι`;
* restriction of the scale `ε` to any geometric sequence `c * ρ ^ k` with `0 < c` and `0 < ρ < 1`,
  in both infimum and logarithmic `limsup`/`liminf` forms, including for `TauCeti.gridCubeCount`.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Section 1.1, Section 1.3,
  and inequalities (2.6.1) and (2.6.2).
-/

public section

open Filter Metric TauCeti
open scoped ENNReal NNReal Topology

section PseudoEMetricSpace

variable {X : Type*} [PseudoEMetricSpace X]

private theorem eventually_mem_Ioo_nhdsGT_zero : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, ε ∈ Set.Ioo 0 1 :=
  Ioo_mem_nhdsGT zero_lt_one

/-! ### Logarithmic characterizations as `ε → 0⁺` -/

/-- Unconditional `limsup` formula for `upperBoxDim` using `ENNReal.log`. -/
theorem Set.upperBoxDim_eq_limsup_toENNReal_log_div (A : Set X) :
    upperBoxDim A =
      limsup (fun ε : ℝ≥0 =>
        (ENNReal.log (coveringNumber ε A : ℝ≥0∞) / ENNReal.log (ε : ℝ≥0∞)⁻¹).toENNReal)
        (𝓝[>] 0) := by
  rw [upperBoxDim_def]
  exact ENNReal.iInf_eventually_le_inv_rpow_eq_limsup_toENNReal_log_div _
    eventually_mem_Ioo_nhdsGT_zero

/-- Unconditional `liminf` formula for `lowerBoxDim` using `ENNReal.log`. -/
theorem Set.lowerBoxDim_eq_liminf_toENNReal_log_div (A : Set X) :
    lowerBoxDim A =
      liminf (fun ε : ℝ≥0 =>
        (ENNReal.log (coveringNumber ε A : ℝ≥0∞) / ENNReal.log (ε : ℝ≥0∞)⁻¹).toENNReal)
        (𝓝[>] 0) := by
  rw [lowerBoxDim_def]
  exact ENNReal.iInf_frequently_le_inv_rpow_eq_liminf_toENNReal_log_div _
    eventually_mem_Ioo_nhdsGT_zero

/-- For a totally bounded set, `upperBoxDim` is the `limsup` of
`ENNReal.ofReal (Real.log (coveringNumber ε A).toNat / Real.log ε⁻¹)` as `ε → 0⁺`. -/
theorem TotallyBounded.upperBoxDim_eq_limsup_ofReal_log_div {A : Set X} (hA : TotallyBounded A) :
    upperBoxDim A =
      limsup (fun ε : ℝ≥0 =>
        ENNReal.ofReal (Real.log (coveringNumber ε A).toNat / Real.log (ε : ℝ)⁻¹)) (𝓝[>] 0) := by
  rw [upperBoxDim_def]
  simpa only [ENat.toReal_toENNReal] using
    ENNReal.iInf_eventually_le_inv_rpow_eq_limsup_ofReal_log_div
      (fun ε => (coveringNumber ε A : ℝ≥0∞)) eventually_mem_Ioo_nhdsGT_zero
      (eventually_mem_Ioo_nhdsGT_zero.mono fun _ h =>
        ENat.toENNReal_ne_top.2 (hA.coveringNumber_ne_top h.1.ne'))

/-- For a totally bounded set, `lowerBoxDim` is the `liminf` of
`ENNReal.ofReal (Real.log (coveringNumber ε A).toNat / Real.log ε⁻¹)` as `ε → 0⁺`. -/
theorem TotallyBounded.lowerBoxDim_eq_liminf_ofReal_log_div {A : Set X} (hA : TotallyBounded A) :
    lowerBoxDim A =
      liminf (fun ε : ℝ≥0 =>
        ENNReal.ofReal (Real.log (coveringNumber ε A).toNat / Real.log (ε : ℝ)⁻¹)) (𝓝[>] 0) := by
  rw [lowerBoxDim_def]
  simpa only [ENat.toReal_toENNReal] using
    ENNReal.iInf_frequently_le_inv_rpow_eq_liminf_ofReal_log_div
      (fun ε => (coveringNumber ε A : ℝ≥0∞)) eventually_mem_Ioo_nhdsGT_zero
      (eventually_mem_Ioo_nhdsGT_zero.mono fun _ h =>
        ENat.toENNReal_ne_top.2 (hA.coveringNumber_ne_top h.1.ne'))

/-! ### Invariance under counting schemes -/

/-- `upperBoxDim` is unchanged when `coveringNumber` is replaced by `externalCoveringNumber`. -/
theorem Set.upperBoxDim_eq_iInf_externalCoveringNumber (A : Set X) :
    upperBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (externalCoveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  rw [upperBoxDim_def]
  refine le_antisymm ?_ ?_
  · rw [← iInf_eventually_le_inv_rpow_comp_const_mul
      (fun ε => (coveringNumber ε A : ℝ≥0∞)) (two_pos : (0 : ℝ≥0) < 2)]
    exact (tendsto_id (x := 𝓝[>] (0 : ℝ≥0))).iInf_eventually_le_inv_rpow_le_of_le_mul
      (C := 1) ENNReal.one_ne_top (Eventually.of_forall fun ε => by
        simpa using ENat.toENNReal_le.2 (coveringNumber_two_mul_le_externalCoveringNumber ε A))
  · exact (tendsto_id (x := 𝓝[>] (0 : ℝ≥0))).iInf_eventually_le_inv_rpow_le_of_le_mul
      (C := 1) ENNReal.one_ne_top (Eventually.of_forall fun ε => by
        simpa using ENat.toENNReal_le.2 (externalCoveringNumber_le_coveringNumber ε A))

/-- `lowerBoxDim` is unchanged when `coveringNumber` is replaced by `externalCoveringNumber`. -/
theorem Set.lowerBoxDim_eq_iInf_externalCoveringNumber (A : Set X) :
    lowerBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (externalCoveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  rw [lowerBoxDim_def]
  refine le_antisymm ?_ ?_
  · rw [← iInf_frequently_le_inv_rpow_comp_const_mul
      (fun ε => (coveringNumber ε A : ℝ≥0∞)) (two_pos : (0 : ℝ≥0) < 2)]
    exact (tendsto_id (x := 𝓝[>] (0 : ℝ≥0))).iInf_frequently_le_inv_rpow_le_of_le_mul
      (C := 1) ENNReal.one_ne_top (Eventually.of_forall fun ε => by
        simpa using ENat.toENNReal_le.2 (coveringNumber_two_mul_le_externalCoveringNumber ε A))
  · exact (tendsto_id (x := 𝓝[>] (0 : ℝ≥0))).iInf_frequently_le_inv_rpow_le_of_le_mul
      (C := 1) ENNReal.one_ne_top (Eventually.of_forall fun ε => by
        simpa using ENat.toENNReal_le.2 (externalCoveringNumber_le_coveringNumber ε A))

/-- `upperBoxDim` agrees with the upper power-growth exponent of any count `N : ℝ≥0 → ℕ∞`
sandwiched eventually between `coveringNumber ε A` and `externalCoveringNumber (a⁻¹ * ε) A`. -/
theorem Set.upperBoxDim_eq_iInf_of_coveringNumber_le_of_le_externalCoveringNumber (A : Set X)
    {N : ℝ≥0 → ℕ∞} {a : ℝ≥0} (ha : 0 < a)
    (hlo : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, coveringNumber ε A ≤ N ε)
    (hhi : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, N (a * ε) ≤ externalCoveringNumber ε A) :
    upperBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, (N ε : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)),
        (d : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · rw [upperBoxDim_def]
    exact (tendsto_id (x := 𝓝[>] (0 : ℝ≥0))).iInf_eventually_le_inv_rpow_le_of_le_mul
      (C := 1) ENNReal.one_ne_top (hlo.mono fun ε h => by simpa using ENat.toENNReal_le.2 h)
  · rw [← iInf_eventually_le_inv_rpow_comp_const_mul (fun ε => (N ε : ℝ≥0∞)) ha,
      A.upperBoxDim_eq_iInf_externalCoveringNumber]
    exact (tendsto_id (x := 𝓝[>] (0 : ℝ≥0))).iInf_eventually_le_inv_rpow_le_of_le_mul
      (C := 1) ENNReal.one_ne_top (hhi.mono fun ε h => by simpa using ENat.toENNReal_le.2 h)

/-- `lowerBoxDim` agrees with the lower power-growth exponent of any count `N : ℝ≥0 → ℕ∞`
sandwiched eventually between `coveringNumber ε A` and `externalCoveringNumber (a⁻¹ * ε) A`. -/
theorem Set.lowerBoxDim_eq_iInf_of_coveringNumber_le_of_le_externalCoveringNumber (A : Set X)
    {N : ℝ≥0 → ℕ∞} {a : ℝ≥0} (ha : 0 < a)
    (hlo : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, coveringNumber ε A ≤ N ε)
    (hhi : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, N (a * ε) ≤ externalCoveringNumber ε A) :
    lowerBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, (N ε : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)),
        (d : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · rw [lowerBoxDim_def]
    exact (tendsto_id (x := 𝓝[>] (0 : ℝ≥0))).iInf_frequently_le_inv_rpow_le_of_le_mul
      (C := 1) ENNReal.one_ne_top (hlo.mono fun ε h => by simpa using ENat.toENNReal_le.2 h)
  · rw [← iInf_frequently_le_inv_rpow_comp_const_mul (fun ε => (N ε : ℝ≥0∞)) ha,
      A.lowerBoxDim_eq_iInf_externalCoveringNumber]
    exact (tendsto_id (x := 𝓝[>] (0 : ℝ≥0))).iInf_frequently_le_inv_rpow_le_of_le_mul
      (C := 1) ENNReal.one_ne_top (hhi.mono fun ε h => by simpa using ENat.toENNReal_le.2 h)

/-- `upperBoxDim` is unchanged when `coveringNumber` is replaced by `packingNumber`. -/
theorem Set.upperBoxDim_eq_iInf_packingNumber (A : Set X) :
    upperBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (packingNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) :=
  A.upperBoxDim_eq_iInf_of_coveringNumber_le_of_le_externalCoveringNumber (two_pos : (0 : ℝ≥0) < 2)
    (Eventually.of_forall fun ε => coveringNumber_le_packingNumber ε A)
    (Eventually.of_forall fun ε => packingNumber_two_mul_le_externalCoveringNumber ε A)

/-- `lowerBoxDim` is unchanged when `coveringNumber` is replaced by `packingNumber`. -/
theorem Set.lowerBoxDim_eq_iInf_packingNumber (A : Set X) :
    lowerBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (packingNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) :=
  A.lowerBoxDim_eq_iInf_of_coveringNumber_le_of_le_externalCoveringNumber (two_pos : (0 : ℝ≥0) < 2)
    (Eventually.of_forall fun ε => coveringNumber_le_packingNumber ε A)
    (Eventually.of_forall fun ε => packingNumber_two_mul_le_externalCoveringNumber ε A)

/-- `upperBoxDim` is unchanged when `coveringNumber` is replaced by `diamCoverNumber`. -/
theorem Set.upperBoxDim_eq_iInf_diamCoverNumber (A : Set X) :
    upperBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (diamCoverNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) :=
  A.upperBoxDim_eq_iInf_of_coveringNumber_le_of_le_externalCoveringNumber (two_pos : (0 : ℝ≥0) < 2)
    (Eventually.of_forall fun ε => coveringNumber_le_diamCoverNumber ε A)
    (Eventually.of_forall fun ε => diamCoverNumber_two_mul_le_externalCoveringNumber ε A)

/-- `lowerBoxDim` is unchanged when `coveringNumber` is replaced by `diamCoverNumber`. -/
theorem Set.lowerBoxDim_eq_iInf_diamCoverNumber (A : Set X) :
    lowerBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (diamCoverNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) :=
  A.lowerBoxDim_eq_iInf_of_coveringNumber_le_of_le_externalCoveringNumber (two_pos : (0 : ℝ≥0) < 2)
    (Eventually.of_forall fun ε => coveringNumber_le_diamCoverNumber ε A)
    (Eventually.of_forall fun ε => diamCoverNumber_two_mul_le_externalCoveringNumber ε A)

/-! ### Geometric-subsequence characterizations -/

/-- `upperBoxDim` can be computed along any geometric sequence `c * ρ ^ k` with `0 < c` and
`0 < ρ < 1`. -/
theorem Set.upperBoxDim_eq_geometric (A : Set X) {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) :
    upperBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ k : ℕ in atTop,
        (coveringNumber (c * ρ ^ k) A : ℝ≥0∞) ≤ ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ)),
        (d : ℝ≥0∞) := by
  rw [upperBoxDim_def]
  exact AntitoneOn.iInf_eventually_le_inv_rpow_eq_geometric
    (fun _ _ _ _ h => ENat.toENNReal_le.2 (coveringNumber_anti h)) hc hρ₀ hρ₁

/-- `lowerBoxDim` can be computed along any geometric sequence `c * ρ ^ k` with `0 < c` and
`0 < ρ < 1`. -/
theorem Set.lowerBoxDim_eq_geometric (A : Set X) {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) :
    lowerBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ k : ℕ in atTop,
        (coveringNumber (c * ρ ^ k) A : ℝ≥0∞) ≤ ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ)),
        (d : ℝ≥0∞) := by
  rw [lowerBoxDim_def]
  exact AntitoneOn.iInf_frequently_le_inv_rpow_eq_geometric
    (fun _ _ _ _ h => ENat.toENNReal_le.2 (coveringNumber_anti h)) hc hρ₀ hρ₁

/-- Unconditional `limsup` formula for `upperBoxDim` along a geometric sequence `c * ρ ^ k` with
`0 < c` and `0 < ρ < 1`. -/
theorem Set.upperBoxDim_eq_limsup_toENNReal_log_div_geometric (A : Set X) {c ρ : ℝ≥0} (hc : 0 < c)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    upperBoxDim A =
      limsup (fun k : ℕ =>
        (ENNReal.log (coveringNumber (c * ρ ^ k) A : ℝ≥0∞) /
          ENNReal.log ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹).toENNReal) atTop := by
  rw [A.upperBoxDim_eq_geometric hc hρ₀ hρ₁]
  exact ENNReal.iInf_eventually_le_inv_rpow_eq_limsup_toENNReal_log_div _
    ((tendsto_mul_pow_nhdsGT_zero hc hρ₀ hρ₁).eventually eventually_mem_Ioo_nhdsGT_zero)

/-- Unconditional `liminf` formula for `lowerBoxDim` along a geometric sequence `c * ρ ^ k` with
`0 < c` and `0 < ρ < 1`. -/
theorem Set.lowerBoxDim_eq_liminf_toENNReal_log_div_geometric (A : Set X) {c ρ : ℝ≥0} (hc : 0 < c)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    lowerBoxDim A =
      liminf (fun k : ℕ =>
        (ENNReal.log (coveringNumber (c * ρ ^ k) A : ℝ≥0∞) /
          ENNReal.log ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹).toENNReal) atTop := by
  rw [A.lowerBoxDim_eq_geometric hc hρ₀ hρ₁]
  exact ENNReal.iInf_frequently_le_inv_rpow_eq_liminf_toENNReal_log_div _
    ((tendsto_mul_pow_nhdsGT_zero hc hρ₀ hρ₁).eventually eventually_mem_Ioo_nhdsGT_zero)

/-- For a totally bounded set, `upperBoxDim` is the `limsup` of the real log ratio along any
geometric sequence `c * ρ ^ k` with `0 < c` and `0 < ρ < 1`. -/
theorem TotallyBounded.upperBoxDim_eq_limsup_ofReal_log_div_geometric {A : Set X}
    (hA : TotallyBounded A) {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    upperBoxDim A =
      limsup (fun k : ℕ =>
        ENNReal.ofReal (Real.log (coveringNumber (c * ρ ^ k) A).toNat /
          Real.log ((c * ρ ^ k : ℝ≥0) : ℝ)⁻¹)) atTop := by
  rw [A.upperBoxDim_eq_geometric hc hρ₀ hρ₁]
  simpa only [ENat.toReal_toENNReal] using
    ENNReal.iInf_eventually_le_inv_rpow_eq_limsup_ofReal_log_div
      (fun k : ℕ => (coveringNumber (c * ρ ^ k) A : ℝ≥0∞))
      ((tendsto_mul_pow_nhdsGT_zero hc hρ₀ hρ₁).eventually eventually_mem_Ioo_nhdsGT_zero)
      (Eventually.of_forall fun k =>
        ENat.toENNReal_ne_top.2 (hA.coveringNumber_ne_top (mul_pos hc (pow_pos hρ₀ k)).ne'))

/-- For a totally bounded set, `lowerBoxDim` is the `liminf` of the real log ratio along any
geometric sequence `c * ρ ^ k` with `0 < c` and `0 < ρ < 1`. -/
theorem TotallyBounded.lowerBoxDim_eq_liminf_ofReal_log_div_geometric {A : Set X}
    (hA : TotallyBounded A) {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    lowerBoxDim A =
      liminf (fun k : ℕ =>
        ENNReal.ofReal (Real.log (coveringNumber (c * ρ ^ k) A).toNat /
          Real.log ((c * ρ ^ k : ℝ≥0) : ℝ)⁻¹)) atTop := by
  rw [A.lowerBoxDim_eq_geometric hc hρ₀ hρ₁]
  simpa only [ENat.toReal_toENNReal] using
    ENNReal.iInf_frequently_le_inv_rpow_eq_liminf_ofReal_log_div
      (fun k : ℕ => (coveringNumber (c * ρ ^ k) A : ℝ≥0∞))
      ((tendsto_mul_pow_nhdsGT_zero hc hρ₀ hρ₁).eventually eventually_mem_Ioo_nhdsGT_zero)
      (Eventually.of_forall fun k =>
        ENat.toENNReal_ne_top.2 (hA.coveringNumber_ne_top (mul_pos hc (pow_pos hρ₀ k)).ne'))

end PseudoEMetricSpace

/-! ### Grid-cube characterizations in `ι → ℝ` -/

section GridCube

variable {ι : Type*} [Fintype ι]

/-- In `ι → ℝ` with finite `ι`, along any scale family `r : α → ℝ≥0` tending to `0⁺`, the upper
power-growth exponent of `coveringNumber` equals that of `gridCubeCount`. -/
theorem Set.iInf_eventually_le_inv_rpow_coveringNumber_eq_gridCubeCount (A : Set (ι → ℝ))
    {α : Type*} {l : Filter α} {r : α → ℝ≥0} (hr : Tendsto r l (𝓝[>] 0)) :
    (⨅ (d : ℝ≥0) (_ : ∀ᶠ a in l,
        (coveringNumber (r a) A : ℝ≥0∞) ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ a in l,
        (gridCubeCount (r a) A : ℝ≥0∞) ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · exact hr.iInf_eventually_le_inv_rpow_le_of_le_mul (C := 1) ENNReal.one_ne_top
      ((hr.eventually self_mem_nhdsWithin).mono fun a ha => by
        simpa using ENat.toENNReal_le.2 (coveringNumber_le_gridCubeCount ha A))
  · exact hr.iInf_eventually_le_inv_rpow_le_of_le_mul
      (C := (3 : ℝ≥0∞) ^ Fintype.card ι) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      (Eventually.of_forall fun a => by
        simpa [ENat.toENNReal_mul] using
          ENat.toENNReal_le.2 (gridCubeCount_le_three_pow_mul_coveringNumber (r a) A))

/-- In `ι → ℝ` with finite `ι`, along any scale family `r : α → ℝ≥0` tending to `0⁺`, the lower
power-growth exponent of `coveringNumber` equals that of `gridCubeCount`. -/
theorem Set.iInf_frequently_le_inv_rpow_coveringNumber_eq_gridCubeCount (A : Set (ι → ℝ))
    {α : Type*} {l : Filter α} {r : α → ℝ≥0} (hr : Tendsto r l (𝓝[>] 0)) :
    (⨅ (d : ℝ≥0) (_ : ∃ᶠ a in l,
        (coveringNumber (r a) A : ℝ≥0∞) ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ a in l,
        (gridCubeCount (r a) A : ℝ≥0∞) ≤ (r a : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · exact hr.iInf_frequently_le_inv_rpow_le_of_le_mul (C := 1) ENNReal.one_ne_top
      ((hr.eventually self_mem_nhdsWithin).mono fun a ha => by
        simpa using ENat.toENNReal_le.2 (coveringNumber_le_gridCubeCount ha A))
  · exact hr.iInf_frequently_le_inv_rpow_le_of_le_mul
      (C := (3 : ℝ≥0∞) ^ Fintype.card ι) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      (Eventually.of_forall fun a => by
        simpa [ENat.toENNReal_mul] using
          ENat.toENNReal_le.2 (gridCubeCount_le_three_pow_mul_coveringNumber (r a) A))

/-- In `ι → ℝ` with finite `ι`, `upperBoxDim` is unchanged when `coveringNumber` is replaced by
`gridCubeCount`. -/
theorem Set.upperBoxDim_eq_iInf_gridCubeCount (A : Set (ι → ℝ)) :
    upperBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (gridCubeCount ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  rw [upperBoxDim_def]
  exact A.iInf_eventually_le_inv_rpow_coveringNumber_eq_gridCubeCount tendsto_id

/-- In `ι → ℝ` with finite `ι`, `lowerBoxDim` is unchanged when `coveringNumber` is replaced by
`gridCubeCount`. -/
theorem Set.lowerBoxDim_eq_iInf_gridCubeCount (A : Set (ι → ℝ)) :
    lowerBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (gridCubeCount ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  rw [lowerBoxDim_def]
  exact A.iInf_frequently_le_inv_rpow_coveringNumber_eq_gridCubeCount tendsto_id

/-- Unconditional `limsup` formula for `upperBoxDim` in `ι → ℝ` using `gridCubeCount` and
`ENNReal.log`. -/
theorem Set.upperBoxDim_eq_limsup_toENNReal_log_div_gridCubeCount (A : Set (ι → ℝ)) :
    upperBoxDim A =
      limsup (fun ε : ℝ≥0 =>
        (ENNReal.log (gridCubeCount ε A : ℝ≥0∞) / ENNReal.log (ε : ℝ≥0∞)⁻¹).toENNReal)
        (𝓝[>] 0) := by
  rw [A.upperBoxDim_eq_iInf_gridCubeCount]
  exact ENNReal.iInf_eventually_le_inv_rpow_eq_limsup_toENNReal_log_div _
    eventually_mem_Ioo_nhdsGT_zero

/-- Unconditional `liminf` formula for `lowerBoxDim` in `ι → ℝ` using `gridCubeCount` and
`ENNReal.log`. -/
theorem Set.lowerBoxDim_eq_liminf_toENNReal_log_div_gridCubeCount (A : Set (ι → ℝ)) :
    lowerBoxDim A =
      liminf (fun ε : ℝ≥0 =>
        (ENNReal.log (gridCubeCount ε A : ℝ≥0∞) / ENNReal.log (ε : ℝ≥0∞)⁻¹).toENNReal)
        (𝓝[>] 0) := by
  rw [A.lowerBoxDim_eq_iInf_gridCubeCount]
  exact ENNReal.iInf_frequently_le_inv_rpow_eq_liminf_toENNReal_log_div _
    eventually_mem_Ioo_nhdsGT_zero

/-- For a totally bounded subset of `ι → ℝ` (finite `ι`), `upperBoxDim` is the `limsup` of the
real log ratio of `gridCubeCount` as `ε → 0⁺`. -/
theorem TotallyBounded.upperBoxDim_eq_limsup_ofReal_log_div_gridCubeCount {A : Set (ι → ℝ)}
    (hA : TotallyBounded A) :
    upperBoxDim A =
      limsup (fun ε : ℝ≥0 =>
        ENNReal.ofReal (Real.log (gridCubeCount ε A).toNat / Real.log (ε : ℝ)⁻¹)) (𝓝[>] 0) := by
  rw [A.upperBoxDim_eq_iInf_gridCubeCount]
  simpa only [ENat.toReal_toENNReal] using
    ENNReal.iInf_eventually_le_inv_rpow_eq_limsup_ofReal_log_div
      (fun ε => (gridCubeCount ε A : ℝ≥0∞)) eventually_mem_Ioo_nhdsGT_zero
      (Eventually.of_forall fun ε => ENat.toENNReal_ne_top.2 (hA.gridCubeCount_ne_top ε))

/-- For a totally bounded subset of `ι → ℝ` (finite `ι`), `lowerBoxDim` is the `liminf` of the
real log ratio of `gridCubeCount` as `ε → 0⁺`. -/
theorem TotallyBounded.lowerBoxDim_eq_liminf_ofReal_log_div_gridCubeCount {A : Set (ι → ℝ)}
    (hA : TotallyBounded A) :
    lowerBoxDim A =
      liminf (fun ε : ℝ≥0 =>
        ENNReal.ofReal (Real.log (gridCubeCount ε A).toNat / Real.log (ε : ℝ)⁻¹)) (𝓝[>] 0) := by
  rw [A.lowerBoxDim_eq_iInf_gridCubeCount]
  simpa only [ENat.toReal_toENNReal] using
    ENNReal.iInf_frequently_le_inv_rpow_eq_liminf_ofReal_log_div
      (fun ε => (gridCubeCount ε A : ℝ≥0∞)) eventually_mem_Ioo_nhdsGT_zero
      (Eventually.of_forall fun ε => ENat.toENNReal_ne_top.2 (hA.gridCubeCount_ne_top ε))

/-- In `ι → ℝ` with finite `ι`, `upperBoxDim` can be computed using `gridCubeCount` along any
geometric sequence `c * ρ ^ k` with `0 < c` and `0 < ρ < 1`. -/
theorem Set.upperBoxDim_eq_geometric_gridCubeCount (A : Set (ι → ℝ)) {c ρ : ℝ≥0} (hc : 0 < c)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    upperBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∀ᶠ k : ℕ in atTop,
        (gridCubeCount (c * ρ ^ k) A : ℝ≥0∞) ≤ ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ)),
        (d : ℝ≥0∞) := by
  rw [A.upperBoxDim_eq_geometric hc hρ₀ hρ₁]
  exact A.iInf_eventually_le_inv_rpow_coveringNumber_eq_gridCubeCount
    (tendsto_mul_pow_nhdsGT_zero hc hρ₀ hρ₁)

/-- In `ι → ℝ` with finite `ι`, `lowerBoxDim` can be computed using `gridCubeCount` along any
geometric sequence `c * ρ ^ k` with `0 < c` and `0 < ρ < 1`. -/
theorem Set.lowerBoxDim_eq_geometric_gridCubeCount (A : Set (ι → ℝ)) {c ρ : ℝ≥0} (hc : 0 < c)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    lowerBoxDim A =
      ⨅ (d : ℝ≥0) (_ : ∃ᶠ k : ℕ in atTop,
        (gridCubeCount (c * ρ ^ k) A : ℝ≥0∞) ≤ ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ)),
        (d : ℝ≥0∞) := by
  rw [A.lowerBoxDim_eq_geometric hc hρ₀ hρ₁]
  exact A.iInf_frequently_le_inv_rpow_coveringNumber_eq_gridCubeCount
    (tendsto_mul_pow_nhdsGT_zero hc hρ₀ hρ₁)

/-- Unconditional `limsup` formula for `upperBoxDim` in `ι → ℝ` using `gridCubeCount` and
`ENNReal.log` along a geometric sequence `c * ρ ^ k` with `0 < c` and `0 < ρ < 1`. -/
theorem Set.upperBoxDim_eq_limsup_toENNReal_log_div_geometric_gridCubeCount (A : Set (ι → ℝ))
    {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    upperBoxDim A =
      limsup (fun k : ℕ =>
        (ENNReal.log (gridCubeCount (c * ρ ^ k) A : ℝ≥0∞) /
          ENNReal.log ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹).toENNReal) atTop := by
  rw [A.upperBoxDim_eq_geometric_gridCubeCount hc hρ₀ hρ₁]
  exact ENNReal.iInf_eventually_le_inv_rpow_eq_limsup_toENNReal_log_div _
    ((tendsto_mul_pow_nhdsGT_zero hc hρ₀ hρ₁).eventually eventually_mem_Ioo_nhdsGT_zero)

/-- Unconditional `liminf` formula for `lowerBoxDim` in `ι → ℝ` using `gridCubeCount` and
`ENNReal.log` along a geometric sequence `c * ρ ^ k` with `0 < c` and `0 < ρ < 1`. -/
theorem Set.lowerBoxDim_eq_liminf_toENNReal_log_div_geometric_gridCubeCount (A : Set (ι → ℝ))
    {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    lowerBoxDim A =
      liminf (fun k : ℕ =>
        (ENNReal.log (gridCubeCount (c * ρ ^ k) A : ℝ≥0∞) /
          ENNReal.log ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹).toENNReal) atTop := by
  rw [A.lowerBoxDim_eq_geometric_gridCubeCount hc hρ₀ hρ₁]
  exact ENNReal.iInf_frequently_le_inv_rpow_eq_liminf_toENNReal_log_div _
    ((tendsto_mul_pow_nhdsGT_zero hc hρ₀ hρ₁).eventually eventually_mem_Ioo_nhdsGT_zero)

/-- For a totally bounded subset of `ι → ℝ` (finite `ι`), `upperBoxDim` is the `limsup` of the
real log ratio of `gridCubeCount` along any geometric sequence `c * ρ ^ k` with `0 < c` and
`0 < ρ < 1`. -/
theorem TotallyBounded.upperBoxDim_eq_limsup_ofReal_log_div_geometric_gridCubeCount
    {A : Set (ι → ℝ)} (hA : TotallyBounded A) {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) :
    upperBoxDim A =
      limsup (fun k : ℕ =>
        ENNReal.ofReal (Real.log (gridCubeCount (c * ρ ^ k) A).toNat /
          Real.log ((c * ρ ^ k : ℝ≥0) : ℝ)⁻¹)) atTop := by
  rw [A.upperBoxDim_eq_geometric_gridCubeCount hc hρ₀ hρ₁]
  simpa only [ENat.toReal_toENNReal] using
    ENNReal.iInf_eventually_le_inv_rpow_eq_limsup_ofReal_log_div
      (fun k : ℕ => (gridCubeCount (c * ρ ^ k) A : ℝ≥0∞))
      ((tendsto_mul_pow_nhdsGT_zero hc hρ₀ hρ₁).eventually eventually_mem_Ioo_nhdsGT_zero)
      (Eventually.of_forall fun k => ENat.toENNReal_ne_top.2 (hA.gridCubeCount_ne_top (c * ρ ^ k)))

/-- For a totally bounded subset of `ι → ℝ` (finite `ι`), `lowerBoxDim` is the `liminf` of the
real log ratio of `gridCubeCount` along any geometric sequence `c * ρ ^ k` with `0 < c` and
`0 < ρ < 1`. -/
theorem TotallyBounded.lowerBoxDim_eq_liminf_ofReal_log_div_geometric_gridCubeCount
    {A : Set (ι → ℝ)} (hA : TotallyBounded A) {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) :
    lowerBoxDim A =
      liminf (fun k : ℕ =>
        ENNReal.ofReal (Real.log (gridCubeCount (c * ρ ^ k) A).toNat /
          Real.log ((c * ρ ^ k : ℝ≥0) : ℝ)⁻¹)) atTop := by
  rw [A.lowerBoxDim_eq_geometric_gridCubeCount hc hρ₀ hρ₁]
  simpa only [ENat.toReal_toENNReal] using
    ENNReal.iInf_frequently_le_inv_rpow_eq_liminf_ofReal_log_div
      (fun k : ℕ => (gridCubeCount (c * ρ ^ k) A : ℝ≥0∞))
      ((tendsto_mul_pow_nhdsGT_zero hc hρ₀ hρ₁).eventually eventually_mem_Ioo_nhdsGT_zero)
      (Eventually.of_forall fun k => ENat.toENNReal_ne_top.2 (hA.gridCubeCount_ne_top (c * ρ ^ k)))

end GridCube
