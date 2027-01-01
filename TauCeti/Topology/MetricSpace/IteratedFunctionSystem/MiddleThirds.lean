/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.SpecialFunctions.CantorFunction
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.CodingMap
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.SelfSimilarMeasure
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

import TauCeti.Probability.Distributions.BiasedBinary
import TauCeti.Topology.Instances.CantorSet
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.CantorSet

/-!
# The middle-thirds system and the Cantor measure

The maps `x ↦ x / 3` and `x ↦ (2 + x) / 3` of `ℝ` form an iterated function system whose attractor
is Mathlib's middle-thirds `cantorSet`. This file identifies its coding map and its self-similar
measure with equal weights.

The coding map sends a Boolean sequence `ω` to the number whose ternary digits are `2` where `ω` is
`true` and `0` where it is `false`, which is Mathlib's `cantorSetEquivNatToBool.symm`. The
self-similar measure is the *Cantor measure* `dC`, the Lebesgue–Stieltjes measure
`TauCeti.cantorStieltjesFunction.measure` of the Cantor function `C`. So `dC` is the law of a number
whose ternary digits are chosen independently and uniformly from `{0, 2}`. It is also the
restriction to the Cantor set of the Hausdorff measure of dimension `s = log 2 / log 3`, with no
normalising factor, and it gives every set `t` mass at most `(diam t) ^ s`. Consequently
`|C x - C y| ≤ |x - y| ^ s` for all `x` and `y`.

## Main definitions

* `TauCeti.cantorIFS`: the system of the maps `x ↦ x / 3` and `x ↦ (2 + x) / 3`.

## Main statements

* `TauCeti.isAttractor_cantorIFS`, `TauCeti.isCodingMap_cantorIFS`: its attractor and its coding
  map.
* `TauCeti.map_infinitePi_cantorSetEquivNatToBool_symm`: the Cantor measure is the law of the number
  with independent uniform ternary digits in `{0, 2}`.
* `TauCeti.isSelfSimilarMeasure_cantorStieltjesFunction_measure`: the Cantor measure is its
  self-similar measure with equal weights.
* `TauCeti.cantorStieltjesFunction_measure_eq_hausdorffMeasure_restrict`: the Cantor measure is the
  restriction of a Hausdorff measure.
* `TauCeti.cantorStieltjesFunction_measure_le_ediam_rpow`,
  `TauCeti.cantorStieltjesFunction_measure_closedBall_le`: the mass bounds.
* `TauCeti.holderWith_cantorFunction`: the Cantor function is Hölder continuous with exponent
  `log 2 / log 3` and constant `1`.

## References

* J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. 30 (1981), 713–747.
* O. Dovgoshey, O. Martio, V. Ryazanov, M. Vuorinen, *The Cantor function*,
  Expo. Math. 24 (2006), 1–37.
* K. J. Falconer, *The Geometry of Fractal Sets*, Cambridge University Press, 1985, Theorem 1.14.
-/

public section

open Metric MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- The iterated function system of the maps `x ↦ x / 3` and `x ↦ (2 + x) / 3` of `ℝ`, with both
ratios equal to `1/3`. Its attractor is the middle-thirds Cantor set. -/
noncomputable def cantorIFS : IFS Bool ℝ :=
  symmetricCantorIFS (1 / 3) (by norm_num) (by norm_num)

@[simp]
theorem cantorIFS_false : cantorIFS false = fun x ↦ x / 3 := by
  ext x
  rw [cantorIFS, symmetricCantorIFS_false]
  ring

@[simp]
theorem cantorIFS_true : cantorIFS true = fun x ↦ (2 + x) / 3 := by
  ext x
  rw [cantorIFS, symmetricCantorIFS_true]
  ring

@[simp]
theorem cantorIFS_ratio (b : Bool) : cantorIFS.ratio b = 3⁻¹ := by
  rw [cantorIFS, symmetricCantorIFS_ratio, one_div, Real.toNNReal_inv, Real.toNNReal_ofNat]

/-- The maps `x ↦ x / 3` and `x ↦ (2 + x) / 3` form a similarity system. -/
theorem isSimilarity_cantorIFS : cantorIFS.IsSimilarity :=
  isSimilarity_symmetricCantorIFS _ _

/-- The attractor of `cantorIFS` is the middle-thirds Cantor set. -/
theorem isAttractor_cantorIFS : cantorIFS.IsAttractor cantorSet where
  isCompact := isCompact_cantorSet
  nonempty := ⟨0, zero_mem_cantorSet⟩
  iUnion_image_eq := by
    conv_rhs => rw [cantorSet_eq_union_halves]
    ext x
    simp

/-- The coding map of `cantorIFS` sends a Boolean sequence to the number with the ternary digits `2`
where the sequence is `true` and `0` where it is `false`. -/
theorem isCodingMap_cantorIFS :
    cantorIFS.IsCodingMap fun ω ↦ (cantorSetEquivNatToBool.symm ω : ℝ) where
  continuous := by
    simp only [coe_cantorSetEquivNatToBool_symm]
    exact Real.continuous_ofDigits.comp (by fun_prop)
  apply_eq ω := by
    rw [coe_cantorSetEquivNatToBool_symm, coe_cantorSetEquivNatToBool_symm,
      Real.ofDigits_eq_add_tail]
    cases ω 0
    · simp [div_eq_inv_mul]
    · simp [div_eq_inv_mul, mul_add, mul_comm]

/-! ### The Cantor measure -/

/-- A fair coin gives both of its values the mass `2⁻¹`. -/
private theorem bernoulliMeasure_half_singleton :
    (fun b ↦ Ber(true, false, unitInterval.half) {b}) = fun _ ↦ (2⁻¹ : ℝ≥0∞) := by
  have hhalf : unitInterval.toNNReal unitInterval.half = 2⁻¹ := by
    ext
    simp
  ext b
  rw [bernoulliMeasure_def, unitInterval.symm_half, hhalf]
  cases b <;> simp

/-- The law of the binary number coded by the tosses of a fair coin is uniform on `[0, 1]`. -/
private theorem map_infinitePi_ofDigits_two :
    (Measure.infinitePi fun _ : ℕ ↦ Ber(true, false, unitInterval.half)).map
      (fun ω ↦ Real.ofDigits fun i ↦ cond (ω i) (1 : Fin 2) 0) = volume.restrict (Icc 0 1) := by
  have he : Ber(true, false, unitInterval.half).map (fun b ↦ cond b (1 : Fin 2) 0) =
      Ber((0 : Fin 2), 1, unitInterval.half) := by
    rw [map_bernoulliMeasure, bernoulliMeasure_def, bernoulliMeasure_def,
      unitInterval.symm_half, add_comm, Bool.cond_true, Bool.cond_false]
  rw [← biasedBinary_half, biasedBinary_def, ← he,
    ← Measure.infinitePi_map_pi (fun _ : ℕ ↦ Ber(true, false, unitInterval.half))
      (f := fun _ b ↦ cond b (1 : Fin 2) 0) (fun _ ↦ .of_discrete),
    Measure.map_map Real.continuous_ofDigits.measurable (by fun_prop), Function.comp_def]

/-- **The Cantor measure as the law of random ternary digits.** The Cantor measure is the law of the
number whose ternary digits are chosen independently and uniformly from `{0, 2}`. -/
theorem map_infinitePi_cantorSetEquivNatToBool_symm :
    (Measure.infinitePi fun _ : ℕ ↦ Ber(true, false, unitInterval.half)).map
      (fun ω ↦ (cantorSetEquivNatToBool.symm ω : ℝ)) = cantorStieltjesFunction.measure := by
  set P := Measure.infinitePi fun _ : ℕ ↦ Ber(true, false, unitInterval.half)
  set D : (ℕ → Bool) → ℝ := fun ω ↦ Real.ofDigits fun i ↦ cond (ω i) (1 : Fin 2) 0
  have hT : Measurable fun ω ↦ (cantorSetEquivNatToBool.symm ω : ℝ) :=
    isCodingMap_cantorIFS.continuous.measurable
  have hD : Measurable D := (Real.continuous_ofDigits.comp (by fun_prop)).measurable
  have hC (ω : ℕ → Bool) : cantorFunction (cantorSetEquivNatToBool.symm ω) = D ω :=
    cantorFunction_cantorSetEquivNatToBool_symm ω
  have hPD {A : Set ℝ} (hA : MeasurableSet A) : P (D ⁻¹' A) = volume (A ∩ Icc 0 1) := by
    rw [← Measure.map_apply hD hA, map_infinitePi_ofDigits_two, Measure.restrict_apply hA]
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  have hlim : Filter.Tendsto cantorStieltjesFunction Filter.atBot (𝓝 0) := by
    rw [coe_cantorStieltjesFunction]
    exact tendsto_const_nhds.congr' ((Filter.eventually_le_atBot 0).mono fun _ hy ↦
      (cantorFunction_of_nonpos hy).symm)
  rw [Measure.map_apply hT measurableSet_Iic, StieltjesFunction.measure_Iic _ hlim, sub_zero,
    coe_cantorStieltjesFunction]
  -- The event `T ω ≤ x` lies between `D ω < C x` and `D ω ≤ C x`.
  apply le_antisymm
  · calc _ ≤ P (D ⁻¹' Iic (cantorFunction x)) :=
          measure_mono fun ω hω ↦ (hC ω).symm.trans_le (monotone_cantorFunction hω)
      _ = ENNReal.ofReal (cantorFunction x) := by
          rw [hPD measurableSet_Iic,
            show Iic (cantorFunction x) ∩ Icc 0 1 = Icc 0 (cantorFunction x) by
              grind [cantorFunction_nonneg x, cantorFunction_le_one x],
            Real.volume_Icc, sub_zero]
  · calc ENNReal.ofReal (cantorFunction x) = P (D ⁻¹' Iio (cantorFunction x)) := by
          rw [hPD measurableSet_Iio,
            show Iio (cantorFunction x) ∩ Icc 0 1 = Ico 0 (cantorFunction x) by
              grind [cantorFunction_nonneg x, cantorFunction_le_one x],
            Real.volume_Ico, sub_zero]
      _ ≤ _ := measure_mono fun ω hω ↦
          not_lt.1 fun h ↦ hω.not_ge ((monotone_cantorFunction h.le).trans_eq (hC ω))

/-- **The Cantor measure is self-similar.** The Lebesgue–Stieltjes measure of the Cantor function is
the self-similar probability measure of `cantorIFS` with equal weights. -/
theorem isSelfSimilarMeasure_cantorStieltjesFunction_measure :
    cantorIFS.IsSelfSimilarMeasure (fun _ ↦ 2⁻¹) cantorStieltjesFunction.measure := by
  rw [← map_infinitePi_cantorSetEquivNatToBool_symm, ← bernoulliMeasure_half_singleton]
  exact isCodingMap_cantorIFS.isSelfSimilarMeasure_map_infinitePi _

/-- **The Cantor measure is a Hausdorff measure.** The Cantor measure is the restriction to the
middle-thirds Cantor set of the Hausdorff measure of dimension `log 2 / log 3`. -/
theorem cantorStieltjesFunction_measure_eq_hausdorffMeasure_restrict :
    cantorStieltjesFunction.measure = (μH[Real.log 2 / Real.log 3]).restrict cantorSet := by
  have h := isSelfSimilarMeasure_cantorStieltjesFunction_measure
  rw [cantorIFS] at h
  simpa using h.eq_hausdorffMeasure_restrict_symmetricCantor (by norm_num) isAttractor_cantorIFS

/-- **Sharp mass bound for the Cantor measure.** The Cantor measure of any set is at most the power
`log 2 / log 3` of its diameter, with equality for the Cantor set. -/
theorem cantorStieltjesFunction_measure_le_ediam_rpow (t : Set ℝ) :
    cantorStieltjesFunction.measure t ≤ ediam t ^ (Real.log 2 / Real.log 3) := by
  rw [cantorStieltjesFunction_measure_eq_hausdorffMeasure_restrict,
    Measure.restrict_apply' isCompact_cantorSet.measurableSet]
  simpa using hausdorffMeasure_symmetricCantor_inter_le (c := 1 / 3) (by norm_num) (by norm_num)
    isCompact_cantorSet (((isAttractor_symmetricCantorIFS_iff _ _).1 isAttractor_cantorIFS).2.2) t

/-- The Cantor measure satisfies the ball condition of the mass distribution principle in the
dimension `s = log 2 / log 3`: a closed ball of radius `r` has mass at most `2 r ^ s`. -/
theorem cantorStieltjesFunction_measure_closedBall_le (x r : ℝ) :
    cantorStieltjesFunction.measure (closedBall x r) ≤
      2 * ENNReal.ofReal r ^ (Real.log 2 / Real.log 3) := by
  have hs₀ : 0 ≤ Real.log 2 / Real.log 3 := by positivity
  have hs₁ : Real.log 2 / Real.log 3 ≤ 1 :=
    (div_le_one (Real.log_pos (by norm_num))).2 (Real.log_le_log two_pos (by norm_num))
  calc cantorStieltjesFunction.measure (closedBall x r)
      ≤ ediam (closedBall x r) ^ (Real.log 2 / Real.log 3) :=
        cantorStieltjesFunction_measure_le_ediam_rpow _
    _ = 2 ^ (Real.log 2 / Real.log 3) * ENNReal.ofReal r ^ (Real.log 2 / Real.log 3) := by
        rw [Real.closedBall_eq_Icc, Real.ediam_Icc, ← ENNReal.mul_rpow_of_nonneg _ _ hs₀,
          ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
        ring_nf
    _ ≤ 2 * ENNReal.ofReal r ^ (Real.log 2 / Real.log 3) := by
        gcongr
        simpa using ENNReal.rpow_le_rpow_of_exponent_le one_le_two hs₁

/-- **Hölder continuity of the Cantor function.** The Cantor function `C` satisfies
`|C x - C y| ≤ |x - y| ^ (log 2 / log 3)` for all `x` and `y`. -/
theorem holderWith_cantorFunction :
    HolderWith 1 (Real.log 2 / Real.log 3).toNNReal cantorFunction := by
  intro x y
  wlog h : y ≤ x generalizing x y
  · simpa only [edist_comm] using this y x (le_of_not_ge h)
  rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (monotone_cantorFunction h)),
    Real.coe_toNNReal _ (by positivity), ENNReal.coe_one, one_mul]
  calc ENNReal.ofReal (cantorFunction x - cantorFunction y)
      = cantorStieltjesFunction.measure (Ioc y x) := by
        rw [StieltjesFunction.measure_Ioc, coe_cantorStieltjesFunction]
    _ ≤ ediam (Ioc y x) ^ (Real.log 2 / Real.log 3) :=
        cantorStieltjesFunction_measure_le_ediam_rpow _
    _ = edist x y ^ (Real.log 2 / Real.log 3) := by
        rw [Real.ediam_Ioc, edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]

end TauCeti
