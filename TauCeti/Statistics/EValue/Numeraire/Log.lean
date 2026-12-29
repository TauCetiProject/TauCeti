/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Analysis.Convex.CountableDomination

/-!
# Existence and uniqueness of numeraires for the logarithm

Let `𝓔` be a set of functions `Ω → [0, ∞]` and `P` a finite measure. A *numeraire* of `𝓔` for the
logarithm is an element `X` of `𝓔` such that
`∫⁻ Y / X ∂P ≤ P {X ≠ 0 ∧ X ≠ ∞}` for every `Y ∈ 𝓔`,
where quotients are those of `ℝ≥0∞`, with `0 / 0 = ∞ / ∞ = 0`. The right-hand side is the integral
of `X / X`, so this is the first-order condition for `X` to maximize the expected logarithm
`∫ log X ∂P` in `𝓔`. The main example is the set of the e-variables of a set `S` of measures, the
null hypothesis: the measurable functions with integral at most `1` for every measure of `S`. The
numeraire is then the best e-variable against the alternative `P`.

This file proves that a convex set of functions which contains `1` and is closed under the lower
limit of sequences has a numeraire. There is no assumption on the greatest expected logarithm, which
may be infinite, and for a null hypothesis there is no dominating measure. A numeraire is unique up
to `P`-null sets.

## Main results

* `Convex.exists_forall_lintegral_div_le`: existence of a numeraire for the logarithm.
* `TauCeti.exists_forall_lintegral_div_le_of_measure_univ_le_one`: the case of the e-variables of a
  set of measures of mass at most `1`.
* `TauCeti.ae_eq_of_lintegral_div_le`: uniqueness.
* `Convex.exists_forall_lintegral_div_mul_one_add_le`: existence of a numeraire for the bounded
  utility `x ↦ log ((x⁻¹ + c)⁻¹)`.

## Implementation notes

The bounded utilities come first. The opposite of `x ↦ log ((x⁻¹ + 1)⁻¹)` is nonnegative, so its
integral is defined for every function, and it is uniformly convex for a bounded distance on
`[0, ∞]`. A minimizing sequence is therefore Cauchy in measure, and the lower limit of a subsequence
is a minimizer. The first-order condition is the statement for `c = 1`, and the general case follows
by scaling.

For the logarithm, let `X k` be a numeraire for `c = 4 ^ (-k)`. Up to null sets, all these functions
are infinite on the same set. On its complement `T` they are bounded by `2 ^ (k + 1) * W` for one
element `W` of the set of functions, so `4 ^ (-k) * X k` tends to `0`. The sum of the first-order
conditions of `X j` and `X k`, each one tested against the other function, bounds the integral over
`T` of a squared distance between them by a quantity which tends to `0`, since
`X j / X k + X k / X j ≥ 2` with equality only if they are equal. So the sequence is again Cauchy in
measure, and the first-order condition passes to the limit by Fatou's lemma. This replaces the
extraction of convergent convex combinations (Komlós' lemma) used in the literature.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*, Ann.
  Statist. 53 (2025), 1015–1043; arXiv:2402.18810. Theorem 2.6 is the existence for the e-variables
  of a null hypothesis, and the uniqueness is explained after Definition 2.1.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓔 : Set (Ω → ℝ≥0∞)}

/-! ### A bounded distance on `[0, ∞]` and almost everywhere convergence -/

/-- The square of the distance between the images of `x` and `y` by the decreasing homeomorphism
`x ↦ (1 + x)⁻¹` from `[0, ∞]` to `[0, 1]`. -/
private noncomputable def sqDist (x y : ℝ≥0∞) : ℝ≥0∞ :=
  ‖(1 + x)⁻¹.toReal - (1 + y)⁻¹.toReal‖ₑ ^ 2

private theorem exists_eq_ofReal {x : ℝ≥0∞} (hx : x ≠ ∞) : ∃ r : ℝ, 0 ≤ r ∧ x = .ofReal r :=
  ⟨x.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hx).symm⟩

private theorem exists_pos_eq_ofReal {x : ℝ≥0∞} (hx0 : x ≠ 0) (hx : x ≠ ∞) :
    ∃ r : ℝ, 0 < r ∧ x = .ofReal r :=
  ⟨x.toReal, ENNReal.toReal_pos hx0 hx, (ENNReal.ofReal_toReal hx).symm⟩

private theorem toReal_inv_one_add_ofReal {x : ℝ} (hx : 0 ≤ x) :
    (1 + ENNReal.ofReal x)⁻¹.toReal = (1 + x)⁻¹ := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hx, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity)]

private theorem sq_sub_inv_one_add_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((1 + x)⁻¹ - (1 + y)⁻¹) ^ 2 = (x - y) ^ 2 / ((1 + x) ^ 2 * (1 + y) ^ 2) := by
  field_simp
  ring

private theorem sq_sub_inv_one_add_le_one {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((1 + x)⁻¹ - (1 + y)⁻¹) ^ 2 ≤ 1 := by
  have hx1 : (1 + x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hy1 : (1 + y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hx0 : 0 ≤ (1 + x)⁻¹ := by positivity
  have hy0 : 0 ≤ (1 + y)⁻¹ := by positivity
  exact (sq_le_one_iff_abs_le_one _).2 (abs_le.2 ⟨by linarith, by linarith⟩)

private theorem sqDist_ofReal {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    sqDist (.ofReal x) (.ofReal y) = .ofReal (((1 + x)⁻¹ - (1 + y)⁻¹) ^ 2) := by
  rw [sqDist, toReal_inv_one_add_ofReal hx, toReal_inv_one_add_ofReal hy,
    Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private theorem sqDist_comm (x y : ℝ≥0∞) : sqDist x y = sqDist y x := by
  rw [sqDist, sqDist, eNorm_sub_rev]

private theorem sqDist_top_ofReal {x : ℝ} (hx : 0 ≤ x) :
    sqDist ∞ (.ofReal x) = .ofReal ((1 + x)⁻¹ ^ 2) := by
  rw [sqDist, toReal_inv_one_add_ofReal hx, Real.eNorm_eq_ofReal_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp

@[simp]
private theorem sqDist_self (x : ℝ≥0∞) : sqDist x x = 0 := by simp [sqDist]

private theorem sqDist_eq_zero {x y : ℝ≥0∞} : sqDist x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ sqDist_self x⟩
  rw [sqDist, sq_eq_zero_iff, eNorm_eq_zero, sub_eq_zero,
    ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), inv_inj] at h
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 h

/-- A sequence of functions with values in `[0, ∞]` which is Cauchy for the integral of `sqDist` has
a subsequence which converges almost everywhere in `[0, ∞]`. -/
private theorem exists_strictMono_ae_exists_tendsto [IsFiniteMeasure P] {X : ℕ → Ω → ℝ≥0∞}
    (hX : ∀ n, AEMeasurable (X n) P) {b : ℕ → ℝ≥0∞} (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ n m, ∫⁻ ω, sqDist (X n ω) (X m ω) ∂P ≤ b n + b m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, ∃ l, Tendsto (fun n ↦ X (φ n) ω) atTop (𝓝 l) := by
  let f (n : ℕ) (ω : Ω) : ℝ := (1 + X n ω)⁻¹.toReal
  have hf (n : ℕ) : MemLp (f n) 2 P := by
    refine MemLp.of_bound ((hX n).const_add 1).inv.ennreal_toReal.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)
  have h_cauchy : CauchySeq fun n ↦ (hf n).toLp := by
    rw [Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
    have hb' : Tendsto (fun p : ℕ × ℕ ↦ (b p.1 + b p.2) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      simpa using ((hb.comp tendsto_fst).add (hb.comp tendsto_snd)).ennrpow_const (1 / 2 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb' (fun _ ↦ zero_le)
      fun p ↦ ?_
    dsimp only
    rw [eLpNorm_congr_ae ((hf p.1).coeFn_toLp.sub (hf p.2).coeFn_toLp),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
    · simpa [sqDist, f] using ENNReal.rpow_le_rpow (h p.1 p.2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    · exact ((hf p.1).sub (hf p.2)).aestronglyMeasurable
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete h_cauchy
  obtain ⟨φ, hφ, h_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [h_lim, ae_all_iff.2 fun n ↦ (hf n).coeFn_toLp] with ω hω hfω
  refine ⟨(ENNReal.ofReal (g ω))⁻¹ - 1, ?_⟩
  have h_eq (n : ℕ) : X (φ n) ω = (ENNReal.ofReal ((hf (φ n)).toLp (f (φ n)) ω))⁻¹ - 1 := by
    rw [hfω, ENNReal.ofReal_toReal (by simp), inv_inv, ENNReal.add_sub_cancel_left (by simp)]
  simp_rw [h_eq]
  exact ENNReal.Tendsto.sub ((ENNReal.tendsto_ofReal hω).inv)
    tendsto_const_nhds (Or.inr (by simp))

/-! ### The function `x ↦ log (1 + x⁻¹)` -/

/-- The function `x ↦ log (1 + x⁻¹)` from `[0, ∞]` to `[0, ∞]`. It is the opposite of the bounded
utility `x ↦ log ((x⁻¹ + 1)⁻¹)`. -/
private noncomputable def logOneAddInv (x : ℝ≥0∞) : ℝ≥0∞ := (ENNReal.log (1 + x⁻¹)).toENNReal

private theorem continuous_logOneAddInv : Continuous logOneAddInv :=
  EReal.continuous_toENNReal.comp <| ENNReal.continuous_log.comp <|
    continuous_const.add (continuous_inv (G := ℝ≥0∞))

private theorem antitone_logOneAddInv : Antitone logOneAddInv := fun x y hxy ↦
  EReal.toENNReal_le_toENNReal (ENNReal.log_monotone (by gcongr))

@[simp]
private theorem logOneAddInv_zero : logOneAddInv 0 = ∞ := by simp [logOneAddInv]

@[simp]
private theorem logOneAddInv_top : logOneAddInv ∞ = 0 := by simp [logOneAddInv]

private theorem logOneAddInv_ofReal {x : ℝ} (hx : 0 < x) :
    logOneAddInv (.ofReal x) = .ofReal (Real.log (1 + x⁻¹)) := by
  rw [logOneAddInv, ← ENNReal.ofReal_inv_of_pos hx, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.log_ofReal_of_pos (by positivity),
    EReal.real_coe_toENNReal]

private theorem inv_one_add_le_log {x : ℝ} (hx : 0 < x) : (1 + x)⁻¹ ≤ Real.log (1 + x⁻¹) := by
  refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos (by positivity))
  field_simp
  ring

/-- Uniform convexity of `x ↦ log (1 + x⁻¹)` at midpoints, for positive real numbers. -/
private theorem log_midpoint_add_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (1 + (2⁻¹ * x + 2⁻¹ * y)⁻¹) + 10⁻¹ * ((1 + x)⁻¹ - (1 + y)⁻¹) ^ 2
      ≤ 2⁻¹ * Real.log (1 + x⁻¹) + 2⁻¹ * Real.log (1 + y⁻¹) := by
  have hd_eq := sq_sub_inv_one_add_eq hx.le hy.le
  have hd1 := sq_sub_inv_one_add_le_one hx.le hy.le
  set d := ((1 + x)⁻¹ - (1 + y)⁻¹) ^ 2
  have hd0 : 0 ≤ d := sq_nonneg _
  -- the product of the values at `x` and `y` exceeds the square of the value at the midpoint
  have h_mul : (1 + (2⁻¹ * x + 2⁻¹ * y)⁻¹) ^ 2 * (1 + d / 4) ≤ (1 + x⁻¹) * (1 + y⁻¹) := by
    have h_eq : (1 + x⁻¹) * (1 + y⁻¹) = (1 + (2⁻¹ * x + 2⁻¹ * y)⁻¹) ^ 2 *
        (1 + (x - y) ^ 2 * (x + y + 1) / (x * y * (x + y + 2) ^ 2)) := by
      field_simp
      ring
    rw [h_eq]
    gcongr ?_ * (1 + ?_)
    rw [hd_eq, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : x * y * (x + y + 2) ^ 2 ≤ (x + y + 1) * ((1 + x) ^ 2 * (1 + y) ^ 2 * 4) := by
      have h1 : x * y ≤ (1 + x) * (1 + y) := by nlinarith
      have h2 : x + y + 2 ≤ 2 * ((1 + x) * (1 + y)) := by nlinarith [mul_pos hx hy]
      have h3 : x + y + 2 ≤ 2 * (x + y + 1) := by linarith
      calc x * y * (x + y + 2) ^ 2 = (x * y) * (x + y + 2) * (x + y + 2) := by ring
        _ ≤ ((1 + x) * (1 + y)) * (2 * ((1 + x) * (1 + y))) * (2 * (x + y + 1)) := by gcongr
        _ = _ := by ring
    calc (x - y) ^ 2 * (x * y * (x + y + 2) ^ 2)
        ≤ (x - y) ^ 2 * ((x + y + 1) * ((1 + x) ^ 2 * (1 + y) ^ 2 * 4)) := by gcongr
      _ = _ := by ring
  have h_log : d / 5 ≤ Real.log (1 + d / 4) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
    have : 1 - (1 + d / 4)⁻¹ = d / (4 + d) := by field_simp; ring
    rw [this]
    gcongr
    linarith
  have := Real.log_le_log (by positivity) h_mul
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at this
  push_cast at this
  linarith

private theorem inv_mul_sqDist_top_le (x : ℝ≥0∞) : 10⁻¹ * sqDist ∞ x ≤ 2⁻¹ * logOneAddInv x := by
  obtain rfl | hx0 := eq_or_ne x 0
  · simp [ENNReal.mul_top]
  obtain rfl | hx := eq_or_ne x ∞
  · simp
  obtain ⟨x, hx_pos, rfl⟩ := exists_pos_eq_ofReal hx0 hx
  rw [logOneAddInv_ofReal hx_pos, sqDist_top_ofReal hx_pos.le]
  gcongr ?_ * ENNReal.ofReal ?_
  · exact ENNReal.inv_le_inv.2 (by norm_num)
  · refine le_trans (pow_le_of_le_one (by positivity) ?_ two_ne_zero) (inv_one_add_le_log hx_pos)
    exact inv_le_one_of_one_le₀ (by linarith)

/-- Uniform convexity of `logOneAddInv` at midpoints. -/
private theorem logOneAddInv_midpoint_add_le (x y : ℝ≥0∞) :
    logOneAddInv (2⁻¹ * x + 2⁻¹ * y) + 10⁻¹ * sqDist x y
      ≤ 2⁻¹ * logOneAddInv x + 2⁻¹ * logOneAddInv y := by
  obtain rfl | hx0 := eq_or_ne x 0
  · simp [ENNReal.mul_top]
  obtain rfl | hy0 := eq_or_ne y 0
  · simp [ENNReal.mul_top]
  obtain rfl | hx := eq_or_ne x ∞
  · simpa [ENNReal.mul_top] using inv_mul_sqDist_top_le y
  obtain rfl | hy := eq_or_ne y ∞
  · simpa [ENNReal.mul_top, sqDist_comm] using inv_mul_sqDist_top_le x
  obtain ⟨x, hx_pos, rfl⟩ := exists_pos_eq_ofReal hx0 hx
  obtain ⟨y, hy_pos, rfl⟩ := exists_pos_eq_ofReal hy0 hy
  have h2 : (2⁻¹ : ℝ≥0∞) = .ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have h10 : (10⁻¹ : ℝ≥0∞) = .ofReal 10⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hlog {z : ℝ} (hz : 0 < z) : 0 ≤ Real.log (1 + z⁻¹) :=
    Real.log_nonneg (by linarith [inv_pos.2 hz])
  have := hlog hx_pos
  have := hlog hy_pos
  have := hlog (z := 2⁻¹ * x + 2⁻¹ * y) (by positivity)
  rw [sqDist_ofReal hx_pos.le hy_pos.le, h2, h10, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    logOneAddInv_ofReal (by positivity), logOneAddInv_ofReal hx_pos, logOneAddInv_ofReal hy_pos,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (log_midpoint_add_le hx_pos hy_pos)

/-- The tangent inequality for `logOneAddInv`, between `x` and `z = (1 - t) x + t y`: it bounds the
increment `logOneAddInv x - logOneAddInv z` from below by `t (y - x) / (z (1 + x))`. -/
private theorem logOneAddInv_add_le (x : ℝ≥0∞) {y t : ℝ≥0∞} (hy : y ≠ ∞) (ht : t < 1) :
    logOneAddInv ((1 - t) * x + t * y) + t * (y / (((1 - t) * x + t * y) * (1 + x)))
      ≤ logOneAddInv x + t * (x / (((1 - t) * x + t * y) * (1 + x))) := by
  obtain rfl | hx0 := eq_or_ne x 0
  · simp
  obtain rfl | hx := eq_or_ne x ∞
  · simp [ENNReal.mul_top, (tsub_pos_of_lt ht).ne', ENNReal.div_top]
  obtain ⟨x, hx_pos, rfl⟩ := exists_pos_eq_ofReal hx0 hx
  obtain ⟨y, hy0, rfl⟩ := exists_eq_ofReal hy
  obtain ⟨t, ht0, rfl⟩ := exists_eq_ofReal ht.ne_top
  have ht1 : 0 < 1 - t := sub_pos.2 (ENNReal.ofReal_lt_one.1 ht)
  have hz : 0 < (1 - t) * x + t * y := by positivity
  have hlog {z : ℝ} (hz : 0 < z) : 0 ≤ Real.log (1 + z⁻¹) :=
    Real.log_nonneg (by linarith [inv_pos.2 hz])
  have := hlog hx_pos
  have := hlog hz
  have hz_eq : (1 - ENNReal.ofReal t) * .ofReal x + .ofReal t * .ofReal y
      = .ofReal ((1 - t) * x + t * y) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul ht1.le,
      ENNReal.ofReal_mul ht0, ENNReal.ofReal_sub _ ht0, ENNReal.ofReal_one]
  rw [hz_eq, logOneAddInv_ofReal hz, logOneAddInv_ofReal hx_pos, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one hx_pos.le, ← ENNReal.ofReal_mul hz.le,
    ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity),
    ← ENNReal.ofReal_mul ht0, ← ENNReal.ofReal_mul ht0,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := Real.log_le_sub_one_of_pos
    (show 0 < (1 + ((1 - t) * x + t * y)⁻¹) / (1 + x⁻¹) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h
  have h_eq : (1 + ((1 - t) * x + t * y)⁻¹) / (1 + x⁻¹) - 1
      = t * (x / (((1 - t) * x + t * y) * (1 + x)))
        - t * (y / (((1 - t) * x + t * y) * (1 + x))) := by
    field_simp
    ring
  linarith

/-! ### Numeraires for the bounded logarithms -/

/-- Two functions at which the integral of `logOneAddInv` almost attains a lower bound `i` of its
value at their midpoint are close to each other. -/
private theorem lintegral_sqDist_le {X Y : Ω → ℝ≥0∞} {i a b : ℝ≥0∞} (hX : AEMeasurable X P)
    (hi : i ≠ ∞) (hXi : ∫⁻ ω, logOneAddInv (X ω) ∂P ≤ i + a)
    (hYi : ∫⁻ ω, logOneAddInv (Y ω) ∂P ≤ i + b)
    (h_mid : i ≤ ∫⁻ ω, logOneAddInv (2⁻¹ * X ω + 2⁻¹ * Y ω) ∂P) :
    ∫⁻ ω, sqDist (X ω) (Y ω) ∂P ≤ 5 * a + 5 * b := by
  have hψX : AEMeasurable (fun ω ↦ logOneAddInv (X ω)) P :=
    continuous_logOneAddInv.measurable.comp_aemeasurable hX
  have h10 : (10⁻¹ * 5 : ℝ≥0∞) = 2⁻¹ := by
    rw [show (10 : ℝ≥0∞) = 2 * 5 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top, mul_one]
  have h : i + 10⁻¹ * ∫⁻ ω, sqDist (X ω) (Y ω) ∂P ≤ i + 10⁻¹ * (5 * a + 5 * b) := by
    calc i + 10⁻¹ * ∫⁻ ω, sqDist (X ω) (Y ω) ∂P
        ≤ ∫⁻ ω, logOneAddInv (2⁻¹ * X ω + 2⁻¹ * Y ω) + 10⁻¹ * sqDist (X ω) (Y ω) ∂P := by
          rw [← lintegral_const_mul' _ _ (by simp)]
          exact (add_le_add_left h_mid _).trans (le_lintegral_add _ _)
      _ ≤ ∫⁻ ω, 2⁻¹ * logOneAddInv (X ω) + 2⁻¹ * logOneAddInv (Y ω) ∂P :=
          lintegral_mono fun ω ↦ logOneAddInv_midpoint_add_le _ _
      _ = 2⁻¹ * ∫⁻ ω, logOneAddInv (X ω) ∂P + 2⁻¹ * ∫⁻ ω, logOneAddInv (Y ω) ∂P := by
          rw [lintegral_add_left' (hψX.const_mul _), lintegral_const_mul' _ _ (by simp),
            lintegral_const_mul' _ _ (by simp)]
      _ ≤ 2⁻¹ * (i + a) + 2⁻¹ * (i + b) := by gcongr
      _ = (2⁻¹ + 2⁻¹) * i + (2⁻¹ * a + 2⁻¹ * b) := by ring
      _ = i + 10⁻¹ * (5 * a + 5 * b) := by
          rw [ENNReal.inv_two_add_inv_two, one_mul, mul_add, ← mul_assoc, ← mul_assoc, h10]
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1
    ((ENNReal.add_le_add_iff_left hi).1 h)

/-- The integral of `logOneAddInv` has a minimizer in a convex set of functions which is closed
under the lower limit of sequences. -/
private theorem exists_forall_lintegral_logOneAddInv_le [IsFiniteMeasure P] (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (h_liminf : ∀ X : ℕ → Ω → ℝ≥0∞, (∀ n, X n ∈ 𝓔) → (fun ω ↦ liminf (X · ω) atTop) ∈ 𝓔)
    (h_meas : ∀ X ∈ 𝓔, AEMeasurable X P)
    (h_top : ⨅ X ∈ 𝓔, ∫⁻ ω, logOneAddInv (X ω) ∂P ≠ ∞) :
    ∃ X ∈ 𝓔, ∀ Y ∈ 𝓔, ∫⁻ ω, logOneAddInv (X ω) ∂P ≤ ∫⁻ ω, logOneAddInv (Y ω) ∂P := by
  set i := ⨅ X ∈ 𝓔, ∫⁻ ω, logOneAddInv (X ω) ∂P with hi
  have hψ {X : Ω → ℝ≥0∞} (hX : X ∈ 𝓔) : AEMeasurable (fun ω ↦ logOneAddInv (X ω)) P :=
    continuous_logOneAddInv.measurable.comp_aemeasurable (h_meas X hX)
  -- a minimizing sequence
  have h_seq (n : ℕ) : ∃ X ∈ 𝓔, ∫⁻ ω, logOneAddInv (X ω) ∂P < i + (n : ℝ≥0∞)⁻¹ := by
    simpa [hi, iInf_lt_iff] using ENNReal.lt_add_right h_top
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
  choose X hX hX_lt using h_seq
  -- by uniform convexity, the sequence is Cauchy for the integral of `sqDist`
  have h_cauchy (n m : ℕ) : ∫⁻ ω, sqDist (X n ω) (X m ω) ∂P
      ≤ 5 * (n : ℝ≥0∞)⁻¹ + 5 * (m : ℝ≥0∞)⁻¹ :=
    lintegral_sqDist_le (h_meas _ (hX n)) h_top (hX_lt n).le (hX_lt m).le
      (biInf_le _ (h𝓔 (hX n) (hX m) zero_le zero_le ENNReal.inv_two_add_inv_two))
  have h_lim : Tendsto (fun n : ℕ ↦ 5 * (n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr (ENNReal.ofNat_ne_top (n := 5)))
  obtain ⟨φ, hφ, h_ae⟩ :=
    exists_strictMono_ae_exists_tendsto (fun n ↦ h_meas _ (hX n)) h_lim h_cauchy
  refine ⟨_, h_liminf _ fun n ↦ hX (φ n), fun Y hY ↦ ?_⟩
  -- the lower limit of the subsequence is a minimizer by Fatou's lemma
  calc ∫⁻ ω, logOneAddInv (liminf (fun n ↦ X (φ n) ω) atTop) ∂P
      ≤ ∫⁻ ω, liminf (fun n ↦ logOneAddInv (X (φ n) ω)) atTop ∂P := by
        refine lintegral_mono_ae (h_ae.mono fun ω ⟨l, hl⟩ ↦ ?_)
        rw [hl.liminf_eq]
        exact ((continuous_logOneAddInv.tendsto l).comp hl).liminf_eq.ge
    _ ≤ liminf (fun n ↦ ∫⁻ ω, logOneAddInv (X (φ n) ω) ∂P) atTop :=
        lintegral_liminf_le' fun n ↦ hψ (hX _)
    _ ≤ liminf (fun n ↦ i + (φ n : ℝ≥0∞)⁻¹) atTop :=
        liminf_le_liminf (.of_forall fun n ↦ (hX_lt _).le)
    _ = i := by
        simpa using ((tendsto_const_nhds (x := i)).add
          (ENNReal.tendsto_inv_nat_nhds_zero.comp hφ.tendsto_atTop)).liminf_eq
    _ ≤ ∫⁻ ω, logOneAddInv (Y ω) ∂P := biInf_le _ hY

private theorem div_mul_one_add_le {s x z : ℝ≥0∞} (hs : s < 1) (hz : (1 - s) * x ≤ z) :
    x / (z * (1 + x)) ≤ (1 - s)⁻¹ * (1 + x)⁻¹ := by
  have hs' : 1 - s ≠ 0 := (tsub_pos_of_lt hs).ne'
  have h0 : (1 - s) * x ≠ 0 ∨ 1 + x ≠ ∞ := by by_cases hx : x = 0 <;> simp [hx, hs']
  calc x / (z * (1 + x)) ≤ x / ((1 - s) * x * (1 + x)) := by gcongr
    _ = (1 - s)⁻¹ * (1 + x)⁻¹ * (x * x⁻¹) := by
        rw [div_eq_mul_inv, ENNReal.mul_inv h0 (Or.inr (by simp)),
          ENNReal.mul_inv (Or.inl hs') (Or.inl (by simp))]
        ring
    _ ≤ (1 - s)⁻¹ * (1 + x)⁻¹ := mul_le_of_le_one_right' (ENNReal.mul_inv_le_one _)

/-- An approximate first-order condition for a minimizer of the integral of `logOneAddInv`, with the
function `Y` truncated at `n`. -/
private theorem lintegral_min_div_le (h𝓔 : Convex ℝ≥0∞ 𝓔)
    {X Y : Ω → ℝ≥0∞} (hX : X ∈ 𝓔) (hY : Y ∈ 𝓔) (hX_meas : AEMeasurable X P)
    (hY_meas : AEMeasurable Y P) (h_top : ∫⁻ ω, logOneAddInv (X ω) ∂P ≠ ∞)
    (h_min : ∀ Z ∈ 𝓔, ∫⁻ ω, logOneAddInv (X ω) ∂P ≤ ∫⁻ ω, logOneAddInv (Z ω) ∂P) (n : ℕ) :
    ∫⁻ ω, min (Y ω) n / ((X ω + ((n + 2 : ℕ) : ℝ≥0∞)⁻¹) * (1 + X ω)) ∂P
      ≤ (1 - ((n + 2 : ℕ) : ℝ≥0∞)⁻¹)⁻¹ * ∫⁻ ω, (1 + X ω)⁻¹ ∂P := by
  -- move from `X` towards `Y` with a weight `t` such that `t * n ≤ s`
  set s : ℝ≥0∞ := ((n + 2 : ℕ) : ℝ≥0∞)⁻¹ with hs
  have hs1 : s < 1 := ENNReal.inv_lt_one.2 (by exact_mod_cast (by omega : 1 < n + 2))
  have hs0 : s ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hsn : s * n ≤ 1 := by
    rw [hs, mul_comm, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast (by omega : n ≤ n + 2))
  set t := s * s with ht_def
  have hts : t ≤ s := mul_le_of_le_one_left' hs1.le
  have ht1 : t < 1 := hts.trans_lt hs1
  have ht0 : t ≠ 0 := mul_ne_zero hs0 hs0
  let z (ω : Ω) : ℝ≥0∞ := (1 - t) * X ω + t * min (Y ω) n
  have hψ {Z : Ω → ℝ≥0∞} (hZ : AEMeasurable Z P) : AEMeasurable (fun ω ↦ logOneAddInv (Z ω)) P :=
    continuous_logOneAddInv.measurable.comp_aemeasurable hZ
  have h_le : ∫⁻ ω, logOneAddInv (X ω) ∂P ≤ ∫⁻ ω, logOneAddInv (z ω) ∂P := by
    refine (h_min _ (h𝓔 hX hY zero_le zero_le (tsub_add_cancel_of_le ht1.le))).trans
      (lintegral_mono fun ω ↦ antitone_logOneAddInv ?_)
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    gcongr
    exact min_le_left _ _
  have h_int : ∫⁻ ω, logOneAddInv (X ω) ∂P + t * ∫⁻ ω, min (Y ω) n / (z ω * (1 + X ω)) ∂P
      ≤ ∫⁻ ω, logOneAddInv (X ω) ∂P + t * ∫⁻ ω, X ω / (z ω * (1 + X ω)) ∂P := by
    refine (add_le_add_left h_le _).trans ?_
    rw [← lintegral_const_mul' _ _ ht1.ne_top, ← lintegral_const_mul' _ _ ht1.ne_top,
      ← lintegral_add_left' (hψ (by fun_prop)), ← lintegral_add_left' (hψ hX_meas)]
    exact lintegral_mono fun ω ↦ logOneAddInv_add_le _ (by simp) ht1
  have h_int' := (ENNReal.mul_le_mul_iff_right ht0 ht1.ne_top).1
    ((ENNReal.add_le_add_iff_left h_top).1 h_int)
  calc ∫⁻ ω, min (Y ω) n / ((X ω + s) * (1 + X ω)) ∂P
      ≤ ∫⁻ ω, min (Y ω) n / (z ω * (1 + X ω)) ∂P := by
        gcongr with ω
        refine add_le_add (mul_le_of_le_one_left' tsub_le_self) ?_
        calc t * min (Y ω) n ≤ s * (s * n) := by
              rw [ht_def, mul_assoc]; gcongr; exact min_le_right _ _
          _ ≤ s := mul_le_of_le_one_right' hsn
    _ ≤ ∫⁻ ω, X ω / (z ω * (1 + X ω)) ∂P := h_int'
    _ ≤ ∫⁻ ω, (1 - s)⁻¹ * (1 + X ω)⁻¹ ∂P :=
        lintegral_mono fun ω ↦ div_mul_one_add_le hs1 (le_add_right (by gcongr))
    _ = (1 - s)⁻¹ * ∫⁻ ω, (1 + X ω)⁻¹ ∂P :=
        lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hs1).ne')

/-- The first-order condition for a minimizer of the integral of `logOneAddInv`. -/
private theorem lintegral_div_mul_one_add_le (h𝓔 : Convex ℝ≥0∞ 𝓔)
    {X Y : Ω → ℝ≥0∞} (hX : X ∈ 𝓔) (hY : Y ∈ 𝓔) (hX_meas : AEMeasurable X P)
    (hY_meas : AEMeasurable Y P) (h_top : ∫⁻ ω, logOneAddInv (X ω) ∂P ≠ ∞)
    (h_min : ∀ Z ∈ 𝓔, ∫⁻ ω, logOneAddInv (X ω) ∂P ≤ ∫⁻ ω, logOneAddInv (Z ω) ∂P) :
    ∫⁻ ω, Y ω / (X ω * (1 + X ω)) ∂P ≤ ∫⁻ ω, (1 + X ω)⁻¹ ∂P := by
  let s (n : ℕ) : ℝ≥0∞ := ((n + 2 : ℕ) : ℝ≥0∞)⁻¹
  have hs : Tendsto s atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 2)
  have h_approx (n : ℕ) := lintegral_min_div_le h𝓔 hX hY hX_meas hY_meas h_top h_min n
  -- pass to the limit in the approximate conditions, by Fatou's lemma
  calc ∫⁻ ω, Y ω / (X ω * (1 + X ω)) ∂P
      ≤ ∫⁻ ω, liminf (fun n : ℕ ↦ min (Y ω) n / ((X ω + s n) * (1 + X ω))) atTop ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        have h_min : Tendsto (fun n : ℕ ↦ min (Y ω) n) atTop (𝓝 (Y ω)) := by
          simpa using (tendsto_const_nhds (x := Y ω)).min ENNReal.tendsto_nat_nhds_top
        have h_den : Tendsto (fun n ↦ ((X ω + s n) * (1 + X ω))⁻¹) atTop
            (𝓝 (X ω * (1 + X ω))⁻¹) := by
          refine (ENNReal.Tendsto.mul_const (b := 1 + X ω) ?_ ?_).inv
          · simpa using (tendsto_const_nhds (x := X ω)).add hs
          · by_cases h0 : X ω = 0 <;> simp [h0]
        have h := ENNReal.le_liminf_mul (f := atTop) (u := fun n : ℕ ↦ min (Y ω) n)
          (v := fun n ↦ ((X ω + s n) * (1 + X ω))⁻¹)
        rwa [h_min.liminf_eq, h_den.liminf_eq] at h
    _ ≤ liminf (fun n : ℕ ↦ ∫⁻ ω, min (Y ω) n / ((X ω + s n) * (1 + X ω)) ∂P) atTop :=
        lintegral_liminf_le' fun n ↦ by fun_prop
    _ ≤ liminf (fun n : ℕ ↦ (1 - s n)⁻¹ * ∫⁻ ω, (1 + X ω)⁻¹ ∂P) atTop :=
        liminf_le_liminf (.of_forall h_approx)
    _ = ∫⁻ ω, (1 + X ω)⁻¹ ∂P := by
        refine Tendsto.liminf_eq ?_
        have h1 : Tendsto (fun n ↦ (1 - s n)⁻¹) atTop (𝓝 1) := by
          simpa using (ENNReal.Tendsto.sub tendsto_const_nhds hs (Or.inl ENNReal.one_ne_top)).inv
        simpa using ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero)

/-- **Existence of a numeraire for a bounded logarithm.** Let `P` be a finite measure and `𝓔`
a convex set of functions which contains `1` and is closed under the lower limit of sequences. For
`0 < c < ∞` there is `X ∈ 𝓔` such that `∫⁻ Y / (X * (1 + c * X)) ∂P ≤ ∫⁻ (1 + c * X)⁻¹ ∂P` for every
`Y ∈ 𝓔`. This is the first-order condition for `X` to maximize in `𝓔` the expectation of the utility
`x ↦ log ((x⁻¹ + c)⁻¹)`, whose derivative is `x ↦ 1 / (x * (1 + c * x))`. This utility is at most
`log c⁻¹`, its value at `∞`, and it increases to the logarithm as `c` decreases to `0`. -/
theorem _root_.Convex.exists_forall_lintegral_div_mul_one_add_le [IsFiniteMeasure P]
    (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (h_liminf : ∀ X : ℕ → Ω → ℝ≥0∞, (∀ n, X n ∈ 𝓔) → (fun ω ↦ liminf (X · ω) atTop) ∈ 𝓔)
    (h_meas : ∀ X ∈ 𝓔, AEMeasurable X P) (h_one : 1 ∈ 𝓔) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    ∃ X ∈ 𝓔, ∀ Y ∈ 𝓔, ∫⁻ ω, Y ω / (X ω * (1 + c * X ω)) ∂P ≤ ∫⁻ ω, (1 + c * X ω)⁻¹ ∂P := by
  -- the class of the functions `c * X` for `X ∈ 𝓔`
  let 𝓕 : Set (Ω → ℝ≥0∞) := {X | c⁻¹ • X ∈ 𝓔}
  have h_smul {X : Ω → ℝ≥0∞} (hX : X ∈ 𝓔) : c • X ∈ 𝓕 := by
    simpa [𝓕, smul_smul, ENNReal.inv_mul_cancel hc0 hc] using hX
  have h_eq (X : Ω → ℝ≥0∞) : X = c • c⁻¹ • X := by
    rw [smul_smul, ENNReal.mul_inv_cancel hc0 hc, one_smul]
  have h𝓕 : Convex ℝ≥0∞ 𝓕 := by
    intro X hX Y hY a b ha hb hab
    simpa [𝓕, smul_comm c⁻¹] using h𝓔 hX hY ha hb hab
  have h𝓕_liminf (X : ℕ → Ω → ℝ≥0∞) (hX : ∀ n, X n ∈ 𝓕) :
      (fun ω ↦ liminf (X · ω) atTop) ∈ 𝓕 := by
    have h_eq : c⁻¹ • (fun ω ↦ liminf (X · ω) atTop)
        = fun ω ↦ liminf (fun n ↦ (c⁻¹ • X n) ω) atTop :=
      funext fun ω ↦ (ENNReal.liminf_const_mul_of_ne_top (ENNReal.inv_ne_top.2 hc0)).symm
    rw [mem_ofPred_eq, h_eq]
    exact h_liminf _ hX
  have h𝓕_meas (X : Ω → ℝ≥0∞) (hX : X ∈ 𝓕) : AEMeasurable X P := by
    rw [h_eq X]
    exact (h_meas _ hX).const_smul c
  have h_fin : ∫⁻ ω, logOneAddInv ((c • (1 : Ω → ℝ≥0∞)) ω) ∂P ≠ ∞ := by
    obtain ⟨r, hr, rfl⟩ := exists_pos_eq_ofReal hc0 hc
    simpa [logOneAddInv_ofReal hr] using ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by finiteness)
  obtain ⟨X, hX, hX_min⟩ := exists_forall_lintegral_logOneAddInv_le h𝓕 h𝓕_liminf h𝓕_meas
    (ne_top_of_le_ne_top h_fin (biInf_le _ (h_smul h_one)))
  refine ⟨c⁻¹ • X, hX, fun Y hY ↦ ?_⟩
  have h := lintegral_div_mul_one_add_le h𝓕 hX (h_smul hY) (h𝓕_meas _ hX)
    (h𝓕_meas _ (h_smul hY)) (ne_top_of_le_ne_top h_fin (hX_min _ (h_smul h_one))) hX_min
  have h_mul (ω : Ω) : c * (c⁻¹ • X) ω = X ω := ENNReal.mul_inv_cancel_left hc0 hc
  simp_rw [h_mul]
  convert h using 3 with ω
  rw [← ENNReal.mul_div_mul_left _ _ hc0 hc, ← mul_assoc, h_mul]
  rfl

/-! ### Numeraires for the logarithm -/

/-- Uniform convexity of the sum of the two ratios of `x` and `y`, with weights `a, b ≤ 1`, for
positive real numbers. -/
private theorem two_add_sq_le {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha0 : 0 ≤ a) (ha : a ≤ 1)
    (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    2 + ((1 + x)⁻¹ - (1 + y)⁻¹) ^ 2 ≤ y / x * a + x / y * b + (3 * (1 - a) + 3 * (1 - b)) := by
  have hd_eq := sq_sub_inv_one_add_eq hx.le hy.le
  have hd1 := sq_sub_inv_one_add_le_one hx.le hy.le
  set d := ((1 + x)⁻¹ - (1 + y)⁻¹) ^ 2
  have h_ratio : y / x + x / y = 2 + (x - y) ^ 2 / (x * y) := by field_simp; ring
  have hd_le : d ≤ (x - y) ^ 2 / (x * y) := by
    have : x * y ≤ (1 + x) ^ 2 * (1 + y) ^ 2 := by gcongr <;> nlinarith
    rw [hd_eq]
    gcongr
  -- bound the two weights below by their minimum
  set m := min a b
  have hma : m ≤ a := min_le_left _ _
  have hmb : m ≤ b := min_le_right _ _
  have : m ≤ 1 := hma.trans ha
  have : 0 ≤ m := le_min ha0 hb0
  have h1 : 1 - m ≤ (1 - a) + (1 - b) := by rcases min_choice a b with h | h <;> linarith
  have h2 : (y / x + x / y) * m ≤ y / x * a + x / y * b := by
    rw [add_mul]
    gcongr
  have h3 : (2 + d) * m ≤ (y / x + x / y) * m := by rw [h_ratio]; gcongr
  nlinarith

/-- Uniform convexity of the sum of the two ratios of `x` and `y`, with weights `a, b ≤ 1`. -/
private theorem two_add_sqDist_le {x y a b : ℝ≥0∞} (hx0 : x ≠ 0) (hx : x ≠ ∞) (hy0 : y ≠ 0)
    (hy : y ≠ ∞) (ha : a ≤ 1) (hb : b ≤ 1) :
    2 + sqDist x y ≤ y / x * a + x / y * b + (3 * (1 - a) + 3 * (1 - b)) := by
  obtain ⟨x, hx_pos, rfl⟩ := exists_pos_eq_ofReal hx0 hx
  obtain ⟨y, hy_pos, rfl⟩ := exists_pos_eq_ofReal hy0 hy
  obtain ⟨a, ha0, rfl⟩ := exists_eq_ofReal (ne_top_of_le_ne_top ENNReal.one_ne_top ha)
  obtain ⟨b, hb0, rfl⟩ := exists_eq_ofReal (ne_top_of_le_ne_top ENNReal.one_ne_top hb)
  rw [ENNReal.ofReal_le_one] at ha hb
  have : 0 ≤ 1 - a := sub_nonneg.2 ha
  have : 0 ≤ 1 - b := sub_nonneg.2 hb
  rw [sqDist_ofReal hx_pos.le hy_pos.le, ← ENNReal.ofReal_div_of_pos hx_pos,
    ← ENNReal.ofReal_div_of_pos hy_pos, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ ha0,
    ← ENNReal.ofReal_sub _ hb0, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_ofNat 3,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (two_add_sq_le hx_pos hy_pos ha0 ha hb0 hb)

/-- Almost everywhere, a function whose ratio to `X` has a finite integral vanishes where `X` does,
and is finite where `X` is. -/
private theorem ae_of_lintegral_div_mul_ne_top {X Y a : Ω → ℝ≥0∞} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (ha : AEMeasurable a P) (h : ∫⁻ ω, Y ω / X ω * a ω ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, a ω ≠ 0 → (X ω = 0 → Y ω = 0) ∧ (Y ω = ∞ → X ω = ∞) := by
  filter_upwards [ae_lt_top' ((hY.div hX).mul ha) h] with ω hω ha0
  refine ⟨fun hX0 ↦ ?_, fun hY_top ↦ ?_⟩
  · by_contra hY0
    simp [hX0, ENNReal.div_zero hY0, ENNReal.top_mul ha0] at hω
  · by_contra hX_top
    simp [hY_top, ENNReal.top_div_of_ne_top hX_top, ENNReal.top_mul ha0] at hω

/-- Two almost everywhere measurable functions with values in `[0, ∞]`, each of which satisfies the
condition of a numeraire for the logarithm with respect to the other one, are equal almost
everywhere. In particular, a set of functions has at most one numeraire for the logarithm up to
null sets. -/
theorem ae_eq_of_lintegral_div_le [IsFiniteMeasure P] {X Y : Ω → ℝ≥0∞} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hXY : ∫⁻ ω, Y ω / X ω ∂P ≤ P {ω | X ω ≠ 0 ∧ X ω ≠ ∞})
    (hYX : ∫⁻ ω, X ω / Y ω ∂P ≤ P {ω | Y ω ≠ 0 ∧ Y ω ≠ ∞}) :
    X =ᵐ[P] Y := by
  have h1 := ae_of_lintegral_div_mul_ne_top hX hY aemeasurable_const
    (by simpa using ne_top_of_le_ne_top (measure_ne_top _ _) hXY : ∫⁻ ω, Y ω / X ω * 1 ∂P ≠ ∞)
  have h2 := ae_of_lintegral_div_mul_ne_top hY hX aemeasurable_const
    (by simpa using ne_top_of_le_ne_top (measure_ne_top _ _) hYX : ∫⁻ ω, X ω / Y ω * 1 ∂P ≠ ∞)
  simp only [ne_eq, one_ne_zero, not_false_eq_true, forall_const] at h1 h2
  set T := {ω | X ω ≠ 0 ∧ X ω ≠ ∞} with hT_def
  have hT : NullMeasurableSet T P :=
    (hX.nullMeasurable (measurableSet_singleton 0).compl).inter
      (hX.nullMeasurable (measurableSet_singleton ∞).compl)
  have hT_eq : P {ω | Y ω ≠ 0 ∧ Y ω ≠ ∞} = P T := by
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [h1, h2] with ω h1 h2
    simp only [hT_def, mem_ofPred_eq]
    grind
  have h_dist : AEMeasurable (fun ω ↦ sqDist (X ω) (Y ω)) P := by
    unfold sqDist
    fun_prop
  have h_le : P T + P T + ∫⁻ ω, sqDist (X ω) (Y ω) ∂P ≤ P T + P T := by
    calc P T + P T + ∫⁻ ω, sqDist (X ω) (Y ω) ∂P
        = ∫⁻ ω, T.indicator 1 ω + T.indicator 1 ω + sqDist (X ω) (Y ω) ∂P := by
          have hT_ind : AEMeasurable (T.indicator (1 : Ω → ℝ≥0∞)) P :=
            aemeasurable_const.indicator₀ hT
          rw [lintegral_add_right' _ h_dist, lintegral_add_left' hT_ind,
            lintegral_indicator_one₀ hT]
      _ ≤ ∫⁻ ω, Y ω / X ω + X ω / Y ω ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [h1, h2] with ω h1 h2
          by_cases hω : X ω ≠ 0 ∧ X ω ≠ ∞
          · have := two_add_sqDist_le hω.1 hω.2 (y := Y ω) (by grind) (by grind) le_rfl le_rfl
            simpa [hT_def, hω, one_add_one_eq_two] using this
          · have : X ω = Y ω := by grind
            rw [indicator_of_notMem (show ω ∉ T from hω), this, sqDist_self]
            simp
      _ ≤ P T + P T := by
          refine (lintegral_add_left' (hY.div hX) _).trans_le ?_
          exact add_le_add hXY (hYX.trans_eq hT_eq)
  have h_zero : ∫⁻ ω, sqDist (X ω) (Y ω) ∂P = 0 := by
    simpa using (ENNReal.add_le_add_iff_left (by finiteness)).1 (h_le.trans_eq (add_zero _).symm)
  filter_upwards [(lintegral_eq_zero_iff' h_dist).1 h_zero] with ω hω
  exact sqDist_eq_zero.1 hω

/-- A sequence of approximate numeraires for the logarithm, which are infinite almost everywhere on
the same set, the complement of `T`. -/
private theorem exists_seq_lintegral_div_le [IsFiniteMeasure P] (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (h_liminf : ∀ X : ℕ → Ω → ℝ≥0∞, (∀ n, X n ∈ 𝓔) → (fun ω ↦ liminf (X · ω) atTop) ∈ 𝓔)
    (h_meas : ∀ X ∈ 𝓔, AEMeasurable X P) (h_one : 1 ∈ 𝓔) :
    ∃ (X : ℕ → Ω → ℝ≥0∞) (T : Set Ω), MeasurableSet T ∧ (∀ k, X k ∈ 𝓔) ∧
      (∀ k, ∀ᵐ ω ∂P, X k ω ≠ 0 ∧ (X k ω = ∞ ↔ ω ∉ T)) ∧
      (∀ Y ∈ 𝓔, ∀ᵐ ω ∂P, Y ω = ∞ → ω ∉ T) ∧
      ∀ k, ∀ Y ∈ 𝓔, ∫⁻ ω in T, Y ω / X k ω * (1 + (4⁻¹) ^ k * X k ω)⁻¹ ∂P ≤ P T := by
  have h4 (k : ℕ) : ((4 : ℝ≥0∞)⁻¹) ^ k ≠ 0 := pow_ne_zero _ (by simp)
  have h4' (k : ℕ) : ((4 : ℝ≥0∞)⁻¹) ^ k ≠ ∞ := ENNReal.pow_ne_top (by simp)
  choose X hX hX_le using fun k : ℕ ↦
    h𝓔.exists_forall_lintegral_div_mul_one_add_le h_liminf h_meas h_one (h4 k) (h4' k)
  let a (k : ℕ) (ω : Ω) : ℝ≥0∞ := (1 + (4⁻¹) ^ k * X k ω)⁻¹
  have ha_one (k : ℕ) (ω : Ω) : a k ω ≤ 1 := ENNReal.inv_le_one.2 le_self_add
  have ha_meas (k : ℕ) : AEMeasurable (a k) P := by
    have := h_meas _ (hX k)
    fun_prop
  have h_le (k : ℕ) {Y : Ω → ℝ≥0∞} (hY : Y ∈ 𝓔) :
      ∫⁻ ω, Y ω / X k ω * a k ω ∂P ≤ ∫⁻ ω, a k ω ∂P := by
    refine (lintegral_congr fun ω ↦ ?_).trans_le (hX_le k Y hY)
    have h0 : X k ω ≠ 0 ∨ 1 + (4⁻¹) ^ k * X k ω ≠ ∞ := by
      by_cases hX0 : X k ω = 0 <;> simp [hX0]
    rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv h0 (Or.inr (by simp)), mul_assoc]
  have h_ae (k : ℕ) {Y : Ω → ℝ≥0∞} (hY : Y ∈ 𝓔) :
      ∀ᵐ ω ∂P, (X k ω = 0 → Y ω = 0) ∧ (Y ω = ∞ → X k ω = ∞) := by
    have h_fin : ∫⁻ ω, a k ω ∂P ≠ ∞ :=
      ne_top_of_le_ne_top (measure_ne_top P univ) ((lintegral_mono (ha_one k)).trans_eq (by simp))
    filter_upwards [ae_of_lintegral_div_mul_ne_top (h_meas _ (hX k)) (h_meas _ hY) (ha_meas k)
      (ne_top_of_le_ne_top h_fin (h_le k hY))] with ω hω
    by_cases hX_top : X k ω = ∞
    · simp [hX_top]
    · exact hω (by simp [a, ENNReal.mul_eq_top, hX_top, h4' k])
  -- all the functions `X k` are infinite almost everywhere where `X 0` is
  have hX0 := h_meas _ (hX 0)
  let T : Set Ω := {ω | hX0.mk _ ω ≠ ∞}
  have hT : MeasurableSet T := hX0.measurable_mk (measurableSet_singleton ∞).compl
  have hXT (k : ℕ) : ∀ᵐ ω ∂P, X k ω ≠ 0 ∧ (X k ω = ∞ ↔ ω ∉ T) := by
    filter_upwards [h_ae k h_one, h_ae k (hX 0), h_ae 0 (hX k), hX0.ae_eq_mk] with ω h1 h2 h3 h4
    exact ⟨fun h ↦ one_ne_zero (h1.1 h), by simpa [T, ← h4] using ⟨h3.2, h2.2⟩⟩
  refine ⟨X, T, hT, hX, hXT, fun Y hY ↦ ?_, fun k Y hY ↦ ?_⟩
  · filter_upwards [h_ae 0 hY, hXT 0] with ω h1 h2 hY_top
    exact h2.2.1 (h1.2 hY_top)
  · refine (setLIntegral_le_lintegral _ _).trans ((h_le k hY).trans ?_)
    rw [← lintegral_indicator_one hT]
    refine lintegral_mono_ae ((hXT k).mono fun ω hω ↦ ?_)
    by_cases hωT : ω ∈ T
    · simpa [hωT] using ha_one k ω
    · simp [hωT, a, hω.2.2 hωT, h4 k, ENNReal.mul_top]

/-- The weights of the approximate numeraires tend to `1`. -/
private theorem ae_tendsto_inv_one_add (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (h_liminf : ∀ X : ℕ → Ω → ℝ≥0∞, (∀ n, X n ∈ 𝓔) → (fun ω ↦ liminf (X · ω) atTop) ∈ 𝓔)
    {X : ℕ → Ω → ℝ≥0∞} (hX : ∀ k, X k ∈ 𝓔) {T : Set Ω} (hT : MeasurableSet T)
    (hT_top : ∀ Y ∈ 𝓔, ∀ᵐ ω ∂P, Y ω = ∞ → ω ∉ T) :
    ∀ᵐ ω ∂P.restrict T, Tendsto (fun k ↦ (1 + (4⁻¹) ^ k * X k ω)⁻¹) atTop (𝓝 1) := by
  obtain ⟨W, hW, hXW⟩ := h𝓔.exists_forall_le_two_pow_mul_of_liminf_mem h_liminf hX
  filter_upwards [ae_restrict_of_ae (hT_top W hW), ae_restrict_mem hT] with ω hω hωT
  have hW_top : W ω ≠ ∞ := fun h ↦ hω h hωT
  have h_lim : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ k * (2 * W ω)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp : (2⁻¹ : ℝ≥0∞) < 1))
      (Or.inr (by finiteness : 2 * W ω ≠ ∞))
  have h_zero : Tendsto (fun k ↦ (4⁻¹) ^ k * X k ω) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim (fun _ ↦ zero_le)
      fun k ↦ ?_
    have h4 : (4⁻¹ : ℝ≥0∞) * 2 = 2⁻¹ := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
    calc (4⁻¹) ^ k * X k ω ≤ (4⁻¹) ^ k * (2 ^ (k + 1) * W ω) := by gcongr; exact hXW k ω
      _ = (4⁻¹ * 2) ^ k * (2 * W ω) := by ring
      _ = (2⁻¹) ^ k * (2 * W ω) := by rw [h4]
  simpa using ((tendsto_const_nhds (x := (1 : ℝ≥0∞))).add h_zero).inv

/-- The approximate numeraires have a subsequence which converges almost everywhere on `T`. -/
private theorem exists_strictMono_ae_restrict_exists_tendsto [IsFiniteMeasure P]
    {X a : ℕ → Ω → ℝ≥0∞} {T : Set Ω} (hT : MeasurableSet T) (hX : ∀ k, AEMeasurable (X k) P)
    (hX_ne : ∀ k, ∀ᵐ ω ∂P, X k ω ≠ 0 ∧ (X k ω = ∞ ↔ ω ∉ T)) (ha : ∀ k, AEMeasurable (a k) P)
    (ha_one : ∀ k ω, a k ω ≤ 1)
    (ha_lim : ∀ᵐ ω ∂P.restrict T, Tendsto (fun k ↦ a k ω) atTop (𝓝 1))
    (h_le : ∀ j k, ∫⁻ ω in T, X j ω / X k ω * a k ω ∂P ≤ P T) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P.restrict T, ∃ l, Tendsto (fun n ↦ X (φ n) ω) atTop (𝓝 l) := by
  have hX' (k : ℕ) := (hX k).restrict (s := T)
  have ha' (k : ℕ) := (ha k).restrict (s := T)
  have hb : Tendsto (fun k ↦ ∫⁻ ω in T, 3 * (1 - a k ω) ∂P) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := P.restrict T)
      (F := fun k ω ↦ 3 * (1 - a k ω)) (f := fun _ ↦ 0) (fun _ ↦ 3)
      (fun k ↦ ((ha' k).const_sub 1).const_mul 3)
      (fun k ↦ ae_of_all _ fun ω ↦ mul_le_of_le_one_right' tsub_le_self) (by simp; finiteness)
      (ha_lim.mono fun ω hω ↦ by
        simpa using ENNReal.Tendsto.const_mul (a := 3)
          (ENNReal.Tendsto.sub tendsto_const_nhds hω (Or.inl ENNReal.one_ne_top))
          (Or.inr ENNReal.ofNat_ne_top))
    simpa using this
  refine exists_strictMono_ae_exists_tendsto hX' hb fun j k ↦ ?_
  have h : 2 * P T + ∫⁻ ω in T, sqDist (X j ω) (X k ω) ∂P ≤ 2 * P T +
      (∫⁻ ω in T, 3 * (1 - a j ω) ∂P + ∫⁻ ω in T, 3 * (1 - a k ω) ∂P) := by
    calc 2 * P T + ∫⁻ ω in T, sqDist (X j ω) (X k ω) ∂P
        = ∫⁻ ω in T, 2 + sqDist (X j ω) (X k ω) ∂P := by
          rw [lintegral_add_left measurable_const, setLIntegral_const]
      _ ≤ ∫⁻ ω in T, X k ω / X j ω * a j ω + X j ω / X k ω * a k ω +
            (3 * (1 - a j ω) + 3 * (1 - a k ω)) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae (hX_ne j), ae_restrict_of_ae (hX_ne k),
            ae_restrict_mem hT] with ω hj hk hω
          exact two_add_sqDist_le hj.1 (by simp [hj.2, hω]) hk.1 (by simp [hk.2, hω])
            (ha_one j ω) (ha_one k ω)
      _ = ∫⁻ ω in T, X k ω / X j ω * a j ω ∂P + ∫⁻ ω in T, X j ω / X k ω * a k ω ∂P +
            (∫⁻ ω in T, 3 * (1 - a j ω) ∂P + ∫⁻ ω in T, 3 * (1 - a k ω) ∂P) := by
          rw [lintegral_add_left' (by fun_prop), lintegral_add_left' (by fun_prop),
            lintegral_add_left' (by fun_prop)]
      _ ≤ _ := by
          rw [two_mul]
          gcongr <;> exact h_le _ _
  exact (ENNReal.add_le_add_iff_left (by finiteness)).1 h

/-- Fatou's lemma for ratios with weights which tend to `1`. -/
private theorem lintegral_div_le_of_ae_tendsto {X a : ℕ → Ω → ℝ≥0∞} {Y Z : Ω → ℝ≥0∞} {C : ℝ≥0∞}
    (hY : AEMeasurable Y P) (hX : ∀ n, AEMeasurable (X n) P) (ha : ∀ n, AEMeasurable (a n) P)
    (hXZ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Z ω)))
    (ha_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ a n ω) atTop (𝓝 1))
    (h_le : ∀ n, ∫⁻ ω, Y ω / X n ω * a n ω ∂P ≤ C) :
    ∫⁻ ω, Y ω / Z ω ∂P ≤ C := by
  calc ∫⁻ ω, Y ω / Z ω ∂P
      ≤ ∫⁻ ω, liminf (fun n ↦ Y ω / X n ω * a n ω) atTop ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hXZ, ha_lim] with ω hXω haω
        have h_lim : Tendsto (fun n ↦ (X n ω)⁻¹ * a n ω) atTop (𝓝 (Z ω)⁻¹) := by
          simpa using ENNReal.Tendsto.mul hXω.inv (Or.inr ENNReal.one_ne_top) haω
            (Or.inl one_ne_zero)
        have h := ENNReal.le_liminf_mul (f := atTop) (u := fun _ : ℕ ↦ Y ω)
          (v := fun n ↦ (X n ω)⁻¹ * a n ω)
        rw [liminf_const, h_lim.liminf_eq] at h
        simpa only [Pi.mul_def, div_eq_mul_inv, mul_assoc] using h
    _ ≤ liminf (fun n ↦ ∫⁻ ω, Y ω / X n ω * a n ω ∂P) atTop :=
        lintegral_liminf_le' fun n ↦ by fun_prop
    _ ≤ liminf (fun _ ↦ C) atTop := liminf_le_liminf (.of_forall h_le)
    _ = C := liminf_const _

/-- **Existence of a numeraire for the logarithm.** Let `P` be a finite measure and `𝓔` a convex set
of functions with values in `[0, ∞]` which contains `1` and is closed under the lower limit of
sequences. There is `X ∈ 𝓔` such that `∫⁻ Y / X ∂P ≤ P {X ≠ 0 ∧ X ≠ ∞}` for every `Y ∈ 𝓔`. The
supremum of the expected logarithms of the elements of `𝓔` may be infinite. -/
theorem _root_.Convex.exists_forall_lintegral_div_le [IsFiniteMeasure P] (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (h_liminf : ∀ X : ℕ → Ω → ℝ≥0∞, (∀ n, X n ∈ 𝓔) → (fun ω ↦ liminf (X · ω) atTop) ∈ 𝓔)
    (h_meas : ∀ X ∈ 𝓔, AEMeasurable X P) (h_one : 1 ∈ 𝓔) :
    ∃ X ∈ 𝓔, ∀ Y ∈ 𝓔, ∫⁻ ω, Y ω / X ω ∂P ≤ P {ω | X ω ≠ 0 ∧ X ω ≠ ∞} := by
  obtain ⟨X, T, hT, hX, hXT, hT_top, h_le⟩ :=
    exists_seq_lintegral_div_le h𝓔 h_liminf h_meas h_one
  have hX_meas (k : ℕ) := h_meas _ (hX k)
  let a (k : ℕ) (ω : Ω) : ℝ≥0∞ := (1 + (4⁻¹) ^ k * X k ω)⁻¹
  have ha_meas (k : ℕ) : AEMeasurable (a k) P := by fun_prop
  have ha_lim : ∀ᵐ ω ∂P.restrict T, Tendsto (fun k ↦ a k ω) atTop (𝓝 1) :=
    ae_tendsto_inv_one_add h𝓔 h_liminf hX hT hT_top
  obtain ⟨φ, hφ, h_ae⟩ := exists_strictMono_ae_restrict_exists_tendsto hT hX_meas hXT ha_meas
    (fun k ω ↦ ENNReal.inv_le_one.2 le_self_add) ha_lim fun j k ↦ h_le k _ (hX j)
  let Z (ω : Ω) : ℝ≥0∞ := liminf (fun n ↦ X (φ n) ω) atTop
  have hZ : Z ∈ 𝓔 := h_liminf _ fun n ↦ hX (φ n)
  -- outside `T`, the limit is infinite
  have hZ_top : ∀ᵐ ω ∂P, ω ∉ T → Z ω = ∞ := by
    filter_upwards [ae_all_iff.2 hXT] with ω hω hωT
    simp [Z, fun k ↦ (hω k).2.2 hωT]
  -- on `T`, pass to the limit with Fatou's lemma
  have h_int {Y : Ω → ℝ≥0∞} (hY : Y ∈ 𝓔) : ∫⁻ ω in T, Y ω / Z ω ∂P ≤ P T :=
    lintegral_div_le_of_ae_tendsto (h_meas Y hY).restrict (fun n ↦ (hX_meas (φ n)).restrict)
      (fun n ↦ (ha_meas (φ n)).restrict)
      (h_ae.mono fun ω ⟨l, hl⟩ ↦ by simpa [Z, hl.liminf_eq] using hl)
      (ha_lim.mono fun ω hω ↦ hω.comp hφ.tendsto_atTop) fun n ↦ h_le _ Y hY
  refine ⟨Z, hZ, fun Y hY ↦ ?_⟩
  have h_compl : ∫⁻ ω in Tᶜ, Y ω / Z ω ∂P = 0 := by
    rw [setLIntegral_congr_fun_ae hT.compl
      (hZ_top.mono fun ω hω hωT ↦ show Y ω / Z ω = 0 by simp [hω hωT]), lintegral_zero]
  rw [← lintegral_add_compl _ hT, h_compl, add_zero]
  -- the limit is positive and finite almost everywhere on `T`
  refine (h_int hY).trans (measure_mono_ae ?_)
  have h_fin := ae_of_lintegral_div_mul_ne_top (h_meas _ hZ).restrict
    (h_meas _ h_one).restrict aemeasurable_const
    (by simpa using ne_top_of_le_ne_top (measure_ne_top P T) (h_int h_one) :
      ∫⁻ ω in T, (1 : Ω → ℝ≥0∞) ω / Z ω * 1 ∂P ≠ ∞)
  filter_upwards [(ae_restrict_iff' hT).1 h_fin, hT_top Z hZ] with ω h1 h2 hωT
  exact ⟨fun h0 ↦ one_ne_zero ((h1 hωT one_ne_zero).1 h0), fun h ↦ h2 h hωT⟩

/-- **Existence of the numeraire e-variable** (Larsson–Ramdas–Ruf). Let `S` be a set of measures of
mass at most `1`, the null hypothesis, and `P` a finite measure, the alternative. Among the
measurable functions with integral at most `1` for every measure of `S`, there is a function `X`
such that `∫⁻ Y / X ∂P ≤ P {X ≠ 0 ∧ X ≠ ∞}` for all the others. The set `S` is arbitrary: it need
not be convex, nor dominated by a measure. -/
theorem exists_forall_lintegral_div_le_of_measure_univ_le_one {S : Set (Measure Ω)}
    (hS : ∀ μ ∈ S, μ univ ≤ 1) (P : Measure Ω) [IsFiniteMeasure P] :
    ∃ X : Ω → ℝ≥0∞, (Measurable X ∧ ∀ μ ∈ S, ∫⁻ ω, X ω ∂μ ≤ 1) ∧
      ∀ Y : Ω → ℝ≥0∞, Measurable Y → (∀ μ ∈ S, ∫⁻ ω, Y ω ∂μ ≤ 1) →
        ∫⁻ ω, Y ω / X ω ∂P ≤ P {ω | X ω ≠ 0 ∧ X ω ≠ ∞} := by
  let 𝓔 : Set (Ω → ℝ≥0∞) := {X | Measurable X ∧ ∀ μ ∈ S, ∫⁻ ω, X ω ∂μ ≤ 1}
  have h𝓔 : Convex ℝ≥0∞ 𝓔 := by
    intro X hX Y hY a b _ _ hab
    refine ⟨(hX.1.const_smul a).add (hY.1.const_smul b), fun μ hμ ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [lintegral_add_left (hX.1.const_mul a), lintegral_const_mul _ hX.1,
      lintegral_const_mul _ hY.1, ← hab]
    exact add_le_add (mul_le_of_le_one_right' (hX.2 μ hμ)) (mul_le_of_le_one_right' (hY.2 μ hμ))
  have h_liminf (X : ℕ → Ω → ℝ≥0∞) (hX : ∀ n, X n ∈ 𝓔) :
      (fun ω ↦ liminf (X · ω) atTop) ∈ 𝓔 :=
    ⟨.liminf fun n ↦ (hX n).1, fun μ hμ ↦ (lintegral_liminf_le fun n ↦ (hX n).1).trans
      (liminf_le_of_le (by isBoundedDefault) fun b hb ↦
        let ⟨n, hn⟩ := hb.exists; hn.trans ((hX n).2 μ hμ))⟩
  obtain ⟨X, hX, h_le⟩ := h𝓔.exists_forall_lintegral_div_le (P := P) h_liminf
    (fun X hX ↦ hX.1.aemeasurable) ⟨measurable_one, by simpa using hS⟩
  exact ⟨X, hX, fun Y hY hYS ↦ h_le Y ⟨hY, hYS⟩⟩

end TauCeti
