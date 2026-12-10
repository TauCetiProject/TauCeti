/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Semiparametric.PathScore
public import TauCeti.MeasureTheory.Function.L2Space.MeanZero
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Function.Lp.Abs
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Realizing square-integrable scores

Every mean-zero square-integrable real function is the score of a probability path through its
base law. We use the density `(1 + t g / 2)² / (1 + t² ∫ g² / 4)`. Its square root contains an
absolute value, whose first-order remainder tends to zero in `L²` by dominated convergence.
The scalar normalizer has derivative zero at the origin, so it preserves the score.

This realizes all of `L²₀(P)` without a boundedness assumption on the score. The result is the
score-realization assertion of van der Vaart, *Asymptotic Statistics* (1998), Example 25.16,
p. 364; the squared affine density is an alternative to the bounded logistic construction.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X] {P : Measure X} {g : X → ℝ}

/-- The normalizing factor for the square root of the quadratic score path. -/
private def scoreNormalizer (P : Measure X) (g : X → ℝ) (t : ℝ) : ℝ :=
  (√(1 + t ^ 2 / 4 * ∫ x, g x ^ 2 ∂P))⁻¹

private theorem scoreNormalizer_pos (P : Measure X) (g : X → ℝ) (t : ℝ) :
    0 < scoreNormalizer P g t := by
  unfold scoreNormalizer
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

private theorem scoreNormalizer_zero (P : Measure X) (g : X → ℝ) :
    scoreNormalizer P g 0 = 1 := by simp [scoreNormalizer]

private theorem hasDerivAt_scoreNormalizer (P : Measure X) (g : X → ℝ) :
    HasDerivAt (scoreNormalizer P g) 0 0 := by
  have hd := (((hasDerivAt_id (0 : ℝ)).pow 2).div_const 4).mul_const (∫ x, g x ^ 2 ∂P)
  have hs := (hd.const_add 1).sqrt (by norm_num)
  simpa [scoreNormalizer] using! hs.inv (by norm_num)

private theorem tendsto_eLpNorm_scoreRoot_remainder [IsFiniteMeasure P] (hg : MemLp g 2 P) :
    Tendsto (fun t : ℝ ↦ eLpNorm
      (fun x ↦ t⁻¹ * (scoreNormalizer P g t * |1 + t / 2 * g x| - 1) - g x / 2) 2 P)
      (𝓝[>] 0) (𝓝 0) := by
  let c := scoreNormalizer P g
  let R : ℝ → X → ℝ := fun t x ↦ t⁻¹ * (|1 + t / 2 * g x| - 1) - g x / 2
  have hc : Tendsto c (𝓝[>] 0) (𝓝 1) := by
    simpa [c, scoreNormalizer_zero] using
      (hasDerivAt_scoreNormalizer P g).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun t : ℝ ↦ t⁻¹ * (c t - 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa [c, scoreNormalizer_zero, smul_eq_mul] using
      (hasDerivAt_scoreNormalizer P g).tendsto_slope_zero_right
  have hhalf : Tendsto (fun t : ℝ ↦ (c t - 1) / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hc.sub (tendsto_const_nhds (x := (1 : ℝ)))).div_const 2
  have h1 : Tendsto (fun t ↦ ‖c t‖ₑ * eLpNorm (R t) 2 P) (𝓝[>] 0) (𝓝 0) := by
    have hcn : Tendsto (fun t ↦ ‖c t‖ₑ) (𝓝[>] 0) (𝓝 1) := by simpa using hc.eNorm
    simpa only [one_mul] using ENNReal.Tendsto.mul hcn (Or.inl one_ne_zero)
      (hg.tendsto_eLpNorm_abs_affine_remainder ENNReal.ofNat_ne_top) (Or.inr ENNReal.one_ne_top)
  have h2 : Tendsto (fun t ↦ ‖t⁻¹ * (c t - 1)‖ₑ * eLpNorm (fun _ : X ↦ (1 : ℝ)) 2 P)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (b := eLpNorm (fun _ : X ↦ (1 : ℝ)) 2 P) hq.eNorm
      (Or.inr (memLp_const (μ := P) (p := (2 : ℝ≥0∞)) (1 : ℝ)).eLpNorm_lt_top.ne)
  have h3 : Tendsto (fun t ↦ ‖(c t - 1) / 2‖ₑ * eLpNorm g 2 P) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (b := eLpNorm g 2 P) hhalf.eNorm
      (Or.inr hg.eLpNorm_lt_top.ne)
  have hsum := (h1.add h2).add h3
  simp only [zero_add] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    hsum (.of_forall fun _ ↦ zero_le) ?_
  apply Eventually.of_forall
  intro t
  have heq : (fun x ↦ t⁻¹ * (c t * |1 + t / 2 * g x| - 1) - g x / 2) =
      (c t • R t + (t⁻¹ * (c t - 1)) • (fun _ : X ↦ (1 : ℝ))) +
        ((c t - 1) / 2) • g := by
    funext x
    simp only [R, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  have ha := eLpNorm_add_le (μ := P) (p := 2)
    (f := c t • R t) (g := (t⁻¹ * (c t - 1)) • (fun _ : X ↦ (1 : ℝ))) one_le_two
  have hb := eLpNorm_add_le (μ := P) (p := 2)
    (f := c t • R t + (t⁻¹ * (c t - 1)) • (fun _ : X ↦ (1 : ℝ)))
    (g := ((c t - 1) / 2) • g) one_le_two
  have hab : eLpNorm (c t • R t + (t⁻¹ * (c t - 1)) • (fun _ : X ↦ (1 : ℝ))) 2 P +
      eLpNorm (((c t - 1) / 2) • g) 2 P ≤
        (eLpNorm (c t • R t) 2 P +
          eLpNorm ((t⁻¹ * (c t - 1)) • (fun _ : X ↦ (1 : ℝ))) 2 P) +
            eLpNorm (((c t - 1) / 2) • g) 2 P := add_le_add ha le_rfl
  simpa only [eLpNorm_const_smul] using hb.trans hab

private theorem scoreNormalizer_sq_mul (P : Measure X) (g : X → ℝ) (t : ℝ) :
    scoreNormalizer P g t ^ 2 * (1 + t ^ 2 / 4 * ∫ x, g x ^ 2 ∂P) = 1 := by
  unfold scoreNormalizer
  rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]

/-- A squared affine perturbation, with its square-root normalizing factor. -/
private def scorePath (P : Measure X) (g : X → ℝ) (t : ℝ) : Measure X :=
  P.withDensity fun x ↦ ENNReal.ofReal ((scoreNormalizer P g t * (1 + t / 2 * g x)) ^ 2)

private theorem scorePath_zero (P : Measure X) (g : X → ℝ) : scorePath P g 0 = P := by
  simp [scorePath, scoreNormalizer_zero]

private theorem isProbabilityMeasure_scorePath [IsProbabilityMeasure P] (hg : MemLp g 2 P)
    (hmean : ∫ x, g x ∂P = 0) (t : ℝ) : IsProbabilityMeasure (scorePath P g t) := by
  have ha : MemLp (fun x ↦ scoreNormalizer P g t * (1 + t / 2 * g x)) 2 P :=
    ((memLp_const (1 : ℝ)).add (hg.const_mul (t / 2))).const_mul _
  constructor
  rw [scorePath, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ha.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
  have hi : ∫ x, (scoreNormalizer P g t * (1 + t / 2 * g x)) ^ 2 ∂P = 1 := by
    simp_rw [mul_pow]
    rw [integral_const_mul]
    have hquad := (memLp_const (μ := P) (p := 2) (1 : ℝ)).integral_add_sq
      (hg.const_mul (t / 2))
    simp only [one_pow, integral_const, probReal_univ, smul_eq_mul, one_mul,
      mul_pow, integral_const_mul, hmean, mul_zero, add_zero] at hquad
    rw [hquad]
    convert! scoreNormalizer_sq_mul P g t using 1
    ring
  rw [hi, ENNReal.ofReal_one]

private theorem scorePath_sqrt_rnDeriv [SigmaFinite P] (hg : AEStronglyMeasurable g P) (t : ℝ) :
    (fun x ↦ √((scorePath P g t).rnDeriv P x).toReal) =ᵐ[P]
      fun x ↦ scoreNormalizer P g t * |1 + t / 2 * g x| := by
  have hm : AEMeasurable (fun x ↦
      ENNReal.ofReal ((scoreNormalizer P g t * (1 + t / 2 * g x)) ^ 2)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((((hg.const_mul (t / 2)).const_add 1).const_mul
        (scoreNormalizer P g t)).aemeasurable.pow_const 2)
  filter_upwards [rnDeriv_withDensity₀ P hm] with x hx
  simp only [scorePath] at hx ⊢
  rw [hx, ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_mul,
    abs_of_pos (scoreNormalizer_pos P g t)]

private theorem hasPathScore_scorePath [IsFiniteMeasure P] (hg : MemLp g 2 P) :
    HasPathScore P (scorePath P g) g where
  absolutelyContinuous _ := withDensity_absolutelyContinuous _ _
  tendsto := by
    refine (tendsto_eLpNorm_scoreRoot_remainder hg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hae : (fun x ↦ t⁻¹ * (scoreNormalizer P g t * |1 + t / 2 * g x| - 1) - g x / 2) =ᵐ[P]
        t⁻¹ • pathRemainder P (scorePath P g) g t := by
      filter_upwards [scorePath_sqrt_rnDeriv hg.aestronglyMeasurable t, P.rnDeriv_self]
        with x hx hself
      simp only [Pi.smul_apply, smul_eq_mul, pathRemainder_apply, scorePath_zero, hx,
        hself, ENNReal.toReal_one, Real.sqrt_one, mul_one]
      field_simp
    rw [eLpNorm_congr_ae hae, eLpNorm_const_smul,
      Real.eNorm_eq_ofReal (inv_nonneg.mpr ht.le)]

/-- A real function is the score of a dominated probability path through `P` exactly when it is
square integrable and has mean zero. No pointwise measurability or boundedness is required. -/
theorem exists_hasPathScore_iff [IsProbabilityMeasure P] :
    (∃ Q : ℝ → Measure X, Q 0 = P ∧ (∀ t, IsProbabilityMeasure (Q t)) ∧ HasPathScore P Q g) ↔
      MemLp g 2 P ∧ ∫ x, g x ∂P = 0 := by
  constructor
  · rintro ⟨Q, hQ, hprob, hscore⟩
    let := hprob
    exact ⟨hQ ▸ hscore.memLp, hQ ▸ hscore.integral_eq_zero⟩
  · rintro ⟨hg, hmean⟩
    exact ⟨scorePath P g, scorePath_zero P g, isProbabilityMeasure_scorePath hg hmean,
      hasPathScore_scorePath hg⟩

/-- Every element of `L²₀(P)` is the score, relative to `P`, of a path of probability measures
through `P`, all absolutely continuous with respect to `P`. -/
theorem exists_hasPathScore_of_mem_meanZeroL2 [IsProbabilityMeasure P] {g : Lp ℝ 2 P}
    (hg : g ∈ P.meanZeroL2 ℝ) :
    ∃ Q : ℝ → Measure X, Q 0 = P ∧ (∀ t, IsProbabilityMeasure (Q t)) ∧ HasPathScore P Q g :=
  exists_hasPathScore_iff.mpr ⟨Lp.memLp g, mem_meanZeroL2_iff.mp hg⟩

end MeasureTheory.Measure
