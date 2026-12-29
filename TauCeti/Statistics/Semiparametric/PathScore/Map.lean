/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Semiparametric.PathScore.Basic
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Pullback
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import TauCeti.MeasureTheory.Function.ConditionalExpectation.CauchySchwarz
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Order
import TauCeti.MeasureTheory.Function.ConditionalExpectation.WithDensity
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Scores of image paths: the information-loss lemma

If `t ↦ Q t` is a path of finite measures on `Y` with path score `b` relative to a σ-finite `ν`,
and `m : Y → X` is measurable, then the image path `t ↦ (Q t).map m` has path score the
conditional expectation of `b` given `m`, relative to any σ-finite measure dominating the image
laws (van der Vaart, Lemma 25.34). Observing only `m(Y)` thus replaces each score by its
conditional expectation, which is how the tangent spaces of missing-data models arise from the
full-data ones.

The score of the image path is determined only up to null sets of `(Q 0).map m`, and any `G`
with `G ∘ m` a version of `E_{Q 0}[b | m]` will do; for `b ∈ L²(Q 0)` one such `G` is the
conditional expectation operator `MeasureTheory.Measure.condExpOperator` applied to `b`.

The proof works with a finite reference measure on `Y` and its image on `X`. The image laws have
densities `p_t` with `p_t ∘ m = E_ν[q_t | m]`, `q_t = dQ t/dν` (Mathlib's `toReal_rnDeriv_map`), so
`√(p_t ∘ m)` is the conditional `L²` seminorm `√E_ν[s_t² | m]` of `s_t = √q_t`. That seminorm is
`1`-Lipschitz in `L²` (`MeasureTheory.MemLp.eLpNorm_sqrt_condExp_sq_sub_le`), which reduces the
path `s_t` to the line `s_0 + t h`, `h = b s_0 / 2`, at the cost of the path remainder. Along the
line the conditional second moment is a quadratic in `t`, whose square root is differentiable in
`L²` by dominated convergence and the conditional Cauchy–Schwarz inequality. Bayes' formula
(`MeasureTheory.condExp_toReal_smul_of_ae_eq_condExp_withDensity`) identifies the derivative.

## Main results

* `MeasureTheory.Measure.HasPathScore.map`: the image of a path with score `b` under a
  measurable `m` has path score every `G` on `X` with `G ∘ m` a version of `E_{Q 0}[b | m]`.
* `MeasureTheory.Measure.hasPathScore_map`: the same with the score
  `MeasureTheory.Measure.condExpOperator η ℝ m hm b`, the conditional expectation given `m` as an
  operator `L²(η) → L²(η.map m)`, where `η = Q 0`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Lemma 25.34,
  p. 375.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory.Measure

/-- For `a ≥ 0` with `b ^ 2 ≤ a c`, a value `x` within `t √c` of `√a` has difference quotient
`t⁻¹ (x - √a)` within `2 √c` of `b / √a`. -/
private theorem abs_inv_mul_sub_sqrt_sub_div_le {a b c t x : ℝ} (ha : 0 ≤ a)
    (hb : b ^ 2 ≤ a * c) (ht : 0 < t) (hx : |x - √a| ≤ t * √c) :
    |t⁻¹ * (x - √a) - b / √a| ≤ 2 * √c := by
  have h1 : |t⁻¹ * (x - √a)| ≤ √c := by
    rw [abs_mul, abs_inv, abs_of_pos ht, inv_mul_le_iff₀ ht]
    exact hx
  have h2 : |b / √a| ≤ √c := by
    rcases ha.eq_or_lt with rfl | ha'
    · simp
    · rw [abs_div, abs_of_pos (Real.sqrt_pos.2 ha'), div_le_iff₀ (Real.sqrt_pos.2 ha'),
        mul_comm, ← Real.sqrt_mul ha]
      exact Real.abs_le_sqrt hb
  calc _ ≤ |t⁻¹ * (x - √a)| + |b / √a| := abs_sub _ _
    _ ≤ √c + √c := add_le_add h1 h2
    _ = 2 * √c := by ring

/-- For `a ≥ 0` with `b ^ 2 ≤ a c` and `c = 0` when `a = 0`, the difference quotients of
`t ↦ √(a + 2 t b + t² c)` at `0` converge to `b / √a` from the right. -/
private theorem tendsto_slope_sqrt_quadratic {a b c : ℝ} (ha : 0 ≤ a) (hb : b ^ 2 ≤ a * c)
    (hac : a = 0 → c = 0) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (√(a + 2 * t * b + t ^ 2 * c) - √a)) (𝓝[>] 0)
      (𝓝 (b / √a)) := by
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl := hac rfl
    obtain rfl : b = 0 := by nlinarith [sq_nonneg b]
    simp
  · have h1 : HasDerivAt (fun t : ℝ ↦ a + 2 * t * b) (2 * b) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const b).const_add a
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * c) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const c
    have hd : HasDerivAt (fun t : ℝ ↦ a + 2 * t * b + t ^ 2 * c) (2 * b) 0 := by
      convert h1.add h2 using 1
      simp
    have hs := (hd.sqrt (by simpa using ha'.ne')).tendsto_slope_zero_right
    convert hs using 2 with t
    · simp [smul_eq_mul]
    · simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]
      field_simp

section Conditional

variable {Y : Type*} {𝓜 mY : MeasurableSpace Y} {ν : Measure Y}

/-- The conditional second moment of `s + t h` is the quadratic
`E[s² | 𝓜] + 2 t E[s h | 𝓜] + t² E[h² | 𝓜]`. -/
private theorem condExp_add_smul_sq_ae_eq {s h : Y → ℝ} (hs : MemLp s 2 ν) (hh : MemLp h 2 ν)
    (t : ℝ) :
    ν[(s + t • h) ^ 2 | 𝓜] =ᵐ[ν]
      fun z ↦ ν[s ^ 2 | 𝓜] z + 2 * t * ν[s * h | 𝓜] z + t ^ 2 * ν[h ^ 2 | 𝓜] z := by
  have heq : (s + t • h) ^ 2 = s ^ 2 + (2 * t) • (s * h) + (t ^ 2) • h ^ 2 := by
    funext z
    simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hs2 : Integrable (s ^ 2) ν := hs.integrable_sq
  have hh2 : Integrable (h ^ 2) ν := hh.integrable_sq
  have hsh : Integrable (s * h) ν := hs.integrable_mul hh
  rw [heq]
  filter_upwards [condExp_add (hs2.add (hsh.smul (2 * t))) (hh2.smul (t ^ 2)) 𝓜,
    condExp_add hs2 (hsh.smul (2 * t)) 𝓜, condExp_smul (μ := ν) (2 * t) (s * h) 𝓜,
    condExp_smul (μ := ν) (t ^ 2) (h ^ 2) 𝓜] with z h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4]
  rfl

/-- If `h` vanishes almost everywhere where `s` does, then `E[h² | 𝓜]` vanishes almost everywhere
where `E[s² | 𝓜]` does. -/
private theorem ae_condExp_sq_eq_zero_imp (h𝓜 : 𝓜 ≤ mY) [SigmaFinite (ν.trim h𝓜)]
    {s h : Y → ℝ} (hs : MemLp s 2 ν) (hsh : ∀ᵐ z ∂ν, s z = 0 → h z = 0) :
    ∀ᵐ z ∂ν, ν[s ^ 2 | 𝓜] z = 0 → ν[h ^ 2 | 𝓜] z = 0 := by
  have hN : MeasurableSet[𝓜] {z | ν[s ^ 2 | 𝓜] z = 0} :=
    stronglyMeasurable_condExp.measurable (measurableSet_singleton 0)
  have hpos := hs.integrable_sq.ae_pos_imp_condExp_pos h𝓜
    (ae_of_all _ fun z ↦ sq_nonneg (s z))
  have hh0 : h ^ 2 =ᵐ[ν.restrict {z | ν[s ^ 2 | 𝓜] z = 0}] 0 := by
    rw [EventuallyEq, ae_restrict_iff' (h𝓜 _ hN)]
    filter_upwards [hpos, hsh] with z hz hz' hAz
    have hs0 : s z = 0 := by
      by_contra hne
      exact (hz (by positivity)).ne' hAz
    simp [hz' hs0]
  exact ae_imp_of_ae_restrict (condExp_ae_eq_restrict_zero hN hh0)

/-- **Differentiability of the conditional `L²` seminorm along a line.** For square-integrable
`s` and `h`, with `h` vanishing where `s` does, the difference quotients at `0` of
`t ↦ √E[(s + t h)² | 𝓜]`, through the quadratic of `condExp_add_smul_sq_ae_eq`, converge in
`L²(ν)` from the right to `E[s h | 𝓜] / √E[s² | 𝓜]`. -/
private theorem tendsto_eLpNorm_slope_sqrt_condExp_sq (h𝓜 : 𝓜 ≤ mY) [SigmaFinite (ν.trim h𝓜)]
    {s h : Y → ℝ} (hs : MemLp s 2 ν) (hh : MemLp h 2 ν) (hsh : ∀ᵐ z ∂ν, s z = 0 → h z = 0) :
    Tendsto (fun t : ℝ ↦ eLpNorm (fun z ↦ t⁻¹ * (√(ν[s ^ 2 | 𝓜] z + 2 * t * ν[s * h | 𝓜] z +
      t ^ 2 * ν[h ^ 2 | 𝓜] z) - √(ν[s ^ 2 | 𝓜] z)) - ν[s * h | 𝓜] z / √(ν[s ^ 2 | 𝓜] z))
      2 ν) (𝓝[>] 0) (𝓝 0) := by
  have hmeas : ∀ F : Y → ℝ, Measurable (ν[F | 𝓜]) := fun F ↦
    (stronglyMeasurable_condExp.mono h𝓜).measurable
  have hA0 := condExp_nonneg (μ := ν) (m := 𝓜) (f := s ^ 2) (ae_of_all _ fun z ↦ sq_nonneg (s z))
  have hC0 := condExp_nonneg (μ := ν) (m := 𝓜) (f := h ^ 2) (ae_of_all _ fun z ↦ sq_nonneg (h z))
  have hCS := hs.condExp_mul_sq_le (m := 𝓜) hh
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (g := fun z ↦ ν[s * h | 𝓜] z / √(ν[s ^ 2 | 𝓜] z))
    ENNReal.ofNat_ne_top (Eventually.of_forall fun t ↦ ?_) (memLp_sqrt_condExp_sq (m := 𝓜) h)
    (C := 2) ?_ ?_
  · exact Measurable.aestronglyMeasurable (by fun_prop (disch := exact hmeas _))
  · -- domination: by the conditional Minkowski inequality, the quadratic is within `t √C` of `√A`
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hth : s + t • h - s = t • h := by abel
    have hsm : (t • h) ^ 2 = (t ^ 2) • h ^ 2 := by
      funext z
      simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
      ring
    filter_upwards [hA0, hCS, condExp_add_smul_sq_ae_eq (𝓜 := 𝓜) hs hh t,
      condExp_smul (μ := ν) (t ^ 2) (h ^ 2) 𝓜,
      (hs.add (hh.const_smul t)).abs_sqrt_condExp_sq_sub_le (m := 𝓜) hs, hC0]
      with z hAz hBz hqz hsmz hz hCz
    rw [hqz, hth, hsm, hsmz, Pi.smul_apply, smul_eq_mul, Real.sqrt_mul (sq_nonneg t),
      Real.sqrt_sq ht.le] at hz
    have := abs_inv_mul_sub_sqrt_sub_div_le hAz hBz ht hz
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact this
  · -- pointwise convergence, using `E[h² | 𝓜] = 0` where `E[s² | 𝓜] = 0`
    filter_upwards [hA0, hCS, ae_condExp_sq_eq_zero_imp h𝓜 hs hsh] with z hAz hBz hACz
    exact tendsto_slope_sqrt_quadratic hAz hBz hACz

variable {Q : ℝ → Measure Y} {b : Y → ℝ}

/-- **The conditional square-root densities are differentiable in `L²`.** Along a path of finite
measures with score `b` relative to a finite `ν`, and for a sub-σ-algebra `𝓜`, the conditional
square-root densities `√E_ν[q_t | 𝓜]` have right derivative `E_ν[q_0 b | 𝓜] / (2 √E_ν[q_0 | 𝓜])`
at `0` in `L²(ν)`, with `q_t = dQ t/dν`. -/
private theorem tendsto_eLpNorm_sqrt_condExp_remainder (h𝓜 : 𝓜 ≤ mY) [IsFiniteMeasure ν]
    [∀ t, IsFiniteMeasure (Q t)] (hb : HasPathScore ν Q b) :
    Tendsto (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * eLpNorm (fun y ↦
      √(ν[fun z ↦ ((Q t).rnDeriv ν z).toReal | 𝓜] y) -
      √(ν[fun z ↦ ((Q 0).rnDeriv ν z).toReal | 𝓜] y) -
      t * (ν[fun z ↦ ((Q 0).rnDeriv ν z).toReal * b z | 𝓜] y / 2 /
        √(ν[fun z ↦ ((Q 0).rnDeriv ν z).toReal | 𝓜] y))) 2 ν) (𝓝[>] 0) (𝓝 0) := by
  set q : ℝ → Y → ℝ := fun t z ↦ ((Q t).rnDeriv ν z).toReal
  set s : ℝ → Y → ℝ := fun t z ↦ √(q t z)
  -- the right derivative of `t ↦ s t` in `L²(ν)`
  set h : Y → ℝ := fun z ↦ 2⁻¹ * (b z * s 0 z)
  have hs : ∀ t, MemLp (s t) 2 ν := fun t ↦ memLp_two_sqrt_toReal_rnDeriv (Q t) ν
  have hh : MemLp h 2 ν := hb.memLp_mul_sqrt.const_mul 2⁻¹
  have hsq : ∀ t, s t ^ 2 = q t := fun t ↦ funext fun z ↦ Real.sq_sqrt ENNReal.toReal_nonneg
  have hsh : s 0 * h = (2 : ℝ)⁻¹ • fun z ↦ q 0 z * b z := by
    funext z
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, h]
    linear_combination (2⁻¹ * b z) *
      Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := (Q 0).rnDeriv ν z))
  have hr : ∀ t, s t - (s 0 + t • h) = pathRemainder ν Q b t := fun t ↦ by
    funext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pathRemainder_apply, h, s,
      q]
    ring
  set A := ν[s 0 ^ 2 | 𝓜]
  set B := ν[s 0 * h | 𝓜]
  set C := ν[h ^ 2 | 𝓜]
  set f : ℝ → Y → ℝ := fun t z ↦ t⁻¹ * (√(A z + 2 * t * B z + t ^ 2 * C z) - √(A z)) - B z / √(A z)
  have hdct : Tendsto (fun t ↦ eLpNorm (f t) 2 ν) (𝓝[>] 0) (𝓝 0) :=
    tendsto_eLpNorm_slope_sqrt_condExp_sq h𝓜 (hs 0) hh
      (ae_of_all _ fun z hz ↦ by simp [h, hz])
  -- for `t > 0`, the normalized remainder is the difference of the conditional seminorms of
  -- `s t` and `s 0 + t h`, divided by `t`, plus `f t`; the first is at most `‖r_t‖ / t`
  have hle : ∀ t > 0, ENNReal.ofReal t⁻¹ * eLpNorm (fun y ↦ √(ν[q t | 𝓜] y) - √(ν[q 0 | 𝓜] y) -
      t * (ν[fun z ↦ q 0 z * b z | 𝓜] y / 2 / √(ν[q 0 | 𝓜] y))) 2 ν ≤
      ENNReal.ofReal t⁻¹ * eLpNorm (pathRemainder ν Q b t) 2 ν + eLpNorm (f t) 2 ν := by
    intro t ht
    have hsplit : t⁻¹ • (fun y ↦ √(ν[q t | 𝓜] y) - √(ν[q 0 | 𝓜] y) -
        t * (ν[fun z ↦ q 0 z * b z | 𝓜] y / 2 / √(ν[q 0 | 𝓜] y))) =ᵐ[ν]
        t⁻¹ • (fun z ↦ √(ν[s t ^ 2 | 𝓜] z) - √(ν[(s 0 + t • h) ^ 2 | 𝓜] z)) + f t := by
      filter_upwards [condExp_smul (μ := ν) (m := 𝓜) (2 : ℝ)⁻¹ (fun z ↦ q 0 z * b z),
        condExp_add_smul_sq_ae_eq (𝓜 := 𝓜) (hs 0) hh t] with z hz hqz
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, f, B, A, hsh, hz, hsq, hqz]
      field_simp
      ring
    rw [← Real.eNorm_eq_ofReal (inv_nonneg.2 ht.le), ← eLpNorm_const_smul, eLpNorm_congr_ae hsplit]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ le_rfl)
    rw [eLpNorm_const_smul, ← hr]
    gcongr
    exact (hs t).eLpNorm_sqrt_condExp_sq_sub_le (m := 𝓜) ((hs 0).add (hh.const_smul t))
  have hsum : Tendsto (fun t ↦ ENNReal.ofReal t⁻¹ * eLpNorm (pathRemainder ν Q b t) 2 ν +
      eLpNorm (f t) 2 ν) (𝓝[>] 0) (𝓝 0) := by
    simpa using hb.tendsto.add hdct
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ ↦ zero_le) (eventually_nhdsWithin_of_forall hle)

end Conditional

variable {X Y : Type*} [MeasurableSpace X] [mY : MeasurableSpace Y] {ν : Measure Y}
  {Q : ℝ → Measure Y} {b : Y → ℝ} {m : Y → X}

/-- The information-loss lemma relative to the image of a finite reference measure, for a
strongly measurable version `G` of the conditional expectation of the score. -/
private theorem HasPathScore.map_of_isFiniteMeasure [IsFiniteMeasure ν]
    [∀ t, IsFiniteMeasure (Q t)] (hb : HasPathScore ν Q b) (hm : Measurable m) {G : X → ℝ}
    (hG : StronglyMeasurable G)
    (hGb : (fun y ↦ G (m y)) =ᵐ[Q 0] (Q 0)[b | MeasurableSpace.comap m ‹_›]) :
    HasPathScore (ν.map m) (fun t ↦ (Q t).map m) G where
  absolutelyContinuous t := (hb.absolutelyContinuous t).map hm
  tendsto := by
    refine (tendsto_eLpNorm_sqrt_condExp_remainder hm.comap_le hb).congr fun t ↦ ?_
    congr 1
    have hmeas : Measurable (pathRemainder (ν.map m) (fun t ↦ (Q t).map m) G t) := by
      rw [show pathRemainder (ν.map m) (fun t ↦ (Q t).map m) G t = _ from
        funext (pathRemainder_apply _ _ _ t)]
      fun_prop (disch := first | exact hG.measurable | exact Measure.measurable_rnDeriv _ _)
    -- Bayes' formula: `E_ν[q_0 b | m] = E_ν[q_0 | m] · G ∘ m`, with `q_0 = dQ 0/dν`
    have hQ0 : ν.withDensity ((Q 0).rnDeriv ν) = Q 0 :=
      withDensity_rnDeriv_eq _ _ (hb.absolutelyContinuous 0)
    have : IsFiniteMeasure (ν.withDensity ((Q 0).rnDeriv ν)) := hQ0 ▸ inferInstance
    have hbi : Integrable b (ν.withDensity ((Q 0).rnDeriv ν)) := by
      rw [hQ0]
      exact (hb.memLp).integrable one_le_two
    have hGb' : (fun y ↦ G (m y)) =ᵐ[ν.withDensity ((Q 0).rnDeriv ν)]
        (ν.withDensity ((Q 0).rnDeriv ν))[b | MeasurableSpace.comap m ‹_›] := by
      rw [hQ0]
      exact hGb
    have hbayes := condExp_toReal_smul_of_ae_eq_condExp_withDensity
      ((Q 0).measurable_rnDeriv ν).aemeasurable hbi
      (hG.comp_measurable (comap_measurable m)).aestronglyMeasurable hGb'
    simp only [smul_eq_mul] at hbayes
    rw [eLpNorm_map_measure hmeas.aestronglyMeasurable hm.aemeasurable]
    refine eLpNorm_congr_ae ?_
    filter_upwards [toReal_rnDeriv_map (hb.absolutelyContinuous t) hm,
      toReal_rnDeriv_map (hb.absolutelyContinuous 0) hm, hbayes,
      condExp_nonneg (μ := ν) (m := MeasurableSpace.comap m ‹_›)
        (f := fun z ↦ ((Q 0).rnDeriv ν z).toReal) (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
      with y h1 h2 h3 h4
    simp only [Function.comp_apply, pathRemainder_apply] at h3 ⊢
    rw [h1, h2, ← h3]
    set A := ν[fun z ↦ ((Q 0).rnDeriv ν z).toReal | MeasurableSpace.comap m ‹_›] y
    rcases h4.eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · have hsA := Real.mul_self_sqrt h4
      have hs0 := (Real.sqrt_pos.2 hpos).ne'
      field_simp
      linear_combination (t * G (m y)) * hsA

/-- **The information-loss lemma** (van der Vaart, Lemma 25.34). Let `t ↦ Q t` be a path of finite
measures on `Y` with path score `b` relative to a σ-finite `ν`, and `m : Y → X` measurable. Then
the image path `t ↦ (Q t).map m` has path score `G`, relative to any σ-finite `ν'` dominating the
image laws, for every `G` with `G ∘ m` a version of the conditional expectation `E_{Q 0}[b | m]`.
The score `b` need not be measurable. -/
theorem HasPathScore.map [SigmaFinite ν] [∀ t, IsFiniteMeasure (Q t)]
    (hb : HasPathScore ν Q b) (hm : Measurable m) {ν' : Measure X} [SigmaFinite ν']
    (hν' : ∀ t, (Q t).map m ≪ ν') {G : X → ℝ} (hG : AEStronglyMeasurable G ((Q 0).map m))
    (hGb : (fun y ↦ G (m y)) =ᵐ[Q 0] (Q 0)[b | MeasurableSpace.comap m ‹_›]) :
    HasPathScore ν' (fun t ↦ (Q t).map m) G := by
  -- pass to a finite reference measure equivalent to `ν`, and to a measurable version of `G`
  have hQ : ∀ t, Q t ≪ ν.toFinite := fun t ↦
    (hb.absolutelyContinuous t).trans (absolutelyContinuous_toFinite ν)
  have hb' : HasPathScore ν.toFinite Q b :=
    (hasPathScore_iff_of_absolutelyContinuous hb.absolutelyContinuous hQ).1 hb
  have hGmk : (fun y ↦ hG.mk G (m y)) =ᵐ[Q 0] (Q 0)[b | MeasurableSpace.comap m ‹_›] :=
    EventuallyEq.trans (EventuallyEq.symm (ae_of_ae_map hm.aemeasurable hG.ae_eq_mk)) hGb
  exact ((hasPathScore_iff_of_absolutelyContinuous (fun t ↦ (hQ t).map hm) hν').1
    (hb'.map_of_isFiniteMeasure hm hG.stronglyMeasurable_mk hGmk)).congr_ae hG.ae_eq_mk.symm

/-- **The information-loss lemma** (van der Vaart, Lemma 25.34), with the conditional expectation
operator: if a path of finite measures through `η` has path score `b ∈ L²(η)`, then its image
under a measurable `m` has path score `condExpOperator η ℝ m hm b ∈ L²(η.map m)`, relative to any
σ-finite measure dominating the image laws. -/
theorem hasPathScore_map {η : Measure Y} [∀ t, IsFiniteMeasure (Q t)] (hQ0 : Q 0 = η)
    [SigmaFinite ν] {b : Lp ℝ 2 η} (hb : HasPathScore ν Q b) (hm : Measurable m)
    {ν' : Measure X} [SigmaFinite ν'] (hν' : ∀ t, (Q t).map m ≪ ν') :
    HasPathScore ν' (fun t ↦ (Q t).map m) (condExpOperator η ℝ m hm b) := by
  subst hQ0
  exact hb.map hm hν' (Lp.aestronglyMeasurable _)
    ((coeFn_pullbackL2 (Q 0) ℝ m hm _).symm.trans
      (pullbackL2_condExpOperator_ae_eq_of_isFiniteMeasure (Q 0) ℝ m hm b))

end MeasureTheory.Measure
