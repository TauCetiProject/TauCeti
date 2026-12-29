/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Semiparametric.PathScore.Basic
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Pullback
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import TauCeti.MeasureTheory.Function.ConditionalExpectation.CauchySchwarz
import TauCeti.MeasureTheory.Function.ConditionalExpectation.WithDensity

/-!
# Scores of image paths: the information-loss lemma

If `t ↦ Q t` is a path of finite measures on `Y` with path score `b` relative to a σ-finite `ν`,
and `m : Y → X` is measurable, then the image path `t ↦ (Q t).map m` has path score the
conditional expectation of `b` given `m`, relative to any σ-finite measure dominating the image
laws (van der Vaart, Lemma 25.34). Observing only `m(Y)` thus replaces each score by its
conditional expectation, which is how the tangent spaces of missing-data models arise from the
full-data ones.

The score of the image path is determined only up to null sets of `(Q 0).map m`, and any `G`
that is a.e.-strongly-measurable for `(Q 0).map m`, with `G ∘ m` a version of `E_{Q 0}[b | m]`,
will do; for `b ∈ L²(Q 0)` one such `G` is the conditional expectation operator
`MeasureTheory.Measure.condExpOperator` applied to `b`.

The proof works with a finite reference measure on `Y` and its image on `X`. The image laws have
densities `p_t` with `p_t ∘ m = E_ν[q_t | m]`, `q_t = dQ t/dν` (Mathlib's `toReal_rnDeriv_map`), so
`√(p_t ∘ m)` is the conditional `L²` seminorm `√E_ν[s_t² | m]` of `s_t = √q_t`. That seminorm is
`1`-Lipschitz in `L²` (`MeasureTheory.MemLp.eLpNorm_sqrt_condExp_sq_sub_le`), which reduces the
path `s_t` to the line `s_0 + t h`, `h = b s_0 / 2`, at the cost of the path remainder. Along the
line the conditional second moment is a quadratic in `t`, whose square root is differentiable in
`L²` (`MeasureTheory.MemLp.tendsto_eLpNorm_slope_sqrt_condExp_sq`). Bayes' formula
(`MeasureTheory.condExp_toReal_smul_of_ae_eq_condExp_withDensity`) identifies the derivative.

## Main results

* `MeasureTheory.Measure.HasPathScore.map`: the image of a path with score `b` under a
  measurable `m` has path score every a.e.-strongly-measurable `G` (for `(Q 0).map m`) on `X`
  with `G ∘ m` a version of `E_{Q 0}[b | m]`.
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

section Conditional

variable {Y : Type*} {𝓜 mY : MeasurableSpace Y} {ν : Measure Y} {Q : ℝ → Measure Y} {b : Y → ℝ}

/-- **The conditional square-root densities are differentiable in `L²`.** Along a path of finite
measures with score `b` relative to `ν`, and for any σ-algebra `𝓜`, the conditional
square-root densities `√E_ν[q_t | 𝓜]` have right derivative `E_ν[q_0 b | 𝓜] / (2 √E_ν[q_0 | 𝓜])`
at `0` in `L²(ν)`, with `q_t = dQ t/dν`. -/
private theorem tendsto_eLpNorm_sqrt_condExp_remainder [∀ t, IsFiniteMeasure (Q t)]
    (hb : HasPathScore ν Q b) :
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
    (hs 0).tendsto_eLpNorm_slope_sqrt_condExp_sq (m := 𝓜) hh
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
        (hs 0).condExp_add_smul_sq_ae_eq (m := 𝓜) hh t] with z hz hqz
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
    refine (tendsto_eLpNorm_sqrt_condExp_remainder (𝓜 := MeasurableSpace.comap m ‹_›) hb).congr
      fun t ↦ ?_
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
image laws, for every a.e.-strongly-measurable `G` (for `(Q 0).map m`) with `G ∘ m` a version of
the conditional expectation `E_{Q 0}[b | m]`.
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
