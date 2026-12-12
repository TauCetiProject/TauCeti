/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Statistics.ExponentialFamily.Basic

import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Change of parameter for paired statistics

The law of a pair of statistics under an exponential family changes by an exponential tilt
whose potential splits into the two parameter differences. This identifies the joint law used
when conditioning on one part of a sufficient statistic.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace MeasureTheory.Measure

open TauCeti

section Joint

variable {X E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [OpensMeasurableSpace F]

/-- Changing the natural parameter of a joint exponential family from `p₁` to `p` and pushing the
result forward by `(S, T)` tilts the pushforward of the family at `p₁` by the parameter
difference. -/
theorem map_exponentialFamilyMeasure_prodMk_eq_tilted (ν : Measure X) {T : X → E} {S : X → F}
    (hT : AEMeasurable T ν) (hS : AEMeasurable S ν) {p₁ : WithLp 2 (E × F)}
    (hp₁ : p₁ ∈ naturalParameterSpace ν (fun x ↦ WithLp.toLp 2 (T x, S x)))
    (p : WithLp 2 (E × F)) :
    (exponentialFamilyMeasure ν (fun x ↦ WithLp.toLp 2 (T x, S x)) p).map (fun x ↦ (S x, T x)) =
      ((exponentialFamilyMeasure ν (fun x ↦ WithLp.toLp 2 (T x, S x)) p₁).map
        (fun x ↦ (S x, T x))).tilted fun q ↦
          ⟪(WithLp.ofLp (p - p₁)).1, q.2⟫ + ⟪(WithLp.ofLp (p - p₁)).2, q.1⟫ := by
  have hg : Measurable fun q : F × E ↦
      ⟪(WithLp.ofLp (p - p₁)).1, q.2⟫ + ⟪(WithLp.ofLp (p - p₁)).2, q.1⟫ :=
    ((continuous_const.inner continuous_id).measurable.comp measurable_snd).add
      ((continuous_const.inner continuous_id).measurable.comp measurable_fst)
  let P₁ := exponentialFamilyMeasure ν (fun x ↦ WithLp.toLp 2 (T x, S x)) p₁
  have hP₁ : P₁ ≪ ν := by
    dsimp only [P₁]
    rw [exponentialFamilyMeasure_def]
    exact tilted_absolutelyContinuous _ _
  have hf := (hS.prodMk hT).mono_ac hP₁
  have hmap : (P₁.tilted ((fun q : F × E ↦
      ⟪(WithLp.ofLp (p - p₁)).1, q.2⟫ + ⟪(WithLp.ofLp (p - p₁)).2, q.1⟫) ∘
        (fun x ↦ (S x, T x)))).map (fun x ↦ (S x, T x)) =
      (P₁.map (fun x ↦ (S x, T x))).tilted (fun q ↦
        ⟪(WithLp.ofLp (p - p₁)).1, q.2⟫ + ⟪(WithLp.ofLp (p - p₁)).2, q.1⟫) := by
    have heq := hf.ae_eq_mk
    rw [tilted_congr (heq.fun_comp (fun q : F × E ↦
      ⟪(WithLp.ofLp (p - p₁)).1, q.2⟫ + ⟪(WithLp.ofLp (p - p₁)).2, q.1⟫)),
      Measure.map_congr (heq.filter_mono (tilted_absolutelyContinuous _ _).ae_le),
      Measure.map_congr heq]
    exact P₁.map_tilted hf.measurable_mk hg
  rw [exponentialFamilyMeasure_eq_tilted hp₁ p]
  simpa only [Function.comp_def, WithLp.prod_inner_apply] using hmap

end Joint

end MeasureTheory.Measure
