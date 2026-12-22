/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.Privacy.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Differential privacy: basic composition

Two randomized algorithms on data sets of `n` records are run adaptively: the first releases
`y ∼ M₁ D`, and the second, seeing `y`, releases `z ∼ M₂ D y`. The joint release is the
composition-product `M₁ D ⊗ₘ M₂ D`, a measure on pairs `(y, z)`. If `M₁` is
`(ε₁, δ₁)`-differentially private and, for every first release `y`, the second stage
`D ↦ M₂ D y` is `(ε₂, δ₂)`-differentially private, then the joint release is
`(ε₁ + ε₂, δ₁ + δ₂)`-differentially private (Dwork–Roth, *The algorithmic foundations of
differential privacy*, 2014, Thm 3.16, p. 43, and its adaptive form Thm B.1, p. 267).

For an event `A` of pairs with sections `A_y`, the second-stage probability `M₂ D y A_y` is at most
`min(1, e^ε₂ M₂ D' y A_y) + δ₂`; the truncated function takes values in `[0, 1]`, so the function
form of the privacy inequality (`TauCeti.IsDifferentiallyPrivate.lintegral_le`) for `M₁` compares
its integrals against `M₁ D` and `M₁ D'`, paying `δ₁` once.

## Main results

* `TauCeti.isDifferentiallyPrivate_compProd`: basic adaptive composition of two private
  algorithms; the privacy parameters add.

The proof is adapted from `CKSD.isDifferentiallyPrivate_compProd` in lean-CKSD
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Learning/Privacy/Basic.lean`, which is
stated for kernels and an arbitrary neighbour relation; its layer-cake stage is
`TauCeti.IsDifferentiallyPrivate.lintegral_le`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {X Y₁ Y₂ : Type*} [DecidableEq X] [MeasurableSpace Y₁] [MeasurableSpace Y₂] {n : ℕ}

/-- **Basic composition** (Dwork–Roth, Thm 3.16 and Thm B.1). Let `M₁` be an
`(ε₁, δ₁)`-differentially private algorithm with probability measures as values, and let `M₂`
assign to each data set a Markov kernel (or the zero kernel) from first releases to second
releases, such that `D ↦ M₂ D y` is `(ε₂, δ₂)`-differentially private for every first release `y`.
Then the adaptive joint release `D ↦ M₁ D ⊗ₘ M₂ D` is `(ε₁ + ε₂, δ₁ + δ₂)`-differentially
private. -/
theorem isDifferentiallyPrivate_compProd (M₁ : (Fin n → X) → Measure Y₁)
    (hM₁ : ∀ D, IsProbabilityMeasure (M₁ D)) (M₂ : (Fin n → X) → Kernel Y₁ Y₂)
    (hM₂ : ∀ D, IsZeroOrMarkovKernel (M₂ D)) (ε₁ ε₂ δ₁ δ₂ : ℝ)
    (h₁ : IsDifferentiallyPrivate M₁ ε₁ δ₁)
    (h₂ : ∀ y, IsDifferentiallyPrivate (fun D ↦ M₂ D y) ε₂ δ₂) :
    IsDifferentiallyPrivate (fun D ↦ M₁ D ⊗ₘ M₂ D) (ε₁ + ε₂) (δ₁ + δ₂) := by
  rcases isEmpty_or_nonempty (Fin n → X) with hX | ⟨⟨D₀⟩⟩
  · exact isDifferentiallyPrivate_iff.2 fun D ↦ hX.elim D
  obtain ⟨y₀⟩ := nonempty_of_isProbabilityMeasure (M₁ D₀)
  have hδ₁ := h₁.delta_nonneg D₀
  have hδ₂ := (h₂ y₀).delta_nonneg D₀
  refine (isDifferentiallyPrivate_iff_measure_le (fun _ ↦ inferInstance) (by positivity)).2
    fun D D' hD A hA ↦ ?_
  simp only [Measure.compProd_apply hA]
  set c₂ := ENNReal.ofReal (Real.exp ε₂)
  -- `g E y` is the second-stage probability of the section of `A` at `y`.
  set g : (Fin n → X) → Y₁ → ℝ≥0∞ := fun E y ↦ M₂ E y (Prod.mk y ⁻¹' A)
  -- The truncation `h y = min 1 (e^ε₂ g D' y)` has values in `[0, 1]`.
  set h : Y₁ → ℝ≥0∞ := fun y ↦ min 1 (c₂ * g D' y)
  have hg : ∀ y, g D y ≤ h y + ENNReal.ofReal δ₂ := fun y ↦ by
    have h2 : g D y ≤ c₂ * g D' y + ENNReal.ofReal δ₂ :=
      (isDifferentiallyPrivate_iff_measure_le (fun _ ↦ inferInstance) hδ₂).1 (h₂ y) D D' hD _
        (measurable_prodMk_left hA)
    rcases le_total 1 (c₂ * g D' y) with hc | hc
    · simpa only [h, min_eq_left hc] using prob_le_one.trans le_self_add
    · simpa only [h, min_eq_right hc] using h2
  have hstep₁ : ∫⁻ y, g D y ∂M₁ D ≤ ∫⁻ y, h y ∂M₁ D + ENNReal.ofReal δ₂ :=
    (lintegral_mono hg).trans_eq (by
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one])
  have hstep₂ := h₁.lintegral_le (fun _ ↦ inferInstance) hD (f := h) fun _ ↦ min_le_left _ _
  have hstep₃ : ∫⁻ y, h y ∂M₁ D' ≤ c₂ * ∫⁻ y, g D' y ∂M₁ D' := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun y ↦ min_le_right _ _
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_add hδ₁ hδ₂]
  calc ∫⁻ y, g D y ∂M₁ D
      ≤ ENNReal.ofReal (Real.exp ε₁) * ∫⁻ y, h y ∂M₁ D' + ENNReal.ofReal δ₁ +
          ENNReal.ofReal δ₂ := hstep₁.trans (by gcongr)
    _ ≤ ENNReal.ofReal (Real.exp ε₁) * (c₂ * ∫⁻ y, g D' y ∂M₁ D') + ENNReal.ofReal δ₁ +
          ENNReal.ofReal δ₂ := by gcongr
    _ = _ := by rw [mul_assoc, add_assoc]

end TauCeti
