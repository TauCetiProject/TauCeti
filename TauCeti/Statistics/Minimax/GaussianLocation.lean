/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Location
public import TauCeti.Statistics.Minimax.Fano
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.Statistics.Minimax.LeCam

/-!
# Minimax lower bounds in Gaussian location models

In the Gaussian location experiment `Y = f + σ ξ` on a Euclidean space, with `ξ` standard
Gaussian and `σ ≠ 0`, the relative entropy between the laws at `a` and `b` is
`‖a - b‖² / (2 σ²)`. With this value Fano's method and Le Cam's two-point method become lower
bounds for the minimax risk, under the squared distance loss, of the experiment restricted to
any set `{f | p f}` of means: the hypotheses are a separated finite family in the set, in a ball
around a reference point, respectively two separated points of the set.

## Main results

* `TauCeti.klDiv_gaussianLocationKernel`: the relative entropy `‖a - b‖² / (2 σ²)`.
* `TauCeti.minimaxRisk_gaussianLocationKernel_ge_of_fano`: Fano's method. For a finite family
  `C` of at least two means, `2 s`-separated, with `‖f - b‖² ≤ r` on `C`, the minimax risk is at
  least `s² (1 - (r / (2 σ²) + log 2) / log |C|)`.
* `TauCeti.minimaxRisk_gaussianLocationKernel_ge_of_klDiv`: Le Cam's two-point method. For two
  means at distance at least `2 s` with `‖f₀ - f₁‖² / (2 σ²) ≤ α`, the minimax risk is at least
  `s² max (exp (-α) / 4) ((1 - √(α / 2)) / 2)`.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, §2.2, §2.4 and
  §2.7.
* C. Giraud, *Introduction to High-Dimensional Statistics*, 2nd ed., Chapman and Hall/CRC, 2021,
  §3.4.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory

namespace TauCeti

variable {ι : Type*} [Fintype ι] {σ : ℝ}

/-- The relative entropy between two laws of the Gaussian location experiment on Euclidean space
with a common scale `σ ≠ 0` is `‖a - b‖ ^ 2 / (2 σ ^ 2)`. -/
theorem klDiv_gaussianLocationKernel (hσ : σ ≠ 0) (a b : EuclideanSpace ℝ ι) :
    klDiv (gaussianLocationKernel (EuclideanSpace ℝ ι) σ a)
        (gaussianLocationKernel (EuclideanSpace ℝ ι) σ b) =
      ENNReal.ofReal (‖a - b‖ ^ 2 / (2 * σ ^ 2)) := by
  classical
  rw [gaussianLocationKernel_eq_multivariateGaussian,
    gaussianLocationKernel_eq_multivariateGaussian, klDiv_multivariateGaussian a b (by positivity)]

variable {p : EuclideanSpace ℝ ι → Prop}

/-- **Fano's method in a Gaussian location model.** Let `C` be a finite family of at least two
means satisfying `p`, pairwise at distance at least `2 s`, with `‖f - b‖² ≤ r` on `C` for a
reference point `b`. Then the minimax risk of the experiment `Y = f + σ ξ`, `p f`, under the
squared distance loss is at least `s² (1 - (r / (2 σ²) + log 2) / log |C|)`. -/
theorem minimaxRisk_gaussianLocationKernel_ge_of_fano (hσ : σ ≠ 0)
    {C : Finset (EuclideanSpace ℝ ι)} (hC : ∀ f ∈ C, p f) (hcard : 2 ≤ C.card) {s r : ℝ}
    (hs0 : 0 ≤ s) (hsep : (C : Set (EuclideanSpace ℝ ι)).Pairwise fun f g ↦ 2 * s ≤ dist f g)
    (b : EuclideanSpace ℝ ι) (hr : ∀ f ∈ C, ‖f - b‖ ^ 2 ≤ r) :
    ENNReal.ofReal (s ^ 2 * (1 - (r / (2 * σ ^ 2) + Real.log 2) / Real.log C.card)) ≤
      minimaxRisk
        (fun (f : {f // p f}) (a : EuclideanSpace ℝ ι) ↦ ENNReal.ofReal (‖a - f.val‖ ^ 2))
        ((gaussianLocationKernel (EuclideanSpace ℝ ι) σ).comap Subtype.val
          measurable_subtypeVal) := by
  set θ : Fin C.card → {f // p f} := fun j ↦
    ⟨(C.equivFin.symm j).val, hC _ (C.equivFin.symm j).property⟩
  have hkl (j : Fin C.card) :
      klDiv (((gaussianLocationKernel (EuclideanSpace ℝ ι) σ).comap Subtype.val
        measurable_subtypeVal) (θ j)) (gaussianLocationKernel (EuclideanSpace ℝ ι) σ b) =
        ENNReal.ofReal (‖(θ j).val - b‖ ^ 2 / (2 * σ ^ 2)) := by
    rw [Kernel.comap_apply, klDiv_gaussianLocationKernel hσ]
  have hsum : (C.card : ℝ)⁻¹ * ∑ j, (klDiv (((gaussianLocationKernel (EuclideanSpace ℝ ι)
      σ).comap Subtype.val measurable_subtypeVal) (θ j))
        (gaussianLocationKernel (EuclideanSpace ℝ ι) σ b)).toReal ≤ r / (2 * σ ^ 2) := by
    have hle (j : Fin C.card) : (klDiv (((gaussianLocationKernel (EuclideanSpace ℝ ι)
        σ).comap Subtype.val measurable_subtypeVal) (θ j))
          (gaussianLocationKernel (EuclideanSpace ℝ ι) σ b)).toReal ≤ r / (2 * σ ^ 2) := by
      rw [hkl, ENNReal.toReal_ofReal (by positivity)]
      gcongr
      exact hr _ (C.equivFin.symm j).property
    have hc : (0 : ℝ) < C.card := by exact_mod_cast (by omega : 0 < C.card)
    rw [inv_mul_le_iff₀ hc]
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ ↦ hle j
  have hlog : 0 < Real.log C.card := Real.log_pos (by exact_mod_cast (by omega : 1 < C.card))
  have h := minimaxRisk_ge_of_fano ((gaussianLocationKernel (EuclideanSpace ℝ ι) σ).comap
    Subtype.val measurable_subtypeVal) Subtype.val hcard θ hs0
    (fun i j hij ↦ hsep (C.equivFin.symm i).property (C.equivFin.symm j).property
      fun h ↦ hij (C.equivFin.symm.injective (Subtype.ext h)))
    (gaussianLocationKernel (EuclideanSpace ℝ ι) σ b) fun j ↦ by
      rw [hkl]
      exact ENNReal.ofReal_ne_top
  simp only [dist_eq_norm] at h
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
  gcongr

/-- **Le Cam's two-point method in a Gaussian location model.** Let `f₀` and `f₁` be means
satisfying `p`, at distance at least `2 s`, with `‖f₀ - f₁‖² / (2 σ²) ≤ α`. Then the minimax risk
of the experiment `Y = f + σ ξ`, `p f`, under the squared distance loss is at least
`s² max (exp (-α) / 4) ((1 - √(α / 2)) / 2)`. -/
theorem minimaxRisk_gaussianLocationKernel_ge_of_klDiv (hσ : σ ≠ 0) {f₀ f₁ : EuclideanSpace ℝ ι}
    (h₀ : p f₀) (h₁ : p f₁) {s α : ℝ} (hs0 : 0 ≤ s) (hs : 2 * s ≤ dist f₀ f₁)
    (hα : ‖f₀ - f₁‖ ^ 2 / (2 * σ ^ 2) ≤ α) :
    ENNReal.ofReal (s ^ 2 * max (Real.exp (-α) / 4) ((1 - √(α / 2)) / 2)) ≤
      minimaxRisk
        (fun (f : {f // p f}) (a : EuclideanSpace ℝ ι) ↦ ENNReal.ofReal (‖a - f.val‖ ^ 2))
        ((gaussianLocationKernel (EuclideanSpace ℝ ι) σ).comap Subtype.val
          measurable_subtypeVal) := by
  have h := minimaxRisk_ge_of_klDiv ((gaussianLocationKernel (EuclideanSpace ℝ ι) σ).comap
    Subtype.val measurable_subtypeVal) Subtype.val ⟨f₀, h₀⟩ ⟨f₁, h₁⟩ hs0 hs
    (le_trans (by positivity) hα)
    (by rw [Kernel.comap_apply, Kernel.comap_apply, klDiv_gaussianLocationKernel hσ]
        exact ENNReal.ofReal_le_ofReal hα)
  simpa only [dist_eq_norm] using h

end TauCeti
