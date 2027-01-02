/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.KullbackLeibler.Gaussian
public import TauCeti.Statistics.Minimax.Fano
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.Hamming
import TauCeti.InformationTheory.Hamming
import TauCeti.Statistics.Minimax.Assouad
import TauCeti.Statistics.Minimax.LeCam

/-!
# Minimax lower bounds in Gaussian location models

In the Gaussian location experiment `Y = f + σ ξ` on a Euclidean space, with `ξ` standard
Gaussian and `σ ≠ 0`, the relative entropy between the laws at `a` and `b` is
`‖a - b‖² / (2 σ²)`. With this value Fano's method, Le Cam's two-point method and
Assouad's lemma become lower bounds for the minimax risk, under the squared distance loss, of the
experiment restricted to any set `{f | p f}` of means: the hypotheses are a separated finite family
in the set, in a ball around a reference point, respectively two separated points of the set,
respectively a cube of points of the set.

## Main results

* `TauCeti.klDiv_gaussianLocationKernel`: the relative entropy `‖a - b‖² / (2 σ²)`.
* `TauCeti.minimaxRisk_gaussianLocationKernel_ge_of_fano`: Fano's method. For a finite family
  `C` of at least two means, `2 s`-separated, with `‖f - b‖² ≤ r` on `C`, the minimax risk is at
  least `s² (1 - (r / (2 σ²) + log 2) / log |C|)`.
* `TauCeti.minimaxRisk_gaussianLocationKernel_ge_of_klDiv`: Le Cam's two-point method. For two
  means at distance at least `2 s` with `‖f₀ - f₁‖² / (2 σ²) ≤ α`, the minimax risk is at least
  `s² max (exp (-α) / 4) ((1 - √(α / 2)) / 2)`.
* `TauCeti.minimaxRisk_gaussianLocationKernel_ge_of_assouad`: Assouad's lemma. For means `θ ω`
  indexed by the cube `κ → Bool` with `c * hammingDist ω ω' ≤ ‖θ ω - θ ω'‖²` and
  `‖θ ω - θ ω'‖² / (2 σ²) ≤ α` for neighbours, the minimax risk is at least
  `(c / 8) |κ| max (exp (-α) / 2) (1 - √(α / 2))`.
* `TauCeti.minimaxRisk_gaussianLocationKernel_le_iSup_lintegral_pi`: the minimax risk is at most the
  worst risk of any randomized estimator on `ι → ℝ` from independent observations `N(θ i, σ²)`, for
  the loss `∑ i, (y i - θ i)²`. This transfers the lower bounds to coordinates.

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
  -- The average divergence in `h` is at most `r / (2 σ²)`, by `hsum`.
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (div_le_div_of_nonneg_right (add_le_add hsum le_rfl) hlog.le) _)
    (sq_nonneg s)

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

/-- **Assouad's lemma in a Gaussian location model.** Let `θ ω`, for `ω` in the cube `κ → Bool`, be
means satisfying `p` with `c * hammingDist ω ω' ≤ ‖θ ω - θ ω'‖²`, and with
`‖θ ω - θ ω'‖² / (2 σ²) ≤ α` for vertices at Hamming distance `1`. Then the minimax risk of the
experiment `Y = f + σ ξ`, `p f`, under the squared distance loss is at least
`(c / 8) |κ| max (exp (-α) / 2) (1 - √(α / 2))`. -/
theorem minimaxRisk_gaussianLocationKernel_ge_of_assouad (hσ : σ ≠ 0) {κ : Type*} [Fintype κ]
    {θ : (κ → Bool) → EuclideanSpace ℝ ι} (hp : ∀ ω, p (θ ω)) {c α : ℝ}
    (hθ : ∀ ω ω', c * hammingDist ω ω' ≤ ‖θ ω - θ ω'‖ ^ 2)
    (hα : ∀ ω ω', hammingDist ω ω' = 1 → ‖θ ω - θ ω'‖ ^ 2 / (2 * σ ^ 2) ≤ α) :
    ENNReal.ofReal (c / 8 * Fintype.card κ * max (Real.exp (-α) / 2) (1 - √(α / 2))) ≤
      minimaxRisk
        (fun (f : {f // p f}) (a : EuclideanSpace ℝ ι) ↦ ENNReal.ofReal (‖a - f.val‖ ^ 2))
        ((gaussianLocationKernel (EuclideanSpace ℝ ι) σ).comap Subtype.val
          measurable_subtypeVal) := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨j⟩⟩
  · simp
  have hα0 : 0 ≤ α := le_trans (by positivity) <|
    hα _ _ (hammingDist_update_eq_one (fun _ ↦ false) j (b := true) (by simp))
  have h := minimaxRisk_ge_of_assouad_klDiv ((gaussianLocationKernel (EuclideanSpace ℝ ι) σ).comap
    Subtype.val measurable_subtypeVal) Subtype.val (fun ω ↦ ⟨θ ω, hp ω⟩) (c := c)
    (by simpa only [dist_eq_norm] using hθ) hα0
    (fun ω ω' h ↦ by
      rw [Kernel.comap_apply, Kernel.comap_apply, klDiv_gaussianLocationKernel hσ]
      exact ENNReal.ofReal_le_ofReal (hα ω ω' h))
  simpa only [dist_eq_norm] using h

/-- **The Gaussian location model in coordinates.** The minimax risk of the experiment
`Y = f + σ ξ`, `p f`, under the squared distance loss is at most the worst risk of any randomized
estimator `κ` on `ι → ℝ`, for the loss `∑ i, (y i - θ i)²` and independent observations with the
laws `N(θ i, σ²)`, over the means `θ` satisfying `p`. -/
theorem minimaxRisk_gaussianLocationKernel_le_iSup_lintegral_pi (σ : ℝ)
    (κ : Kernel (ι → ℝ) (ι → ℝ)) [IsMarkovKernel κ] :
    minimaxRisk
        (fun (f : {f // p f}) (a : EuclideanSpace ℝ ι) ↦ ENNReal.ofReal (‖a - f.val‖ ^ 2))
        ((gaussianLocationKernel (EuclideanSpace ℝ ι) σ).comap Subtype.val
          measurable_subtypeVal) ≤
      ⨆ θ : {θ : ι → ℝ // p (WithLp.toLp 2 θ)},
        ∫⁻ y, ENNReal.ofReal (∑ i, (y i - θ.val i) ^ 2)
          ∂(κ ∘ₘ Measure.pi fun i ↦ gaussianReal (θ.val i) (σ ^ 2).toNNReal) := by
  have ho : Measurable (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) := by fun_prop
  have ht : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  -- The estimator `κ`, read on Euclidean space.
  have := Kernel.IsMarkovKernel.map (κ.comap _ ho) ht
  refine iInf₂_le_of_le ((κ.comap _ ho).map (WithLp.toLp 2)) this (iSup_le fun f ↦ ?_)
  refine le_iSup_of_le ⟨WithLp.ofLp f.val, f.property⟩ (le_of_eq ?_)
  have hlaw : (((κ.comap _ ho).map (WithLp.toLp 2)) ∘ₖ
      ((gaussianLocationKernel (EuclideanSpace ℝ ι) σ).comap Subtype.val
        measurable_subtypeVal)) f =
      (κ ∘ₘ Measure.pi fun i ↦ gaussianReal (f.val i) (σ ^ 2).toNNReal).map (WithLp.toLp 2) := by
    rw [Kernel.comp_apply, Kernel.comap_apply, gaussianLocationKernel_eq_map_pi,
      ← Measure.map_comp _ _ ht, ← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
      Measure.deterministic_comp_eq_map, Measure.map_map ho ht]
    simp only [Function.comp_def, Measure.map_id']
  rw [hlaw, lintegral_map (by fun_prop) ht]
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]

end TauCeti
