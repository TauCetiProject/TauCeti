/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Fourier.STFT.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Lp
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Hermite.MatrixElement
import TauCeti.Analysis.Fourier.STFT.HilbertBasis
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.SMulMeasure
-- Reuse the private Fourier representation of the Hermite matrix elements.
import all TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Hermite.Addition

/-!
# Completeness of the Hermite matrix elements

The matrix elements `E_{mn}(x, y, z) = ⟪ψₘ, U(x, y, z) ψₙ⟫` of the Schrödinger operators
`(U(x, y, z) f)(u) = e^{i(z + yu)} f(u + x)` in the basis of Hermite functions
(`TauCeti.hermiteMatrixElement`) are orthogonal on the plane `z = 0` with squared norm `2π`
(`TauCeti.integral_hermiteMatrixElement`). This file shows that they are complete: the functions
`(2π)^{-1/2} E_{mn}(x, y, 0)` are a Hilbert basis of `L²(ℝ²)`.

Up to the substitution `(x, ω) ↦ (-x, -2πω)`, the function `E_{mn}(·, ·, 0)` is the short-time
Fourier transform of `ψₘ` with window `ψₙ` (`TauCeti.stft_hermiteFunctionLp`), so completeness is
that of the short-time Fourier transforms of a Hilbert basis of `L²(ℝ)`
(`HilbertBasis.stft`).

## Main definitions

* `TauCeti.hermiteMatrixElementHilbertBasis`: the Hilbert basis `(2π)^{-1/2} E_{mn}(x, y, 0)` of
  `L²(ℝ²)`.

## Main results

* `TauCeti.stft_hermiteFunctionLp`: the short-time Fourier transforms of the Hermite functions.
* `TauCeti.coeFn_hermiteMatrixElementHilbertBasis`: the vectors of the basis.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §12.1.6, pp. 417–418.
-/

public section

noncomputable section

open Complex MeasureTheory TauCeti.TimeFrequencyAnalysis
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti

/-- The short-time Fourier transform of the Hermite function `ψₘ` with window `ψₙ` is
`(x, ω) ↦ E_{mn}(-x, -2πω, 0)`. -/
theorem stft_hermiteFunctionLp (m n : ℕ) (w : ℝ × ℝ) :
    stft (hermiteFunctionLp ℂ n) (hermiteFunctionLp ℂ m) w =
      hermiteMatrixElement m n (-w.1) (-(2 * Real.pi * w.2)) 0 := by
  obtain ⟨x, ω⟩ := w
  rw [stft_eq_fourier, hermiteMatrixElement_eq_fourier, neg_mul_neg,
    inv_mul_cancel_left₀ Real.two_pi_pos.ne', SchwartzMap.fourier_coe]
  refine Real.fourier_congr_ae ?_ ω
  filter_upwards [coeFn_hermiteFunctionLp (𝕜 := ℂ) m,
    (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae
      (coeFn_hermiteFunctionLp (𝕜 := ℂ) n)] with t ht ht'
  rw [ht, ht', hermiteProductSchwartz_apply, ← sub_eq_add_neg, ofReal_mul]
  simp only [coe_algebraMap, conj_ofReal]

/-- The substitution `(x, ω) ↦ (-x, -2πω)` of the plane. -/
private def planeEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
  ((Homeomorph.neg ℝ).prodCongr
    (Homeomorph.mulLeft₀ (-(2 * Real.pi)) (neg_ne_zero.2 Real.two_pi_pos.ne'))).toMeasurableEquiv

private theorem coe_planeEquiv : ⇑planeEquiv = Prod.map Neg.neg (-(2 * Real.pi) * ·) := by
  rw [planeEquiv, Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_prodCongr, Homeomorph.coe_neg,
    Homeomorph.coe_mulLeft₀]

private theorem planeEquiv_apply (w : ℝ × ℝ) :
    planeEquiv w = (-w.1, -(2 * Real.pi * w.2)) := by
  rw [coe_planeEquiv, Prod.map_apply', neg_mul]

/-- The positive constant `(2π)⁻¹`, by which `planeEquiv` scales the Lebesgue measure. -/
private def planeScale : NNReal := Real.toNNReal (2 * Real.pi)⁻¹

private theorem planeScale_ne_zero : planeScale ≠ 0 := by
  simp [planeScale, Real.pi_pos]

private theorem measurePreserving_planeEquiv :
    MeasurePreserving planeEquiv volume (planeScale • volume) := by
  refine ⟨planeEquiv.measurable, ?_⟩
  have h := Real.map_volume_mul_left (a := -(2 * Real.pi)) (neg_ne_zero.2 Real.two_pi_pos.ne')
  rw [abs_inv, abs_neg, abs_of_pos Real.two_pi_pos] at h
  rw [coe_planeEquiv, Measure.volume_eq_prod, ← Measure.map_prod_map _ _ measurable_neg
    (measurable_const_mul _), h, Measure.map_neg_eq_self, Measure.prod_smul_right]
  rw [planeScale, ← ENNReal.ofNNReal_toNNReal, Measure.coe_nnreal_smul]

/-- **Completeness of the Hermite matrix elements**: the Hilbert basis of `L²(ℝ²)` whose vector at
`(m, n)` is `(x, y) ↦ (2π)^{-1/2} E_{mn}(x, y, 0)`. It is the Hilbert basis of short-time Fourier
transforms of Hermite functions, transported by the substitution `planeEquiv` and rescaled. -/
def hermiteMatrixElementHilbertBasis :
    HilbertBasis (ℕ × ℕ) ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :=
  ((HilbertBasis.stft (hermiteHilbertBasis ℂ) (hermiteHilbertBasis ℂ)).reindex
    (Equiv.prodComm ℕ ℕ)).mapₗᵢ
      ((Lp.compMeasurePreservingₗᵢEquiv ℂ measurePreserving_planeEquiv.symm
        measurePreserving_planeEquiv (.of_forall planeEquiv.symm_apply_apply)).trans
        (Lp.smulMeasureₗᵢ volume 2 ℂ planeScale_ne_zero))

/-- The vector of `hermiteMatrixElementHilbertBasis` at `(m, n)` is represented by
`(x, y) ↦ (2π)^{-1/2} E_{mn}(x, y, 0)`. -/
theorem coeFn_hermiteMatrixElementHilbertBasis (i : ℕ × ℕ) :
    ⇑(hermiteMatrixElementHilbertBasis i) =ᵐ[volume] fun p ↦
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) * hermiteMatrixElement i.1 i.2 p.1 p.2 0 := by
  have hc := planeScale_ne_zero
  have hp := measurePreserving_planeEquiv.symm
  set b := HilbertBasis.stft (hermiteHilbertBasis ℂ) (hermiteHilbertBasis ℂ)
  have hb := (Measure.ae_smul_measure_iff hc).1 <| hp.quasiMeasurePreserving.ae_eq_comp
    (HilbertBasis.coeFn_stft (hermiteHilbertBasis ℂ) (hermiteHilbertBasis ℂ) i.swap)
  have hP := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hp measurePreserving_planeEquiv
    (.of_forall planeEquiv.symm_apply_apply) (b i.swap)
  filter_upwards [Lp.coeFn_smulMeasureₗᵢ (p := 2) (𝕜 := ℂ) hc
    (Lp.compMeasurePreservingₗᵢEquiv ℂ hp measurePreserving_planeEquiv
      (.of_forall planeEquiv.symm_apply_apply) (b i.swap)),
    (Measure.ae_smul_measure_iff hc).1 hP, hb] with p h₁ h₂ h₃
  have hscale : ((planeScale : ℝ) ^ (2 : ENNReal).toReal⁻¹ : ℝ) =
      (2 * Real.pi) ^ (-(1 / 2 : ℝ)) := by
    rw [planeScale, Real.coe_toNNReal _ (inv_nonneg.2 Real.two_pi_pos.le),
      Real.inv_rpow Real.two_pi_pos.le, ← Real.rpow_neg Real.two_pi_pos.le]
    norm_num
  obtain ⟨q, rfl⟩ := planeEquiv.surjective p
  simp only [hermiteMatrixElementHilbertBasis, HilbertBasis.mapₗᵢ_apply,
    HilbertBasis.reindex_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
    LinearIsometryEquiv.trans_apply]
  rw [h₁, h₂, h₃]
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, coe_hermiteHilbertBasis,
    planeEquiv.symm_apply_apply, stft_hermiteFunctionLp, hscale, Complex.real_smul]
  simp only [planeEquiv_apply]

end TauCeti
