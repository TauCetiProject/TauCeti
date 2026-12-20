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
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Hermite.Addition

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
(`TauCeti.TimeFrequencyAnalysis.analysisHilbertBasis`).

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
  rw [stft_eq_fourier, Real.fourier_eq', hermiteMatrixElement_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_hermiteFunctionLp (𝕜 := ℂ) m,
    (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae
      (coeFn_hermiteFunctionLp (𝕜 := ℂ) n)] with t ht ht'
  have hphase : -2 * Real.pi * ⟪t, ω⟫_ℝ = 0 + -(2 * Real.pi * ω) * t := by
    rw [Real.inner_apply]
    ring
  rw [ht, ht', hphase, ← sub_eq_add_neg]
  simp only [smul_eq_mul, coe_algebraMap, conj_ofReal]
  ring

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

private theorem measurePreserving_planeEquiv :
    MeasurePreserving planeEquiv volume (ENNReal.ofReal (2 * Real.pi)⁻¹ • volume) := by
  refine ⟨planeEquiv.measurable, ?_⟩
  have h := Real.map_volume_mul_left (a := -(2 * Real.pi)) (neg_ne_zero.2 Real.two_pi_pos.ne')
  rw [abs_inv, abs_neg, abs_of_pos Real.two_pi_pos] at h
  rw [coe_planeEquiv, Measure.volume_eq_prod, ← Measure.map_prod_map _ _ measurable_neg
    (measurable_const_mul _), h, Measure.map_neg_eq_self, Measure.prod_smul_right]

/-- The vector `(2π)^{-1/2} E_{mn}(x, y, 0)` of `L²(ℝ²)`. -/
private def hermiteMatrixElementLp (i : ℕ × ℕ) : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  ((memLp_two_hermiteMatrixElement i.1 i.2).const_mul
    (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)).toLp _

private theorem coeFn_hermiteMatrixElementLp (i : ℕ × ℕ) :
    hermiteMatrixElementLp i =ᵐ[volume] fun p ↦
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) * hermiteMatrixElement i.1 i.2 p.1 p.2 0 :=
  MemLp.coeFn_toLp _

private theorem inner_hermiteMatrixElementLp {i : ℕ × ℕ} {F : Lp ℂ 2 (volume : Measure (ℝ × ℝ))}
    {f : ℝ × ℝ → ℂ} (hf : F =ᵐ[volume] f) :
    ⟪hermiteMatrixElementLp i, F⟫_ℂ = ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) *
      ∫ p, f p * conj (hermiteMatrixElement i.1 i.2 p.1 p.2 0) := by
  rw [hermiteMatrixElementLp, L2.toLp_inner_of_ae_eq _ hf, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [RCLike.inner_apply, map_mul, conj_ofReal]
  ring

private theorem orthonormal_hermiteMatrixElementLp : Orthonormal ℂ hermiteMatrixElementLp := by
  refine orthonormal_iff_ite.2 fun i j ↦ ?_
  rw [inner_hermiteMatrixElementLp (coeFn_hermiteMatrixElementLp j)]
  simp only [mul_assoc, integral_const_mul, integral_hermiteMatrixElement]
  have h : (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi)) =
      1 := by
    rw [← mul_assoc, ← Real.rpow_add Real.two_pi_pos, ← Real.rpow_add_one Real.two_pi_pos.ne']
    norm_num
  split_ifs with h₁ h₂ h₂
  · exact_mod_cast h
  all_goals simp_all [Prod.ext_iff]

private theorem eq_zero_of_forall_inner_hermiteMatrixElementLp
    {F : Lp ℂ 2 (volume : Measure (ℝ × ℝ))}
    (hF : ∀ i, ⟪hermiteMatrixElementLp i, F⟫_ℂ = 0) : F = 0 := by
  have hc : ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.two_pi_pos _).ne'
  have hG : MemLp (F ∘ planeEquiv) 2 volume :=
    ((Lp.memLp F).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
      measurePreserving_planeEquiv
  let b := analysisHilbertBasis (hermiteHilbertBasis ℂ) (hermiteHilbertBasis ℂ)
  have h0 : hG.toLp _ = 0 := b.eq_zero_of_forall_inner_eq_zero fun ⟨n, m⟩ ↦ by
    let f : ℝ × ℝ → ℂ := fun p ↦ F p * conj (hermiteMatrixElement m n p.1 p.2 0)
    have hf : ∫ p, f p = 0 := by
      have h := hF (m, n)
      rwa [inner_hermiteMatrixElementLp (ae_eq_refl _), mul_eq_zero,
        or_iff_right (ofReal_ne_zero.2 hc)] at h
    rw [inner_eq_zero_symm, L2.inner_toLp]
    calc ∫ w, ⟪b (n, m) w, (F ∘ planeEquiv) w⟫_ℂ = ∫ w, f (planeEquiv w) := by
          refine integral_congr_ae ?_
          filter_upwards [coeFn_analysisHilbertBasis (hermiteHilbertBasis ℂ)
            (hermiteHilbertBasis ℂ) (n, m)] with w hw
          simp only [b, hw, coe_hermiteHilbertBasis, stft_hermiteFunctionLp, f,
            Function.comp_apply, planeEquiv_apply, RCLike.inner_apply]
      _ = 0 := by
          rw [measurePreserving_planeEquiv.integral_comp', integral_smul_measure, hf, smul_zero]
  have h1 : ∀ᵐ w, F (planeEquiv w) = 0 :=
    hG.coeFn_toLp.symm.trans ((Lp.eq_zero_iff_ae_eq_zero).1 h0)
  have h2 := measurePreserving_planeEquiv.symm.quasiMeasurePreserving.ae h1
  rw [Measure.ae_ennreal_smul_measure_iff (by simp [Real.pi_pos])] at h2
  exact (Lp.eq_zero_iff_ae_eq_zero).2 (h2.mono fun p hp ↦ by simpa using hp)

/-- **Completeness of the Hermite matrix elements**: the Hilbert basis of `L²(ℝ²)` whose vector at
`(m, n)` is `(x, y) ↦ (2π)^{-1/2} E_{mn}(x, y, 0)`. -/
def hermiteMatrixElementHilbertBasis :
    HilbertBasis (ℕ × ℕ) ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_hermiteMatrixElementLp <|
    (Submodule.eq_bot_iff _).2 fun _ hF ↦ eq_zero_of_forall_inner_hermiteMatrixElementLp fun i ↦
      (Submodule.mem_orthogonal _ _).1 hF _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The vector of `hermiteMatrixElementHilbertBasis` at `(m, n)` is represented by
`(x, y) ↦ (2π)^{-1/2} E_{mn}(x, y, 0)`. -/
theorem coeFn_hermiteMatrixElementHilbertBasis (i : ℕ × ℕ) :
    ⇑(hermiteMatrixElementHilbertBasis i) =ᵐ[volume] fun p ↦
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) * hermiteMatrixElement i.1 i.2 p.1 p.2 0 := by
  rw [hermiteMatrixElementHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact coeFn_hermiteMatrixElementLp i

end TauCeti
