/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Bochner.Orbit
import TauCeti.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Integral

/-!
# Matrix coefficients of vectors fixed by a reproducing kernel

Suppose `e` is a Hermitian kernel whose translated convolutions are scalar multiples of `e`.
For two vectors fixed by the integrated kernel, with the right orbit a.e. strongly measurable,
their matrix coefficient is their inner product times the normalized inverted kernel
`g ↦ e g⁻¹ / e 1`. With the normalization at the identity, the squared integral
for a single fixed vector `v` is `‖v‖ ^ 4 / ‖e 1‖`, the inverse formal degree for a unit vector
and a discrete-series kernel.

The two-sided averaging argument (including the Fubini step) adapts
`New.IsBoundedMeasurable.integral_inner_translate` from `Lib/DiscreteSeries/Bessel/SchurBound.lean`
of lsernau/grh-lean (commit `72fead1`). The squared-integral formula adapts
`New.IsBesselFunction.lintegral_enorm_sq_integral_inner_translate` from
`New/Spanning/Bessel/SchurBound.lean` at the same commit, for a unitary action on a real or complex
inner product space.
-/

public section

open MeasureTheory Filter
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace MonoidHom

variable {G 𝕜 H : Type*} [RCLike 𝕜] [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  [MeasurableInv G] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H]
  {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
  (ρ : G →* H ≃ₗᵢ[𝕜] H) {e : G → 𝕜}

/-- A matrix coefficient between vectors fixed by the integrated kernel equals the normalized
inverted kernel times the inner product of the vectors. -/
theorem inner_apply_eq_of_reproducing_kernel
    (hstar : ∀ᵐ x ∂μ, e x⁻¹ = conj (e x))
    (hconv : ∀ g, ∀ᵐ z ∂μ, ∫ x, e x * e ((x * g)⁻¹ * z) ∂μ = (e g⁻¹ / e 1) * e z)
    {u v : H} (hρ : AEStronglyMeasurable (fun x ↦ ρ x v) μ)
    (hu : ∫ x, e x • ρ x u ∂μ = u) (hv : ∫ x, e x • ρ x v ∂μ = v)
    (g : G) : ⟪u, ρ g v⟫_𝕜 = (e g⁻¹ / e 1) * ⟪u, v⟫_𝕜 := by
  by_cases hu₀ : u = 0
  · simp [hu₀]
  by_cases hv₀ : v = 0
  · simp [hv₀]
  have hcomplete : CompleteSpace H := by
    by_contra h
    exact hv₀ (hv.symm.trans (integral_of_not_completeSpace h))
  have hiu := Integrable.of_integral_ne_zero (hu.trans_ne hu₀)
  have hiv := Integrable.of_integral_ne_zero (hv.trans_ne hv₀)
  have he := TauCeti.integrable_kernel_of_integral_smul_eq_self
    (fun x ↦ (ρ x).toLinearIsometry) hv₀ hρ hv
  let F : G → 𝕜 := fun z ↦ ⟪u, ρ z v⟫_𝕜
  have hone (w : H) : ρ 1 w = w := by simp
  -- Fixedness gives an averaging identity on each side of the coefficient.
  have hright (z : G) : (∫ y, e y * F (z * y) ∂μ) = F z := by
    let T := (ρ z).toLinearIsometry.toContinuousLinearMap
    calc
      _ = ∫ y, ((innerSL 𝕜 u).comp T) (e y • ρ y v) ∂μ := by
        simp [T, F]
      _ = F z := by rw [ContinuousLinearMap.integral_comp_comm _ hiv, hv]; simp [T, F]
  have hleft (z : G) : (∫ x, e x * F (x * z) ∂μ) = F z := by
    have hinner : (∫ x, ⟪e x • ρ x u, ρ z v⟫_𝕜 ∂μ) = F z := by
      simpa only [innerSLFlip_apply_apply, hu, F] using
        (innerSLFlip 𝕜 (ρ z v)).integral_comp_commSL RCLike.conj_smul hiu
    rw [← hinner, ← integral_inv_eq_self (fun x ↦ ⟪e x • ρ x u, ρ z v⟫_𝕜) μ]
    refine integral_congr_ae (hstar.mono fun x hx ↦ ?_)
    -- Expose the two integrands after inversion to use conjugation and unitarity.
    change e x * F (x * z) = ⟪e x⁻¹ • ρ x⁻¹ u, ρ z v⟫_𝕜
    rw [inner_smul_left, hx, starRingEnd_self_apply, (ρ x⁻¹).inner_map_eq_flip,
      ← LinearIsometryEquiv.inv_def, ← map_inv, inv_inv]
    simp [F]
  -- Move both averages onto the kernel, where convolution reduces them to one average.
  calc
    F g = ∫ x, e x * (∫ y, e y * F (x * g * y) ∂μ) ∂μ := by simp_rw [hright, hleft]
    _ = ∫ x, ∫ z, (e x * e ((x * g)⁻¹ * z)) * F z ∂μ ∂μ := by
      congr 1 with x
      rw [← integral_const_mul, ← integral_mul_left_eq_self
        (fun z ↦ (e x * e ((x * g)⁻¹ * z)) * F z) (x * g)]
      simp [mul_assoc]
    _ = ∫ z, (∫ x, e x * e ((x * g)⁻¹ * z) ∂μ) * F z ∂μ := by
      simpa only [mul_inv_rev, mul_assoc] using TauCeti.integral_integral_mul_comp_inv_mul_swap he
        (he.comp_mul_left g⁻¹) (aestronglyMeasurable_const.inner hρ)
        (.of_forall fun z ↦ by simpa using norm_inner_le_norm u (ρ z v))
    _ = (e g⁻¹ / e 1) * ⟪u, v⟫_𝕜 := by
      rw [integral_congr_ae ((hconv g).mono fun z hz ↦ congrArg (· * F z) hz)]
      simp_rw [mul_assoc, integral_const_mul]
      congr 1
      simpa only [one_mul, F, hone] using hright 1

/-- The lower Lebesgue integral of the squared norm of a matrix coefficient between kernel-fixed
vectors is their squared inner product norm divided by the norm of the kernel at the identity. -/
theorem lintegral_enorm_sq_inner_of_reproducing_kernel
    (hstar : ∀ᵐ x ∂μ, e x⁻¹ = conj (e x))
    (hconv : ∀ g, ∀ᵐ z ∂μ, ∫ x, e x * e ((x * g)⁻¹ * z) ∂μ = (e g⁻¹ / e 1) * e z)
    (hnorm : ∫ x, e x * e x⁻¹ ∂μ = e 1)
    {u v : H} (hρ : AEStronglyMeasurable (fun x ↦ ρ x v) μ)
    (hu : ∫ x, e x • ρ x u ∂μ = u) (hv : ∫ x, e x • ρ x v ∂μ = v) :
    (∫⁻ g, ‖⟪u, ρ g v⟫_𝕜‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (‖⟪u, v⟫_𝕜‖ ^ 2 / ‖e 1‖) := by
  have hcoeff := ρ.inner_apply_eq_of_reproducing_kernel hstar hconv hρ hu hv
  by_cases h₁ : e 1 = 0
  · simp [hcoeff, h₁]
  have hsq : (fun x ↦ e x * e x⁻¹) =ᵐ[μ] fun x ↦ ((‖e x‖ ^ 2 : ℝ) : 𝕜) :=
    hstar.mono fun x hx ↦ by dsimp only; rw [hx, RCLike.mul_conj, RCLike.ofReal_pow]
  have hint : Integrable (fun x ↦ ‖e x‖ ^ 2) μ := by
    simpa only [RCLike.ofReal_re] using
      (Integrable.of_integral_ne_zero (hnorm.trans_ne h₁) |>.congr hsq).re
  rw [integral_congr_ae hsq, integral_ofReal] at hnorm
  have hn : (∫ x, ‖e x‖ ^ 2 ∂μ) = ‖e 1‖ := by
    rw [← hnorm, RCLike.norm_ofReal,
      abs_of_nonneg (integral_nonneg fun x ↦ sq_nonneg ‖e x‖)]
  have hpoint : (fun g ↦ ‖⟪u, ρ g v⟫_𝕜‖ ^ 2) =ᵐ[μ]
      fun g ↦ ‖e g‖ ^ 2 * (‖⟪u, v⟫_𝕜‖ ^ 2 / ‖e 1‖ ^ 2) := hstar.mono fun g hg ↦ by
    dsimp only
    rw [hcoeff, norm_mul, norm_div, hg, RCLike.norm_conj, mul_pow, div_pow]
    ring
  have hnn : ∀ᵐ g ∂μ, 0 ≤ ‖⟪u, ρ g v⟫_𝕜‖ ^ 2 := .of_forall fun _ ↦ sq_nonneg _
  have hi : Integrable (fun g ↦ ‖⟪u, ρ g v⟫_𝕜‖ ^ 2) μ := (hint.mul_const _).congr hpoint.symm
  calc
    _ = ENNReal.ofReal (∫ g, ‖⟪u, ρ g v⟫_𝕜‖ ^ 2 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi hnn]
      simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = _ := by
      rw [integral_congr_ae hpoint, integral_mul_const, hn]
      congr 1
      field_simp [norm_ne_zero_iff.mpr h₁]

/-- The Bochner integral of the squared norm of a matrix coefficient between kernel-fixed vectors.
For `u = v`, the numerator is the fourth power of the vector norm. -/
theorem integral_norm_sq_inner_of_reproducing_kernel
    (hstar : ∀ᵐ x ∂μ, e x⁻¹ = conj (e x))
    (hconv : ∀ g, ∀ᵐ z ∂μ, ∫ x, e x * e ((x * g)⁻¹ * z) ∂μ = (e g⁻¹ / e 1) * e z)
    (hnorm : ∫ x, e x * e x⁻¹ ∂μ = e 1)
    {u v : H} (hρ : AEStronglyMeasurable (fun x ↦ ρ x v) μ)
    (hu : ∫ x, e x • ρ x u ∂μ = u) (hv : ∫ x, e x • ρ x v ∂μ = v) :
    (∫ g, ‖⟪u, ρ g v⟫_𝕜‖ ^ 2 ∂μ) = ‖⟪u, v⟫_𝕜‖ ^ 2 / ‖e 1‖ := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    ((aestronglyMeasurable_const.inner hρ).norm.pow 2)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [ρ.lintegral_enorm_sq_inner_of_reproducing_kernel hstar hconv hnorm hρ hu hv,
    ENNReal.toReal_ofReal (by positivity)]

end MonoidHom
