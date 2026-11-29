/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Matrix coefficients of vectors fixed by a reproducing kernel

An integrable Hermitian kernel whose convolution with each of its translates is a scalar
multiple of itself imposes the same matrix coefficient on all unitary representations. On
vectors fixed by the integrated kernel, the matrix coefficients are multiples of the
normalized inverted kernel. In particular their squared integrals are given by the inverse
of the kernel's mass at the identity (the formal degree for a discrete-series kernel).

This is the matrix-coefficient argument for the Bessel Schur estimate
(`New.IsBesselFunction.lintegral_enorm_sq_integral_inner_translate`) in
`New/Spanning/Bessel/SchurBound.lean` of lsernau/grh-lean (commit `72fead1`), stated for
a unitary action on a complex inner product space.
-/

public section

open MeasureTheory Filter Complex
open scoped ComplexConjugate InnerProductSpace

namespace MonoidHom

section

variable {G H : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
  (ρ : G →* H ≃ₗᵢ[ℂ] H) {e : G → ℂ}

omit [μ.IsInvInvariant] in
/-- Move the two weights of the compressed matrix coefficient inside one integral. -/
private theorem integral_integral_reproducing_coefficient (he : Integrable e μ) {u v : H}
    (hρ : AEStronglyMeasurable (fun z ↦ ρ z v) μ) (g : G) :
    (∫ x, ∫ z, (e x * e ((x * g)⁻¹ * z)) * ⟪u, ρ z v⟫_ℂ ∂μ ∂μ) =
      ∫ z, (∫ x, e x * e ((x * g)⁻¹ * z) ∂μ) * ⟪u, ρ z v⟫_ℂ ∂μ := by
  have hmp := measurePreserving_prod_inv_mul (μ := μ) (ν := μ)
  have hprod := he.mul_prod (he.comp_mul_left g⁻¹)
  have hint : Integrable (fun p : G × G ↦ (e p.1 * e ((p.1 * g)⁻¹ * p.2)) * ⟪u, ρ p.2 v⟫_ℂ)
      (μ.prod μ) := by
    apply Integrable.mul_bdd (c := ‖u‖ * ‖v‖) _
      ((aestronglyMeasurable_const.inner hρ).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
      (.of_forall fun p ↦ by simpa using norm_inner_le_norm u (ρ p.2 v))
    simpa only [mul_inv_rev, mul_assoc, Function.comp_def] using
      hmp.integrable_comp_of_integrable hprod
  rw [integral_integral_swap hint]
  simp_rw [integral_mul_const]

/-- A kernel fixing a nonzero vector in a unitary action is integrable: testing the weighted
orbit against the orbit itself recovers the kernel. -/
theorem integrable_kernel_of_integral_smul_eq_self {M V : Type*} [Monoid M] [MeasurableSpace M]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : M →* V ≃ₗᵢ[ℂ] V)
    {ν : Measure M} {k : M → ℂ} {v : V} (hv₀ : v ≠ 0)
    (hπ : AEStronglyMeasurable (fun x ↦ π x v) ν) (hv : ∫ x, k x • π x v ∂ν = v) :
    Integrable k ν := by
  have hiv := Integrable.of_integral_ne_zero (hv.trans_ne hv₀)
  have hnorm : (‖v‖ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₀)
  have hk := (hπ.inner hiv.aestronglyMeasurable).const_mul (((‖v‖ : ℂ) ^ 2)⁻¹)
  have hme : AEStronglyMeasurable k ν := hk.congr (.of_forall fun x ↦ by
    simp [inner_smul_right, inner_self_eq_norm_sq_to_K, mul_left_comm, hnorm])
  refine (integrable_norm_iff hme).mp ((integrable_mul_const_iff
    (isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mpr hv₀)) (fun x ↦ ‖k x‖)).mp ?_)
  simpa only [norm_smul, LinearIsometryEquiv.norm_map] using hiv.norm

/-- A matrix coefficient between vectors fixed by the integrated kernel equals the normalized
inverted kernel times the inner product of the vectors. -/
theorem inner_apply_eq_of_reproducing_kernel
    (hstar : ∀ x, e x⁻¹ = conj (e x))
    (hconv : ∀ g z, ∫ x, e x * e ((x * g)⁻¹ * z) ∂μ = (e g⁻¹ / e 1) * e z)
    {u v : H} (hρ : AEStronglyMeasurable (fun x ↦ ρ x v) μ)
    (hu : ∫ x, e x • ρ x u ∂μ = u) (hv : ∫ x, e x • ρ x v ∂μ = v)
    (g : G) : ⟪u, ρ g v⟫_ℂ = (e g⁻¹ / e 1) * ⟪u, v⟫_ℂ := by
  by_cases hu₀ : u = 0
  · simp [hu₀]
  by_cases hv₀ : v = 0
  · simp [hv₀]
  have hcomplete : CompleteSpace H := by
    by_contra h
    exact hv₀ (hv.symm.trans (integral_of_not_completeSpace h))
  have hiu := Integrable.of_integral_ne_zero (hu.trans_ne hu₀)
  have hiv := Integrable.of_integral_ne_zero (hv.trans_ne hv₀)
  have he := ρ.integrable_kernel_of_integral_smul_eq_self hv₀ hρ hv
  let F : G → ℂ := fun z ↦ ⟪u, ρ z v⟫_ℂ
  -- Fixedness gives an averaging identity on each side of the coefficient.
  have hright (z : G) : (∫ y, e y * F (z * y) ∂μ) = F z := by
    calc
      _ = ∫ y, ⟪u, (ρ z).toLinearIsometry.toContinuousLinearMap (e y • ρ y v)⟫_ℂ ∂μ := by
        simp [F, map_mul, LinearIsometryEquiv.coe_mul, inner_smul_right]
      _ = F z := by
        let T := (ρ z).toLinearIsometry.toContinuousLinearMap
        rw [integral_inner (T.integrable_comp hiv), T.integral_comp_comm hiv, hv]
        rfl
  have hmul (a b : G) (w : H) : ρ (a * b) w = ρ a (ρ b w) := by simp [LinearIsometryEquiv.coe_mul]
  have hleft (z : G) : (∫ x, e x * F (x * z) ∂μ) = F z := by
    have hinner : (∫ x, ⟪e x • ρ x u, ρ z v⟫_ℂ ∂μ) = F z := by
      calc
        _ = conj (∫ x, ⟪ρ z v, e x • ρ x u⟫_ℂ ∂μ) := by
          rw [← integral_conj]
          simp only [inner_conj_symm]
        _ = F z := by rw [integral_inner hiu, hu, inner_conj_symm]
    rw [← hinner, ← integral_inv_eq_self (fun x ↦ ⟪e x • ρ x u, ρ z v⟫_ℂ) μ]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have h := (ρ x).inner_map_map (ρ x⁻¹ u) (ρ z v)
    rw [← hmul, ← hmul, mul_inv_cancel, map_one, LinearIsometryEquiv.coe_one, id_eq] at h
    simp only [inner_smul_left, hstar, starRingEnd_self_apply, F, h]
  -- Move both averages onto the kernel, where convolution reduces them to one average.
  calc
    F g = ∫ x, e x * (∫ y, e y * F (x * g * y) ∂μ) ∂μ := by simp_rw [hright, hleft]
    _ = ∫ x, ∫ z, (e x * e ((x * g)⁻¹ * z)) * F z ∂μ ∂μ := by
      congr 1 with x
      rw [← integral_const_mul, ← integral_mul_left_eq_self
        (fun z ↦ (e x * e ((x * g)⁻¹ * z)) * F z) (x * g)]
      simp [mul_assoc]
    _ = ∫ z, (∫ x, e x * e ((x * g)⁻¹ * z) ∂μ) * F z ∂μ :=
      integral_integral_reproducing_coefficient ρ he hρ g
    _ = (e g⁻¹ / e 1) * ⟪u, v⟫_ℂ := by
      simp only [hconv, mul_assoc, integral_const_mul]
      congr 1
      simpa only [one_mul, F, map_one, LinearIsometryEquiv.coe_one, id_eq] using hright 1

/-- The integral of the squared norm of a fixed vector's matrix coefficient is the fourth
power of the vector norm divided by the absolute value of the kernel at the identity. -/
theorem integral_norm_sq_inner_of_reproducing_kernel
    (hstar : ∀ x, e x⁻¹ = conj (e x))
    (hconv : ∀ g z, ∫ x, e x * e ((x * g)⁻¹ * z) ∂μ = (e g⁻¹ / e 1) * e z)
    {v : H} (hρ : AEStronglyMeasurable (fun x ↦ ρ x v) μ)
    (hv : ∫ x, e x • ρ x v ∂μ = v) :
    (∫ g, ‖⟪v, ρ g v⟫_ℂ‖ ^ 2 ∂μ) = ‖v‖ ^ 4 / ‖e 1‖ := by
  by_cases h₁ : e 1 = 0
  · simp [ρ.inner_apply_eq_of_reproducing_kernel hstar hconv hρ hv hv, h₁]
  have h := hconv 1 1
  have hsq (x : G) : e x * e x⁻¹ = ((‖e x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hstar, mul_conj, Complex.sq_norm]
  simp only [mul_one, inv_one, div_self h₁, one_mul, hsq, integral_complex_ofReal] at h
  have hn : ‖e 1‖ = ∫ x, ‖e x‖ ^ 2 ∂μ := by
    rw [← h, norm_real, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x ↦ sq_nonneg ‖e x‖)]
  have hpoint (g : G) : ‖⟪v, ρ g v⟫_ℂ‖ ^ 2 = ‖e g‖ ^ 2 * (‖v‖ ^ 4 / ‖e 1‖ ^ 2) := by
    rw [ρ.inner_apply_eq_of_reproducing_kernel hstar hconv hρ hv hv,
      inner_self_eq_norm_sq_to_K, norm_mul, norm_div, hstar, norm_conj]
    simp only [norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg v), mul_pow, div_pow]
    ring
  simp_rw [hpoint, integral_mul_const, ← hn]
  have hn₁ : ‖e 1‖ ≠ 0 := norm_ne_zero_iff.mpr h₁
  field_simp

end

end MonoidHom
