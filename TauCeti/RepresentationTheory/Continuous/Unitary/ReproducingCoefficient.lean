/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Group.Integral

/-!
# Matrix coefficients of vectors fixed by a reproducing kernel

Suppose `e` is a Hermitian kernel whose translated convolutions are scalar multiples of `e`.
For two vectors `u`, `v` fixed by the integrated kernel, with the orbit `g ↦ ρ g v` a.e. strongly
measurable, their matrix coefficient is their inner product times the normalized inverted kernel
`g ↦ e g⁻¹ / e 1`. The squared integral for a single fixed vector `v` is `‖v‖ ^ 4 / ‖e 1‖`, the
inverse formal degree for a unit vector and a discrete-series kernel; the normalization
`∫ e x * e x⁻¹ = e 1` it needs follows from the fixedness of a nonzero `v`.

The averaging argument adapts `New.IsBoundedMeasurable.integral_inner_translate` and the squared
integral adapts `New.IsBesselFunction.lintegral_enorm_sq_integral_inner_translate`, both from the
`SchurBound.lean` files of lsernau/grh-lean (commit `72fead1`). The Lean code is adapted from the
open Tau Ceti pull request #48760 by sqrt-of-2.
-/

public section

open MeasureTheory Filter
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace MonoidHom

variable {G 𝕜 H : Type*} [RCLike 𝕜] [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  [MeasurableInv G] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H]
  {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
  (ρ : G →* H ≃ₗᵢ[𝕜] H) {e : G → 𝕜}

omit [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsInvInvariant] in
/-- A nonzero vector fixed by an integrated family of vectors forces completeness, since the
Bochner integral vanishes on an incomplete space. -/
private theorem completeSpace_of_integral_smul_eq_self {v : H} (hv : ∫ x, e x • ρ x v ∂μ = v)
    (hv₀ : v ≠ 0) : CompleteSpace H :=
  by_contra fun h ↦ hv₀ (hv.symm.trans (integral_of_not_completeSpace h))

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
  have hcomplete := completeSpace_of_integral_smul_eq_self ρ hv hv₀
  have hiu := Integrable.of_integral_ne_zero (hu.trans_ne hu₀)
  have hiv := Integrable.of_integral_ne_zero (hv.trans_ne hv₀)
  have he := TauCeti.integrable_kernel_of_integral_smul_eq_self
    (fun x ↦ (ρ x).toLinearIsometry) hv₀ hρ hv
  let F : G → 𝕜 := fun z ↦ ⟪u, ρ z v⟫_𝕜
  -- Fixedness gives an averaging identity on each side of the coefficient.
  have hright (z : G) : (∫ y, e y * F (z * y) ∂μ) = F z := by
    let T := (ρ z).toLinearIsometry.toContinuousLinearMap
    calc
      _ = ∫ y, ((innerSL 𝕜 u).comp T) (e y • ρ y v) ∂μ := by simp [T, F]
      _ = F z := by rw [ContinuousLinearMap.integral_comp_comm _ hiv, hv]; simp [T, F]
  have hleft (z : G) : (∫ x, e x * F (x * z) ∂μ) = F z := by
    have hinner : (∫ x, ⟪e x • ρ x u, ρ z v⟫_𝕜 ∂μ) = F z := by
      simpa only [innerSLFlip_apply_apply, hu, F] using
        (innerSLFlip 𝕜 (ρ z v)).integral_comp_commSL RCLike.conj_smul hiu
    rw [← hinner, ← integral_inv_eq_self (fun x ↦ ⟪e x • ρ x u, ρ z v⟫_𝕜) μ]
    refine integral_congr_ae (hstar.mono fun x hx ↦ ?_)
    -- Restate the goal with both integrands beta-reduced and `F` unfolded, so that the rewrites
    -- below can see the scalar `e x⁻¹` and the isometry `ρ x⁻¹`.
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
      simpa [F] using hright 1

/-- The kernel of a reproducing kernel with a nonzero fixed vector does not vanish at the
identity. -/
theorem apply_one_ne_zero_of_reproducing_kernel
    (hstar : ∀ᵐ x ∂μ, e x⁻¹ = conj (e x))
    (hconv : ∀ g, ∀ᵐ z ∂μ, ∫ x, e x * e ((x * g)⁻¹ * z) ∂μ = (e g⁻¹ / e 1) * e z)
    {v : H} (hρ : AEStronglyMeasurable (fun x ↦ ρ x v) μ) (hv : ∫ x, e x • ρ x v ∂μ = v)
    (hv₀ : v ≠ 0) : e 1 ≠ 0 := fun h ↦ (inner_self_ne_zero (𝕜 := 𝕜)).mpr hv₀ (by
  simpa [h] using ρ.inner_apply_eq_of_reproducing_kernel hstar hconv hρ hv hv 1)

/-- A reproducing kernel with a nonzero fixed vector is normalized: `∫ e x * e x⁻¹ = e 1`. This
follows by pairing the fixedness of `v` with `v` and inserting the coefficient formula. -/
theorem integral_mul_inv_eq_of_reproducing_kernel
    (hstar : ∀ᵐ x ∂μ, e x⁻¹ = conj (e x))
    (hconv : ∀ g, ∀ᵐ z ∂μ, ∫ x, e x * e ((x * g)⁻¹ * z) ∂μ = (e g⁻¹ / e 1) * e z)
    {v : H} (hρ : AEStronglyMeasurable (fun x ↦ ρ x v) μ) (hv : ∫ x, e x • ρ x v ∂μ = v)
    (hv₀ : v ≠ 0) : ∫ x, e x * e x⁻¹ ∂μ = e 1 := by
  have := completeSpace_of_integral_smul_eq_self ρ hv hv₀
  have h := integral_inner (𝕜 := 𝕜) (Integrable.of_integral_ne_zero (hv.trans_ne hv₀)) v
  simp only [hv, inner_smul_right, ρ.inner_apply_eq_of_reproducing_kernel hstar hconv hρ hv hv]
    at h
  rw [show (fun x ↦ e x * (e x⁻¹ / e 1 * ⟪v, v⟫_𝕜)) = fun x ↦ e x * e x⁻¹ * (⟪v, v⟫_𝕜 / e 1)
    from funext fun x ↦ by ring, integral_mul_const] at h
  have h₁ := ρ.apply_one_ne_zero_of_reproducing_kernel hstar hconv hρ hv hv₀
  field_simp at h
  exact mul_right_cancel₀ ((inner_self_ne_zero (𝕜 := 𝕜)).mpr hv₀) (h.trans (mul_comm _ _))

/-- The lower Lebesgue integral of the squared norm of a matrix coefficient between kernel-fixed
vectors is their squared inner product norm divided by the norm of the kernel at the identity. -/
theorem lintegral_enorm_sq_inner_of_reproducing_kernel
    (hstar : ∀ᵐ x ∂μ, e x⁻¹ = conj (e x))
    (hconv : ∀ g, ∀ᵐ z ∂μ, ∫ x, e x * e ((x * g)⁻¹ * z) ∂μ = (e g⁻¹ / e 1) * e z)
    {u v : H} (hρ : AEStronglyMeasurable (fun x ↦ ρ x v) μ)
    (hu : ∫ x, e x • ρ x u ∂μ = u) (hv : ∫ x, e x • ρ x v ∂μ = v) :
    (∫⁻ g, ‖⟪u, ρ g v⟫_𝕜‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (‖⟪u, v⟫_𝕜‖ ^ 2 / ‖e 1‖) := by
  have hcoeff := ρ.inner_apply_eq_of_reproducing_kernel hstar hconv hρ hu hv
  by_cases hv₀ : v = 0
  · simp [hv₀]
  have h₁ := ρ.apply_one_ne_zero_of_reproducing_kernel hstar hconv hρ hv hv₀
  have hnorm := ρ.integral_mul_inv_eq_of_reproducing_kernel hstar hconv hρ hv hv₀
  have hsq : (fun x ↦ e x * e x⁻¹) =ᵐ[μ] fun x ↦ ((‖e x‖ ^ 2 : ℝ) : 𝕜) :=
    hstar.mono fun x hx ↦ by dsimp only; rw [hx, RCLike.mul_conj, RCLike.ofReal_pow]
  have hint : Integrable (fun x ↦ ‖e x‖ ^ 2) μ := by simpa only [RCLike.ofReal_re] using
    (Integrable.of_integral_ne_zero (hnorm.trans_ne h₁) |>.congr hsq).re
  rw [integral_congr_ae hsq, integral_ofReal] at hnorm
  have hn : (∫ x, ‖e x‖ ^ 2 ∂μ) = ‖e 1‖ := by
    rw [← hnorm, RCLike.norm_ofReal, abs_of_nonneg (integral_nonneg fun x ↦ sq_nonneg ‖e x‖)]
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
    {u v : H} (hρ : AEStronglyMeasurable (fun x ↦ ρ x v) μ)
    (hu : ∫ x, e x • ρ x u ∂μ = u) (hv : ∫ x, e x • ρ x v ∂μ = v) :
    (∫ g, ‖⟪u, ρ g v⟫_𝕜‖ ^ 2 ∂μ) = ‖⟪u, v⟫_𝕜‖ ^ 2 / ‖e 1‖ := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    ((aestronglyMeasurable_const.inner hρ).norm.pow 2)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [ρ.lintegral_enorm_sq_inner_of_reproducing_kernel hstar hconv hρ hu hv,
    ENNReal.toReal_ofReal (by positivity)]

end MonoidHom
