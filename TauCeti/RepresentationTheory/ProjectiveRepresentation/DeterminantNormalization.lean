/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Basic
public import Mathlib.LinearAlgebra.Determinant
import TauCeti.LinearAlgebra.Determinant.Idempotent
import Mathlib.Tactic.LinearCombination

/-!
# Linearizing a projective representation by a determinant identity

Let `ρ` be a projective representation of a monoid `G` on a finite-dimensional space `E`, with
factor set `α`, and let `e` be an idempotent commuting with every `ρ g` whose rank `r` satisfies
`dim E + 1 = 2 r`. Write `D(T) = det (e * T + 1 - e)` for the determinant of `T` on the range of
`e`. Taking determinants in `ρ g₁ ρ g₂ = α(g₁, g₂) ρ (g₁ g₂)` on `E` and on the range of `e` gives
`κ(g₁) κ(g₂) = α(g₁, g₂)⁻¹ κ(g₁ g₂)` for `κ(g) = det (ρ g) / D(ρ g) ^ 2`, because the exponents
`dim E` and `2 r` differ by one. So `g ↦ κ(g) ρ g` is a homomorphism, and it satisfies
`det W(g) = D(W g) ^ 2` (`TauCeti.IsProjectiveRep.exists_monoidHom_det_eq_sq`).

This identity determines the scalar correction: a nonzero multiple `c • T` satisfies it only for
`c = det T / D(T) ^ 2` (`LinearMap.eq_det_div_of_det_smul_eq_sq`). The construction is the
normalization of the finite Weil representation by the determinant on the even functions, where
`dim E = q ^ n` and `r = (q ^ n + 1) / 2`. It needs no perfectness of `G`, which fails for
`Sp₂(𝔽₃)`.

## References

* M. Neuhauser, *An explicit construction of the metaplectic representation over a finite field*,
  J. Lie Theory 12 (2002), 15–30, Theorem 4.3.
-/

public section

open LinearMap Module

namespace TauCeti.IsProjectiveRep

variable {K G E : Type*} [Field K] [Monoid G] [AddCommGroup E] [Module K E]
  {ρ : G → E ≃ₗ[K] E} {α : G → G → Kˣ} {e : Module.End K E}

/-- The scalar computation behind `TauCeti.IsProjectiveRep.exists_monoidHom_det_eq_sq`: if
`κᵢ Dᵢ ^ 2` multiply up to `a ^ N` and the squares of the `Dᵢ` multiply up to `a ^ N * a`, then
the `κᵢ` multiply up to `a⁻¹`. -/
private theorem mul_mul_inv_mul_eq_one_aux {κ₁ κ₂ κ₁₂ D₁ D₂ D₁₂ a : K} {N : ℕ}
    (hdet : κ₁ * D₁ ^ 2 * (κ₂ * D₂ ^ 2) = a ^ N * (κ₁₂ * D₁₂ ^ 2))
    (hsq : (D₁ * D₂) ^ 2 = a ^ N * a * D₁₂ ^ 2) (ha : a ≠ 0) (hD₁₂ : D₁₂ ≠ 0)
    (hκ₁₂ : κ₁₂ ≠ 0) : κ₁ * κ₂ * κ₁₂⁻¹ * a = 1 := by
  have key : a ^ N * D₁₂ ^ 2 * (κ₁ * κ₂ * a) = a ^ N * D₁₂ ^ 2 * κ₁₂ := by
    linear_combination hdet - κ₁ * κ₂ * hsq
  rw [mul_right_comm (κ₁ * κ₂), mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ ha)
    (pow_ne_zero _ hD₁₂)) key, mul_inv_cancel₀ hκ₁₂]

/-- **Linearization by the parity determinant.** Let `e` be an idempotent commuting with a
projective representation `ρ`, with `dim E + 1 = 2 dim (range e)`. Then rescaling each `ρ g` by
`det (ρ g) / det (e * ρ g + 1 - e) ^ 2` gives a homomorphism `W` with
`det W(g) = det (e * W(g) + 1 - e) ^ 2` for all `g`. -/
theorem exists_monoidHom_det_eq_sq (h : IsProjectiveRep ρ α) (he : IsIdempotentElem e)
    (hρ : ∀ g, Commute e (ρ g : Module.End K E))
    (hdim : finrank K E + 1 = 2 * finrank K (range e)) :
    ∃ W : G →* (E ≃ₗ[K] E), (∀ g x, W g x = ((ρ g : Module.End K E).det /
        (e * (ρ g : Module.End K E) + 1 - e).det ^ 2) • ρ g x) ∧
      ∀ g, (W g : Module.End K E).det = (e * (W g : Module.End K E) + 1 - e).det ^ 2 := by
  have : FiniteDimensional K E := Module.finite_of_finrank_pos (by omega)
  -- `D g` is the determinant of `ρ g` on the range of `e`, and `κ g` the correcting scalar.
  let D (g : G) : Kˣ := (isUnit_det_mul_add_one_sub he
    ((Module.End.isUnit_iff _).2 (ρ g).bijective) (hρ g)).unit
  have hD (g : G) : (D g : K) = (e * (ρ g : Module.End K E) + 1 - e).det := IsUnit.unit_spec _
  let κ (g : G) : Kˣ := LinearEquiv.det (ρ g) * (D g)⁻¹ ^ 2
  have hκ' (g : G) : (κ g : K) =
      (ρ g : Module.End K E).det / (e * (ρ g : Module.End K E) + 1 - e).det ^ 2 := by
    simp [κ, hD, div_eq_mul_inv]
  have hκ (g : G) : (κ g : K) * (D g : K) ^ 2 = (ρ g : Module.End K E).det := by
    simp [κ]
  -- `ρ 1 = 1` has determinant `1` on `E` and on the range of `e`, so `κ 1 = 1`.
  have hκ1 : κ 1 = 1 := by
    have hD1 : D 1 = 1 := Units.ext <| by
      rw [hD, h.map_one, LinearEquiv.coe_toLinearMap_one, ← Module.End.one_eq_id, mul_one,
        add_sub_cancel_left]
      simp
    simp [κ, hD1, h.map_one]
  -- The rescaled family has trivial factor set.
  have hα : (fun g₁ g₂ ↦ κ g₁ * κ g₂ * (κ (g₁ * g₂))⁻¹ * α g₁ g₂) = 1 := by
    funext g₁ g₂
    ext
    have hmul := h.toLinearMap_mul g₁ g₂
    have hdet : (ρ g₁ : Module.End K E).det * (ρ g₂ : Module.End K E).det =
        (α g₁ g₂ : K) ^ finrank K E * (ρ (g₁ * g₂) : Module.End K E).det := by
      rw [← map_mul, hmul, det_smul]
    have hDsq : ((D g₁ : K) * D g₂) ^ 2 =
        (α g₁ g₂ : K) ^ finrank K E * α g₁ g₂ * (D (g₁ * g₂) : K) ^ 2 := by
      rw [hD, hD, hD, ← det_mul_mul_add_one_sub he (hρ g₁), hmul,
        det_mul_smul_add_one_sub_sq he hdim]
    rw [← hκ, ← hκ, ← hκ] at hdet
    simpa using mul_mul_inv_mul_eq_one_aux hdet hDsq (α g₁ g₂).ne_zero
      (D (g₁ * g₂)).ne_zero (κ (g₁ * g₂)).ne_zero
  have h' := h.rescale κ hκ1
  rw [hα] at h'
  have hWx (g : G) (x : E) : h'.toMonoidHom g x = (κ g : K) • ρ g x := by
    simp [coe_toMonoidHom]
  refine ⟨h'.toMonoidHom, fun g x ↦ by rw [hWx, hκ'], fun g ↦ ?_⟩
  -- On `W g = κ g • ρ g` the determinant scales by `κ g ^ dim E` and the square of the
  -- determinant on the range of `e` by `κ g ^ dim E * κ g`.
  have hW : (h'.toMonoidHom g : Module.End K E) = (κ g : K) • (ρ g : Module.End K E) :=
    LinearMap.ext (hWx g)
  rw [hW, det_smul, det_mul_smul_add_one_sub_sq he hdim, ← hκ g, ← hD]
  ring

end TauCeti.IsProjectiveRep
