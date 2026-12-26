/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Unimodular
public import TauCeti.RepresentationTheory.Continuous.Transport
public import TauCeti.RepresentationTheory.Multiplier.Rep

/-!
# Cohomologous multipliers

Let a group `G` act on `X`, let `α : G → X → R` be a multiplier and let `β : X → R` vanish nowhere.
The multiplier

`α'(g, x) = β(x) α(g, x) / β(g⁻¹ • x)`

differs from `α` by the coboundary of `β`. Multiplication by `β` intertwines the multiplier actions
`(T(g) f)(x) = α(g, x) f(g⁻¹ • x)` of `α` and of `α'`, and `α'` is a multiplier cocycle when `α` is
(Vilenkin–Klimyk, Vol. 1, §2.2.5 (1), p. 87). When `|β| = 1`, the two multipliers have the same
modulus and multiplication by `β` is an isometric linear equivalence of `L²(μ)` (a unitary
operator when `𝕜` is `RCLike`); if moreover the translations
pull `μ`-null sets back to `μ`-null sets, it carries the multiplier representation
`TauCeti.multiplierRep μ α` to `TauCeti.multiplierRep μ α'`. The last statement needs no condition
on `α`: if no representation on `L²(μ)` realizes `α`, then none realizes `α'`, and both
representations are trivial by convention.

## Main definitions

* `TauCeti.coboundaryTwist β α`: the multiplier `β(x) α(g, x) / β(g⁻¹ • x)`.

## Main results

* `TauCeti.mul_multiplierAction_eq_multiplierAction_coboundaryTwist`: multiplication by `β`
  intertwines `TauCeti.multiplierAction α` with the action of the twist.
* `TauCeti.IsMultiplierCocycle.coboundaryTwist`: the twist of a multiplier cocycle is a multiplier
  cocycle.
* `TauCeti.norm_coboundaryTwist`: the twist by a unimodular `β` has the modulus of `α`.
* `TauCeti.multiplierRep_coboundaryTwist`: for unimodular `β`, multiplication by `β` is an
  isometric linear equivalence between the multiplier representations on `L²(μ)` (a unitary
  equivalence when `𝕜` is `RCLike`).

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §2.2.5 (1), p. 87.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {G X R : Type*} [Group G] [MulAction G X]

/-- The multiplier `β(x) α(g, x) / β(g⁻¹ • x)`, which differs from `α` by the coboundary of `β`. -/
def coboundaryTwist [Mul R] [Div R] (β : X → R) (α : G → X → R) (g : G) (x : X) : R :=
  β x * α g x / β (g⁻¹ • x)

/-- The value of the twisted multiplier. -/
@[simp]
theorem coboundaryTwist_apply [Mul R] [Div R] (β : X → R) (α : G → X → R) (g : G) (x : X) :
    coboundaryTwist β α g x = β x * α g x / β (g⁻¹ • x) :=
  (rfl)

/-- Twisting by the constant function `1` changes nothing. -/
@[simp]
theorem coboundaryTwist_one_left [DivInvOneMonoid R] (α : G → X → R) :
    coboundaryTwist 1 α = α := by
  funext g x
  simp

/-- Twisting by `γ` and then by `β` is twisting by `β γ`. -/
@[simp]
theorem coboundaryTwist_coboundaryTwist [DivisionMonoid R] (β γ : X → R) (α : G → X → R) :
    coboundaryTwist β (coboundaryTwist γ α) = coboundaryTwist (β * γ) α := by
  funext g x
  simp only [coboundaryTwist_apply, Pi.mul_apply, div_eq_mul_inv, mul_inv_rev, mul_assoc]

section GroupWithZero

variable [GroupWithZero R] {β : X → R} {α : G → X → R}

/-- **Cohomologous multipliers.** Multiplication by `β` intertwines the multiplier action of `α`
with that of its twist by `β`, at every point `x` with `β(g⁻¹ • x) ≠ 0`. -/
theorem mul_multiplierAction_eq_multiplierAction_coboundaryTwist {g : G} {x : X}
    (hβ : β (g⁻¹ • x) ≠ 0) (f : X → R) :
    β x * multiplierAction α g f x =
      multiplierAction (coboundaryTwist β α) g (fun y ↦ β y * f y) x := by
  simp only [multiplierAction_apply, coboundaryTwist_apply]
  rw [← mul_assoc (_ / _), div_mul_cancel₀ _ hβ, mul_assoc]

/-- The twist of a multiplier cocycle by a nowhere-vanishing function is a multiplier cocycle. -/
theorem IsMultiplierCocycle.coboundaryTwist (hα : IsMultiplierCocycle α) (hβ : ∀ x, β x ≠ 0) :
    IsMultiplierCocycle (coboundaryTwist β α) := by
  refine .mk' (fun x ↦ ?_) fun g h x ↦ ?_
  · simp [hα.apply_one, hβ]
  · simp only [coboundaryTwist_apply, hα.apply_mul, mul_inv_rev, mul_smul]
    rw [← mul_div_assoc, ← mul_assoc (_ / _), div_mul_cancel₀ _ (hβ _), mul_assoc]

end GroupWithZero

/-- The twist of `α` by a function of constant modulus `1` has the modulus of `α`. -/
theorem norm_coboundaryTwist [NormedDivisionRing R] {β : X → R} (hβ : ∀ x, ‖β x‖ = 1)
    (α : G → X → R) (g : G) (x : X) : ‖coboundaryTwist β α g x‖ = ‖α g x‖ := by
  simp [hβ]

section L2

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace X] {μ : Measure X} {α α' : G → X → 𝕜}
  {β : X → 𝕜}

/-- If `β(x) α(g, x) = α'(g, x) β(g⁻¹ • x)` almost everywhere, then multiplication by `β` carries a
representation realizing `α` to one realizing `α'`. -/
private theorem congr_mulUnimodularₗᵢ_ae_eq (hβm : AEStronglyMeasurable β μ)
    (hβ : ∀ᵐ x ∂μ, ‖β x‖ = 1) (hquasi : ∀ g : G, Tendsto (fun x : X ↦ g • x) (ae μ) (ae μ))
    (hαα' : ∀ g, ∀ᵐ x ∂μ, β x * α g x = α' g x * β (g⁻¹ • x))
    {U : ContRepresentation 𝕜 G (Lp 𝕜 2 μ)}
    (hU : ∀ g f, (U g f : X → 𝕜) =ᵐ[μ] multiplierAction α g f) (g : G) (f : Lp 𝕜 2 μ) :
    (ContinuousLinearEquiv.congr
      (Lp.mulUnimodularₗᵢ 𝕜 2 β hβm hβ).toContinuousLinearEquiv U g f : X → 𝕜) =ᵐ[μ]
        multiplierAction α' g f := by
  set e := Lp.mulUnimodularₗᵢ 𝕜 2 β hβm hβ
  filter_upwards [Lp.coeFn_mulUnimodularₗᵢ hβm hβ (U g (e.symm f)), hU g (e.symm f), hαα' g,
    (hquasi g⁻¹).eventually (Lp.coeFn_mulUnimodularₗᵢ_symm hβm hβ f),
    (hquasi g⁻¹).eventually (ae_ne_zero_of_ae_norm_eq_one hβ)] with x h₁ h₂ h₃ h₄ hx
  rw [ContinuousLinearEquiv.congr_apply]
  refine h₁.trans ?_
  rw [h₂, multiplierAction_apply, multiplierAction_apply, h₄, smul_eq_mul, smul_eq_mul]
  field_simp
  linear_combination f (g⁻¹ • x) * h₃

/-- **Isometric equivalence of cohomologous multiplier representations.** Let the translations pull
`μ`-null sets back to `μ`-null sets, and let `β` be a.e. strongly measurable with `|β| = 1` almost
everywhere. Multiplication by `β` on `L²(μ)` carries `multiplierRep μ α` to the multiplier
representation of the twist of `α` by `β`. -/
theorem multiplierRep_coboundaryTwist (hβm : AEStronglyMeasurable β μ) (hβ : ∀ᵐ x ∂μ, ‖β x‖ = 1)
    (hquasi : ∀ g : G, Tendsto (fun x : X ↦ g • x) (ae μ) (ae μ)) (α : G → X → 𝕜) :
    multiplierRep μ (coboundaryTwist β α) = ContinuousLinearEquiv.congr
      (Lp.mulUnimodularₗᵢ 𝕜 2 β hβm hβ).toContinuousLinearEquiv (multiplierRep μ α) := by
  have hne (g : G) : ∀ᵐ x ∂μ, β x ≠ 0 ∧ β (g⁻¹ • x) ≠ 0 :=
    (ae_ne_zero_of_ae_norm_eq_one hβ).and
      ((hquasi g⁻¹).eventually (ae_ne_zero_of_ae_norm_eq_one hβ))
  by_cases h : ∃ U : ContRepresentation 𝕜 G (Lp 𝕜 2 μ),
      ∀ g f, (U g f : X → 𝕜) =ᵐ[μ] multiplierAction α g f
  · obtain ⟨U, hU⟩ := h
    rw [multiplierRep_eq hU]
    refine multiplierRep_eq (congr_mulUnimodularₗᵢ_ae_eq hβm hβ hquasi (fun g ↦ ?_) hU)
    filter_upwards [hne g] with x hx
    rw [coboundaryTwist_apply, div_mul_cancel₀ _ hx.2]
  · -- the inverse of multiplication by `β` would carry a realization of the twist to one of `α`
    have h' : ¬∃ U : ContRepresentation 𝕜 G (Lp 𝕜 2 μ),
        ∀ g f, (U g f : X → 𝕜) =ᵐ[μ] multiplierAction (coboundaryTwist β α) g f := by
      rintro ⟨V, hV⟩
      refine h ⟨ContinuousLinearEquiv.congr
        (Lp.mulUnimodularₗᵢ 𝕜 2 β hβm hβ).symm.toContinuousLinearEquiv V, ?_⟩
      rw [Lp.mulUnimodularₗᵢ_symm]
      refine congr_mulUnimodularₗᵢ_ae_eq _ _ hquasi (fun g ↦ ?_) hV
      filter_upwards [hne g] with x hx
      rw [coboundaryTwist_apply, Pi.inv_apply, Pi.inv_apply]
      field_simp [hx.1, hx.2]
    rw [multiplierRep_of_not_exists h, multiplierRep_of_not_exists h']
    refine DFunLike.ext _ _ fun g ↦ ContinuousLinearMap.ext fun f ↦ ?_
    rw [ContinuousLinearEquiv.congr_apply]
    exact ((Lp.mulUnimodularₗᵢ 𝕜 2 β hβm hβ).apply_symm_apply f).symm

end L2

end TauCeti
