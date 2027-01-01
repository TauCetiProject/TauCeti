/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.GroupTheory.SpecificGroups.Triangular
public import TauCeti.RepresentationTheory.MillerGroup
public import TauCeti.RepresentationTheory.Multiplier.Rep
import TauCeti.MeasureTheory.Measure.Real

/-!
# The representations `T_χ` of the triangular group

The triangular group `TauCeti.TriangularGroup` of the matrices
`[[1, a, b], [0, e^τ, d], [0, 0, 1]]` acts on `ℝ` by `g • x = e^{-τ}(x - a)`, so that
`g⁻¹ • x = e^τ x + a`. For `χ = (σ, ω) ∈ ℂ²` the function `e^{ωτ + σ(dx + b)}` is a multiplier
cocycle for this action (`TauCeti.isMultiplierCocycle_triangularCocycle`), and its multiplier
action is

  `(T_χ(g) f)(x) = e^{ωτ + σ(dx + b)} f(e^τ x + a)`

(Vilenkin–Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1, §5.1.2 (1),
pp. 208–209). These operators form a representation of the triangular group on all functions
`ℝ → ℂ` (`TauCeti.triangularAction_mul`).

Lebesgue measure is quasi-invariant under the action, with the constant densities `e^τ`
(`TauCeti.TriangularGroup.isQuasiInvariantWith_volume`). Hence, for `Re σ = 0`,
`∫ |T_χ(g) f|² = e^{(2 Re ω - 1)τ} ∫ |f|²` (`TauCeti.lintegral_enorm_triangularAction_sq`), and
`T_χ(g)` preserves `∫ |f|²` for every `g` and every measurable `f` exactly when `Re σ = 0` and
`Re ω = 1/2` (`TauCeti.lintegral_triangularAction_iff`, Vilenkin–Klimyk §5.1.2, p. 209). For
real `γ` and `ρ` the multiplier representation on `L²(ℝ)` at `σ = iγ`, `ω = 1/2 + iρ`
(`TauCeti.triangularRep`) therefore realizes the formula and is unitary
(`TauCeti.triangularRep_ae_eq`, `TauCeti.isUnitary_triangularRep`).

The real points of Miller's group `G(0, 1)` form the triangular group through
`(a, b, c, τ) ↦ (e^τ c, a, b, τ)` (`TauCeti.MillerGroup.millerToTriangular_mul`), and on the
real line Miller's representation `B(g) f (z) = e^{μ(bz + a) - ωτ} f(e^τ z + e^τ c)` is
`T_{(μ, -ω)}` (`TauCeti.MillerGroup.millerAction_eq_triangularAction`; Miller, *Lie Theory and
Special Functions*, §4-2 (4.17)–(4.19), pp. 85–86). So on real points and real `x`, Miller's
operators are the operators `T_{(μ, -ω)}` acting on all functions `ℝ → ℂ`.

## Main definitions

* `TauCeti.triangularCocycle σ ω`: the multiplier `e^{ωτ + σ(dx + b)}`.
* `TauCeti.triangularAction σ ω`: the operators `T_χ(g) f (x) = e^{ωτ + σ(dx + b)} f(e^τ x + a)`.
* `TauCeti.triangularRep γ ρ`: the representation on `L²(ℝ)` at `σ = iγ`, `ω = 1/2 + iρ`.
* `TauCeti.MillerGroup.millerToTriangular`: the real points `(a, b, c, τ) ↦ (e^τ c, a, b, τ)` of
  Miller's group in the triangular group.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §5.1.2.
* W. Miller, Jr., *Lie Theory and Special Functions*, Academic Press, 1968, §4-2.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped ENNReal

namespace TauCeti

/-! ### The cocycle and the operators -/

/-- The multiplier `e^{ωτ + σ(dx + b)}` of the representation `T_χ`, `χ = (σ, ω)`, of the
triangular group. -/
def triangularCocycle (σ ω : ℂ) (g : TriangularGroup) (x : ℝ) : ℂ :=
  exp (ω * g.τ + σ * (g.d * x + g.b))

/-- The defining formula of `triangularCocycle`. -/
theorem triangularCocycle_def (σ ω : ℂ) (g : TriangularGroup) (x : ℝ) :
    triangularCocycle σ ω g x = exp (ω * g.τ + σ * (g.d * x + g.b)) := by
  rw [triangularCocycle]

/-- The absolute value of the multiplier: `|e^{ωτ + σ(dx + b)}| = e^{Re ω τ + Re σ (dx + b)}`. -/
theorem norm_triangularCocycle (σ ω : ℂ) (g : TriangularGroup) (x : ℝ) :
    ‖triangularCocycle σ ω g x‖ = Real.exp (ω.re * g.τ + σ.re * (g.d * x + g.b)) := by
  rw [triangularCocycle_def, norm_exp]
  simp

/-- The squared extended norm of the multiplier:
`|e^{ωτ + σ(dx + b)}|² = e^{2(Re ω τ + Re σ (dx + b))}`. -/
theorem enorm_triangularCocycle_sq (σ ω : ℂ) (g : TriangularGroup) (x : ℝ) :
    ‖triangularCocycle σ ω g x‖ₑ ^ 2 =
      ENNReal.ofReal (Real.exp (2 * (ω.re * g.τ + σ.re * (g.d * x + g.b)))) := by
  rw [← ofReal_norm, norm_triangularCocycle, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
    ← Real.exp_natCast_mul]
  norm_num

/-- The operators `(T_χ(g) f)(x) = e^{ωτ + σ(dx + b)} f(e^τ x + a)` of the triangular group on
functions on the line. -/
def triangularAction (σ ω : ℂ) (g : TriangularGroup) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  triangularCocycle σ ω g x * f (Real.exp g.τ * x + g.a)

/-- The value of `T_χ(g) f` at a point. -/
@[simp]
theorem triangularAction_apply (σ ω : ℂ) (g : TriangularGroup) (f : ℝ → ℂ) (x : ℝ) :
    triangularAction σ ω g f x = triangularCocycle σ ω g x * f (Real.exp g.τ * x + g.a) := by
  rw [triangularAction]

/-- **Cocycle.** `e^{ωτ + σ(dx + b)}` is a multiplier cocycle for the action
`g • x = e^{-τ}(x - a)` of the triangular group on `ℝ`, for every `σ` and `ω`. -/
theorem isMultiplierCocycle_triangularCocycle (σ ω : ℂ) :
    IsMultiplierCocycle (triangularCocycle σ ω) := by
  refine .mk' (fun x ↦ by simp [triangularCocycle_def]) fun g h x ↦ ?_
  rw [triangularCocycle_def, triangularCocycle_def, triangularCocycle_def,
    TriangularGroup.inv_smul_def, ← exp_add]
  congr 1
  simp only [TriangularGroup.mul_b, TriangularGroup.mul_d, TriangularGroup.mul_τ]
  push_cast
  ring

/-- The multiplier action of `triangularCocycle σ ω` is `T_χ`. -/
theorem multiplierAction_triangularCocycle (σ ω : ℂ) :
    multiplierAction (triangularCocycle σ ω) = triangularAction σ ω := by
  ext g f x
  rw [multiplierAction_apply, triangularAction_apply, TriangularGroup.inv_smul_def]

/-- **Representation law**: `T_χ(gh) = T_χ(g) T_χ(h)` on all functions. -/
theorem triangularAction_mul (σ ω : ℂ) (g h : TriangularGroup) (f : ℝ → ℂ) :
    triangularAction σ ω (g * h) f = triangularAction σ ω g (triangularAction σ ω h f) := by
  simp only [← multiplierAction_triangularCocycle,
    (isMultiplierCocycle_triangularCocycle σ ω).multiplierAction_mul]

/-- The identity acts trivially: `T_χ(1) f = f`. -/
@[simp]
theorem triangularAction_one (σ ω : ℂ) (f : ℝ → ℂ) : triangularAction σ ω 1 f = f := by
  rw [← multiplierAction_triangularCocycle,
    (isMultiplierCocycle_triangularCocycle σ ω).multiplierAction_one]

/-! ### Lebesgue measure under the triangular group -/

namespace TriangularGroup

/-- The maps `x ↦ e^{-τ}(x - a)` of the action of the triangular group are measurable. -/
instance : MeasurableConstSMul TriangularGroup ℝ :=
  ⟨fun g ↦ by simp_rw [smul_def]; fun_prop⟩

/-- The image of Lebesgue measure under `x ↦ g • x = e^{-τ}(x - a)` is `e^τ` times Lebesgue
measure. -/
theorem map_smul_volume (g : TriangularGroup) :
    (volume : Measure ℝ).map (g • ·) = ENNReal.ofReal (Real.exp g.τ) • volume := by
  have h : (fun x : ℝ ↦ g • x) = fun x ↦ Real.exp (-g.τ) * x + -(Real.exp (-g.τ) * g.a) := by
    funext x
    rw [smul_def]
    ring
  rw [h, map_volume_mul_add (Real.exp_pos _).ne', ← Real.exp_neg, neg_neg,
    abs_of_pos (Real.exp_pos _)]

/-- Lebesgue measure on `ℝ` is quasi-invariant under the triangular group, with the constant
densities `e^τ`. -/
theorem isQuasiInvariantWith_volume :
    (volume : Measure ℝ).IsQuasiInvariantWith
      fun (g : TriangularGroup) (_ : ℝ) ↦ ENNReal.ofReal (Real.exp g.τ) :=
  Measure.isQuasiInvariantWith_iff.2 fun g ↦ by rw [map_smul_volume, withDensity_const]

/-- **Change of variables** along the action of the triangular group:
`∫ F(e^τ x + a) dx = e^{-τ} ∫ F(x) dx` for every `F : ℝ → ℝ≥0∞`. -/
theorem lintegral_comp_inv_smul (g : TriangularGroup) (F : ℝ → ℝ≥0∞) :
    ∫⁻ x, F (Real.exp g.τ * x + g.a) = ENNReal.ofReal (Real.exp (-g.τ)) * ∫⁻ x, F x := by
  have h := lintegral_map_equiv F (MeasurableEquiv.smul g⁻¹ : ℝ ≃ᵐ ℝ) (μ := volume)
  simp only [MeasurableEquiv.smul_apply] at h
  rw [map_smul_volume, inv_τ, lintegral_smul_measure, smul_eq_mul] at h
  simp_rw [← inv_smul_def]
  exact h.symm

end TriangularGroup

/-! ### Unitarity -/

/-- For `Re σ = 0` the operator `T_χ(g)` multiplies `∫ |f|²` by `e^{(2 Re ω - 1)τ}`. -/
theorem lintegral_enorm_triangularAction_sq {σ : ℂ} (hσ : σ.re = 0) (ω : ℂ) (g : TriangularGroup)
    (f : ℝ → ℂ) :
    ∫⁻ x, ‖triangularAction σ ω g f x‖ₑ ^ 2 =
      ENNReal.ofReal (Real.exp ((2 * ω.re - 1) * g.τ)) * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have hc (x : ℝ) :
      ‖triangularCocycle σ ω g x‖ₑ ^ 2 = ENNReal.ofReal (Real.exp (2 * ω.re * g.τ)) := by
    rw [enorm_triangularCocycle_sq, hσ, zero_mul, add_zero, mul_assoc]
  simp only [triangularAction_apply, eNorm_mul, mul_pow, hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    TriangularGroup.lintegral_comp_inv_smul g (fun y ↦ ‖f y‖ₑ ^ 2), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  ring_nf

/-- **Unitarity range.** `T_χ(g)` preserves `∫ |f|²` for every `g` and every measurable `f`
exactly when `Re σ = 0` and `Re ω = 1/2`. -/
theorem lintegral_triangularAction_iff (σ ω : ℂ) :
    (∀ (g : TriangularGroup) (f : ℝ → ℂ), Measurable f →
      ∫⁻ x, ‖triangularAction σ ω g f x‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2) ↔
      σ.re = 0 ∧ ω.re = 1 / 2 := by
  refine ⟨fun h ↦ ?_, fun ⟨hσ, hω⟩ g f _ ↦ ?_⟩
  · -- test against the indicator of `[0, 1]`, whose `∫ |f|²` is `1`
    set f : ℝ → ℂ := (Set.Icc (0 : ℝ) 1).indicator 1
    have hfm : Measurable f := measurable_one.indicator measurableSet_Icc
    have hf : ∫⁻ x, ‖f x‖ₑ ^ 2 = 1 := by
      have : (fun x ↦ ‖f x‖ₑ ^ 2) = (Set.Icc (0 : ℝ) 1).indicator 1 := by
        funext x
        by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [f, hx]
      rw [this, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one]
    -- the central element `z(1)` acts by the scalar `e^σ`, of absolute value `e^{Re σ}`
    have hz := h (TriangularGroup.centralElement 1) f hfm
    have hcz (x : ℝ) : ‖triangularCocycle σ ω (TriangularGroup.centralElement 1) x‖ₑ ^ 2 =
        ENNReal.ofReal (Real.exp (2 * σ.re)) := by
      simp [enorm_triangularCocycle_sq]
    simp only [triangularAction_apply, eNorm_mul, mul_pow, hcz, TriangularGroup.centralElement_τ,
      TriangularGroup.centralElement_a, Real.exp_zero, one_mul, add_zero] at hz
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hf, mul_one,
      ENNReal.ofReal_eq_one, Real.exp_eq_one_iff] at hz
    have hσ : σ.re = 0 := by linarith
    -- the dilation `ε(1)` multiplies `∫ |f|²` by `e^{2 Re ω - 1}`
    have hε := h (TriangularGroup.dilation 1) f hfm
    rw [lintegral_enorm_triangularAction_sq hσ, hf, mul_one, ENNReal.ofReal_eq_one,
      Real.exp_eq_one_iff, TriangularGroup.dilation_τ, mul_one] at hε
    exact ⟨hσ, by linarith⟩
  · rw [lintegral_enorm_triangularAction_sq hσ, hω]
    norm_num

/-- The unitary representation `T_χ` of the triangular group on `L²(ℝ)` at `σ = iγ`,
`ω = 1/2 + iρ`, for real `γ` and `ρ`: the multiplier representation of `triangularCocycle`
(`TauCeti.triangularRep_ae_eq`, `TauCeti.isUnitary_triangularRep`). -/
def triangularRep (γ ρ : ℝ) : ContRepresentation ℂ TriangularGroup (Lp ℂ 2 (volume : Measure ℝ)) :=
  multiplierRep volume (triangularCocycle (γ * I) (1 / 2 + ρ * I))

/-- The multiplier representation `triangularRep γ ρ` realizes the formula and is unitary. -/
private theorem triangularRep_ae_eq_and_isUnitary (γ ρ : ℝ) :
    (∀ g f, (triangularRep γ ρ g f : ℝ → ℂ) =ᵐ[volume]
      triangularAction (γ * I) (1 / 2 + ρ * I) g f) ∧ (triangularRep γ ρ).IsUnitary := by
  have hu (g : TriangularGroup) (x : ℝ) :
      ‖triangularCocycle (γ * I) (1 / 2 + ρ * I) g x‖ₑ ^ 2 = ENNReal.ofReal (Real.exp g.τ) := by
    simp [enorm_triangularCocycle_sq]
  have h := multiplierRep_spec (isMultiplierCocycle_triangularCocycle (γ * I) (1 / 2 + ρ * I))
    (fun g ↦ by unfold triangularCocycle; fun_prop) TriangularGroup.isQuasiInvariantWith_volume
    fun g ↦ ae_of_all _ (hu g)
  rwa [multiplierAction_triangularCocycle] at h

/-- `triangularRep γ ρ g` acts on `L²(ℝ)` by `(T_χ(g) f)(x) = e^{ωτ + σ(dx + b)} f(e^τ x + a)`,
`σ = iγ`, `ω = 1/2 + iρ`, almost everywhere. -/
theorem triangularRep_ae_eq (γ ρ : ℝ) (g : TriangularGroup) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (triangularRep γ ρ g f : ℝ → ℂ) =ᵐ[volume] triangularAction (γ * I) (1 / 2 + ρ * I) g f :=
  (triangularRep_ae_eq_and_isUnitary γ ρ).1 g f

/-- The representation `triangularRep γ ρ` of the triangular group on `L²(ℝ)` is unitary. -/
theorem isUnitary_triangularRep (γ ρ : ℝ) : (triangularRep γ ρ).IsUnitary :=
  (triangularRep_ae_eq_and_isUnitary γ ρ).2

/-- **Central character**: the central element `(0, b, 0, 0)` acts in `triangularRep γ ρ` by the
scalar `e^{iγb}`. -/
@[simp]
theorem triangularRep_centralElement (γ ρ b : ℝ) :
    triangularRep γ ρ (TriangularGroup.centralElement b) = exp (γ * I * b) • 1 := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [triangularRep_ae_eq γ ρ (TriangularGroup.centralElement b) f,
    Lp.coeFn_smul (exp (γ * I * b)) f] with t h₁ h₂
  rw [h₁, smul_apply, one_apply_eq_self, h₂]
  simp [triangularCocycle_def]

/-- The parameter `ρ` enters `triangularRep γ ρ` only through the factor `e^{iρτ}`. -/
theorem triangularRep_eq_smul_triangularRep (γ ρ ρ' : ℝ) (g : TriangularGroup) :
    triangularRep γ ρ' g = exp ((ρ' - ρ) * I * g.τ) • triangularRep γ ρ g := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [triangularRep_ae_eq γ ρ' g f, triangularRep_ae_eq γ ρ g f,
    Lp.coeFn_smul (exp ((ρ' - ρ) * I * g.τ)) (triangularRep γ ρ g f)] with t h₁ h₂ h₃
  simp only [h₁, smul_apply, h₃, Pi.smul_apply, h₂, triangularAction_apply,
    triangularCocycle_def, smul_eq_mul]
  rw [← mul_assoc, ← exp_add]
  exact congrArg (· * _) (congrArg cexp (by ring))

/-! ### Real points of Miller's group -/

namespace MillerGroup

/-- The real points of Miller's group `G(0, 1)` in the triangular group:
`(a, b, c, τ) ↦ (e^τ c, a, b, τ)`. -/
def millerToTriangular (a b c τ : ℝ) : TriangularGroup :=
  ⟨Real.exp τ * c, a, b, τ⟩

/-- The coordinates of `millerToTriangular a b c τ`. -/
@[simp]
theorem millerToTriangular_apply (a b c τ : ℝ) :
    millerToTriangular a b c τ = ⟨Real.exp τ * c, a, b, τ⟩ := by
  rw [millerToTriangular]

/-- On real coordinates `millerToTriangular` turns Miller's law
`(a, b, c, τ) (a', b', c', τ') = (a + a' + e^τ c b', b + e^τ b', c + e^{-τ} c', τ + τ')` into the
law of the triangular group. -/
theorem millerToTriangular_mul (a b c τ a' b' c' τ' : ℝ) :
    millerToTriangular (a + a' + Real.exp τ * c * b') (b + Real.exp τ * b')
        (c + Real.exp (-τ) * c') (τ + τ') =
      millerToTriangular a b c τ * millerToTriangular a' b' c' τ' := by
  have h : Real.exp τ * Real.exp (-τ) = 1 := by rw [← Real.exp_add]; simp
  ext
  · simp only [millerToTriangular_apply, TriangularGroup.mul_a, Real.exp_add]
    linear_combination Real.exp τ' * c' * h
  all_goals simp

/-- **Real points**: on real coordinates and on the real line, Miller's representation
`B(g) f (z) = e^{μ(bz + a) - ωτ} f(e^τ z + e^τ c)` is the representation `T_{(μ, -ω)}` of the
triangular group at `millerToTriangular a b c τ`. -/
theorem millerAction_eq_triangularAction (μ ω : ℂ) (a b c τ : ℝ) (f : ℂ → ℂ) (x : ℝ) :
    millerAction μ ω ⟨a, b, c, τ⟩ f x =
      triangularAction μ (-ω) (millerToTriangular a b c τ) (fun y ↦ f y) x := by
  rw [millerAction_def, triangularAction_apply, triangularCocycle_def, millerToTriangular_apply]
  push_cast
  ring_nf

end MillerGroup

end TauCeti
