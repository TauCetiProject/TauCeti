/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FormalGroup.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# First-order associativity perturbation of a formal group law

Let `F(X, Y)` be a formal group law over a commutative ring `A`, and let `Δ(X, Y)` be a power
series whose coefficients lie in a square-zero ideal `I ≤ A` (`I * I = ⊥`). Writing `S = F + Δ`,
`FormalGroup.assocDefect_add_eq` expands the associativity defect `S(S(X, Y), Z) - S(X, S(Y, Z))`
to first order in `Δ` and the partial derivatives of `F`.

## Main results

* `FormalGroup.assocDefect_add_eq`: first-order expansion of the associativity defect of `F + Δ`
  when `Δ` has coefficients in a square-zero ideal.
-/

public section

noncomputable section

open MvPowerSeries

namespace FormalGroup

variable {A : Type*} [CommRing A]

/-- First-order expansion of `(F + Δ)((F + Δ)(X₀, X₁), X₂) - (F + Δ)(X₀, (F + Δ)(X₁, X₂))` when `Δ`
has coefficients in a square-zero ideal `I`. -/
theorem assocDefect_add_eq {I : Ideal A} (hI : I * I = ⊥) (F : FormalGroup A)
    (Δ : MvPowerSeries (Fin 2) A) (hΔI : ∀ d, coeff d Δ ∈ I) :
    let S := F.toPowerSeries + Δ
    let F₀₁ := F.toPowerSeries.subst ![(X 0 : MvPowerSeries (Fin 3) A), X 1]
    let F₁₂ := F.toPowerSeries.subst ![(X 1 : MvPowerSeries (Fin 3) A), X 2]
    S.subst ![S.subst ![X 0, X 1], X 2] - S.subst ![X 0, S.subst ![X 1, X 2]] =
      Δ.subst ![X 0, X 1] * (pderiv 0 F.toPowerSeries).subst ![F₀₁, X 2] + Δ.subst ![F₀₁, X 2] -
        Δ.subst ![X 0, F₁₂] -
        Δ.subst ![X 1, X 2] * (pderiv 1 F.toPowerSeries).subst ![X 0, F₁₂] := by
  intro S F₀₁ F₁₂
  have haL : HasSubst ![F₀₁, X 2] := .cons_subst_zero_left 0 1 2 F.zero_constantCoeff
  have haR : HasSubst ![X 0, F₁₂] := .cons_subst_zero_right 0 1 2 F.zero_constantCoeff
  set δL : Fin 2 → MvPowerSeries (Fin 3) A := ![Δ.subst ![X 0, X 1], 0]
  set δR : Fin 2 → MvPowerSeries (Fin 3) A := ![0, Δ.subst ![X 1, X 2]]
  have hδLI : ∀ s d, coeff d (δL s) ∈ I
    | 0, d => coeff_subst_mem_of_coeff_mem .X_X hΔI d
    | 1, _ => by simp [δL]
  have hδRI : ∀ s d, coeff d (δR s) ∈ I
    | 0, _ => by simp [δR]
    | 1, d => coeff_subst_mem_of_coeff_mem .X_X hΔI d
  have heqL : (![S.subst ![X 0, X 1], X 2] : Fin 2 → MvPowerSeries (Fin 3) A) =
      ![F₀₁, X 2] + δL := by
    dsimp only [S, F₀₁, δL]; rw [subst_add .X_X, Matrix.vec2_add, _root_.add_zero]
  have heqR : (![X 0, S.subst ![X 1, X 2]] : Fin 2 → MvPowerSeries (Fin 3) A) =
      ![X 0, F₁₂] + δR := by
    dsimp only [S, F₁₂, δR]; rw [subst_add .X_X, Matrix.vec2_add, _root_.add_zero]
  rw [heqL, heqR,
    subst_add_add_of_coeff_mem hI haL hδLI F.toPowerSeries hΔI,
    subst_add_add_of_coeff_mem hI haR hδRI F.toPowerSeries hΔI,
    Fin.sum_univ_two, Fin.sum_univ_two, ← F.assoc]
  simp only [δL, δR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_mul, _root_.add_zero]
  ring

end FormalGroup
