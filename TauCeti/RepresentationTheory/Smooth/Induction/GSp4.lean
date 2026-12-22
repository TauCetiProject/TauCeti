/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.NumberTheory.Padics.UnitsCharacter

/-!
# Unramified principal series of `GSp₄(ℚ_p)` with given Hecke parameters

Let `α`, `β`, `γ` and `δ` be nonzero complex numbers with `α δ = β γ`. The unramified principal
series of `GSp₄(ℚ_p)` with these Hecke parameters is the normalized induction of the unramified
character
```
diag(t₀, t₁, s / t₁, s / t₀) ↦ (β / δ) ^ v(t₀) * (γ / δ) ^ v(t₁) * (p ^ (-3/2) * δ) ^ v(s)
```
of the Borel subgroup. The product of this character with the square root `|t₀² t₁ s ^ (-3/2)|` of
the modulus character is
```
diag(t₀, t₁, s / t₁, s / t₀) ↦ (p⁻² β) ^ v(t₀) * (p⁻¹ γ / δ) ^ v(t₁) * δ ^ v(s / t₀),
```
so the principal series is the unnormalized smooth induction of the latter character.

This file defines the latter character, as a character of the diagonal torus.

## Main definitions

* `TauCeti.GSp.heckeParameterCharacter`: the character of the diagonal torus whose unnormalized
  smooth induction is the principal series with given Hecke parameters.

## Main results

* `TauCeti.GSp.heckeParameterCharacter_unitsMap`: the character is unramified.

## References

* V. Pilloni, *Higher coherent cohomology and `p`-adic modular forms of singular weights*, Duke
  Math. J. 169 (2020), no. 9, 1647–1807, §5.1.
-/

public section

namespace TauCeti

namespace GSp

variable {p : ℕ} [Fact p.Prime]

/-- The unramified character of the diagonal torus of `GSp₄(ℚ_p)` whose unnormalized smooth
induction is the principal series with Hecke parameters `β γ / δ`, `β`, `γ` and `δ`. -/
noncomputable def heckeParameterCharacter (β γ δ : ℂˣ) : (Fin 2 ⊕ Fin 2 → ℚ_[p]ˣ) →* ℂˣ :=
  letI q : ℂˣ := Units.mk0 (p : ℂ) (NeZero.ne _)
  unramifiedTorusCharacter ℚ_[p] (Sum.elim ![q⁻¹ ^ 2 * β, q⁻¹ * γ * δ⁻¹] ![δ, 1])

/-- **The character with Hecke parameters `β γ / δ`, `β`, `γ` and `δ`** at a diagonal matrix with
entries `t`, as a product of values of unramified characters. -/
@[simp]
theorem heckeParameterCharacter_apply (β γ δ : ℂˣ) (t : Fin 2 ⊕ Fin 2 → ℚ_[p]ˣ) :
    heckeParameterCharacter β γ δ t =
      unramifiedCharacter ℚ_[p] ((Units.mk0 (p : ℂ) (NeZero.ne _))⁻¹ ^ 2 * β) (t (Sum.inl 0)) *
        unramifiedCharacter ℚ_[p] ((Units.mk0 (p : ℂ) (NeZero.ne _))⁻¹ * γ * δ⁻¹) (t (Sum.inl 1)) *
        unramifiedCharacter ℚ_[p] δ (t (Sum.inr 0)) := by
  simp [heckeParameterCharacter, Fintype.prod_sum_type, -unramifiedCharacter_apply,
    -unramifiedCharacter_mul, -unramifiedCharacter_inv]

/-- The character is trivial on the diagonal matrices with entries in `ℤ_pˣ`. -/
theorem heckeParameterCharacter_unitsMap (β γ δ : ℂˣ) (u : Fin 2 ⊕ Fin 2 → ℤ_[p]ˣ) :
    heckeParameterCharacter (p := p) β γ δ
      (fun j ↦ Units.map (algebraMap ℤ_[p] ℚ_[p]) (u j)) = 1 :=
  unramifiedTorusCharacter_unitsMap _ u

end GSp

end TauCeti
