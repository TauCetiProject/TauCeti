/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.UnitsCharacter

/-!
# Unramified principal series of `GSp₄(ℚ_p)` with given Hecke parameters

Let `k` be a field in which `p` is invertible, for instance a field of characteristic zero, and let
`α`, `β`, `γ` and `δ` be nonzero elements of `k` with `α δ = β γ`. If `k` contains a square root of
`p`, the unramified principal series of `GSp₄(ℚ_p)` with these Hecke parameters is the normalized
induction of the unramified character
```
diag(t₀, t₁, s / t₁, s / t₀) ↦ (β / δ) ^ v(t₀) * (γ / δ) ^ v(t₁) * (p ^ (-3/2) * δ) ^ v(s)
```
of the Borel subgroup. The product of this character with the square root `|t₀² t₁ s ^ (-3/2)|` of
the modulus character is
```
diag(t₀, t₁, s / t₁, s / t₀) ↦ (p⁻² β) ^ v(t₀) * (p⁻¹ γ / δ) ^ v(t₁) * δ ^ v(s / t₀),
```
so the principal series is the unnormalized smooth induction of the latter character, which needs no
square root of `p`.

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

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [NeZero (p : k)]

/-- The unramified character of the diagonal torus of `GSp₄(ℚ_p)` whose unnormalized smooth
induction is the principal series with Hecke parameters `β γ / δ`, `β`, `γ` and `δ`. -/
noncomputable def heckeParameterCharacter (β γ δ : kˣ) : (Fin 2 ⊕ Fin 2 → ℚ_[p]ˣ) →* kˣ :=
  letI q : kˣ := Units.mk0 (p : k) (NeZero.ne _)
  unramifiedTorusCharacter ℚ_[p] (Sum.elim ![q⁻¹ ^ 2 * β, q⁻¹ * γ * δ⁻¹] ![δ, 1])

/-- **The character with Hecke parameters `β γ / δ`, `β`, `γ` and `δ`** at a diagonal matrix with
entries `t`, as a product of powers with the valuations of the entries as exponents. -/
@[simp]
theorem heckeParameterCharacter_apply (β γ δ : kˣ) (t : Fin 2 ⊕ Fin 2 → ℚ_[p]ˣ) :
    heckeParameterCharacter β γ δ t =
      ((Units.mk0 (p : k) (NeZero.ne _))⁻¹ ^ 2 * β) ^
          (normalizedValuation ℚ_[p] (t (Sum.inl 0))).toAdd *
        ((Units.mk0 (p : k) (NeZero.ne _))⁻¹ * γ * δ⁻¹) ^
          (normalizedValuation ℚ_[p] (t (Sum.inl 1))).toAdd *
        δ ^ (normalizedValuation ℚ_[p] (t (Sum.inr 0))).toAdd := by
  simp only [heckeParameterCharacter, unramifiedTorusCharacter_apply, Fintype.prod_sum_type,
    Fin.prod_univ_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_zpow, mul_one]

/-- The character is trivial on the diagonal matrices with entries in `ℤ_pˣ`. -/
theorem heckeParameterCharacter_unitsMap (β γ δ : kˣ) (u : Fin 2 ⊕ Fin 2 → ℤ_[p]ˣ) :
    heckeParameterCharacter (p := p) β γ δ
      (fun j ↦ Units.map (algebraMap ℤ_[p] ℚ_[p]) (u j)) = 1 :=
  unramifiedTorusCharacter_unitsMap _ u

end GSp

end TauCeti
