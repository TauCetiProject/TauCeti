/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.NumberTheory.Padics.UnitsCharacter
public import TauCeti.RepresentationTheory.HeckeOperator.KlingenLevel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Borel.Cocharacter.Index

/-!
# The Klingen Hecke operator on unramified principal series of `GSp₄(ℚ_p)`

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

Let `U` be the double coset operator of `diag(p², p, p, 1)` on the invariants under the Klingen
parahoric subgroup.

* The characteristic polynomial of `U` is
  `(X - p⁻¹ α β) (X - p⁻¹ α γ) (X - p⁻¹ β δ) (X - p⁻¹ γ δ)`.
* If `α β` differs from `α γ`, `β δ` and `γ δ`, then the projection to the eigenspace of `p⁻¹ α β`
  is an isomorphism from the line of the `GSp₄(ℤ_p)`-invariant vectors.

The case `p = 3` and `(α, β, γ, δ) = (1, 1, 9, 9)`, with a repeated root, is in
`TauCeti.Examples.RepresentationTheory.HeckeOperator.KlingenLevel`.

## Main definitions

* `TauCeti.GSp.heckeParameterCharacter`: the character of the diagonal torus whose unnormalized
  smooth induction is the principal series with given Hecke parameters.

## Main results

* `TauCeti.GSp.charpoly_doubleCosetOperator_klingenLevel_heckeParameterCharacter`: the
  characteristic polynomial.
* `TauCeti.GSp.bijOn_isolatedRootProjection_klingenLevel_heckeParameterCharacter`: the projection of
  the spherical line to the eigenspace of `p⁻¹ α β`.

## References

* V. Pilloni, *Higher coherent cohomology and `p`-adic modular forms of singular weights*, Duke
  Math. J. 169 (2020), no. 9, 1647–1807, Proposition 5.1.5.1 and Lemma 5.1.5.2, for distinct roots.
-/

public section

open Module Polynomial Representation

namespace TauCeti

namespace GSp

variable {p : ℕ} [Fact p.Prime]

/-- The unramified character of the diagonal torus of `GSp₄(ℚ_p)` whose unnormalized smooth
induction is the principal series with Hecke parameters `β γ / δ`, `β`, `γ` and `δ`. -/
noncomputable def heckeParameterCharacter (β γ δ : ℂˣ) : (Fin 2 ⊕ Fin 2 → ℚ_[p]ˣ) →* ℂˣ :=
  letI q : ℂˣ := Units.mk0 (p : ℂ) (NeZero.ne _)
  (unramifiedCharacter ℚ_[p] (q⁻¹ ^ 2 * β)).toMonoidHom.comp (Pi.evalMonoidHom _ (Sum.inl 0)) *
    (unramifiedCharacter ℚ_[p] (q⁻¹ * γ * δ⁻¹)).toMonoidHom.comp
      (Pi.evalMonoidHom _ (Sum.inl 1)) *
    (unramifiedCharacter ℚ_[p] δ).toMonoidHom.comp (Pi.evalMonoidHom _ (Sum.inr 0))

/-- **The character with Hecke parameters `β γ / δ`, `β`, `γ` and `δ`** at a diagonal matrix with
entries `t`, as a product of values of unramified characters. -/
@[simp]
theorem heckeParameterCharacter_apply (β γ δ : ℂˣ) (t : Fin 2 ⊕ Fin 2 → ℚ_[p]ˣ) :
    heckeParameterCharacter β γ δ t =
      unramifiedCharacter ℚ_[p] ((Units.mk0 (p : ℂ) (NeZero.ne _))⁻¹ ^ 2 * β) (t (Sum.inl 0)) *
        unramifiedCharacter ℚ_[p] ((Units.mk0 (p : ℂ) (NeZero.ne _))⁻¹ * γ * δ⁻¹) (t (Sum.inl 1)) *
        unramifiedCharacter ℚ_[p] δ (t (Sum.inr 0)) :=
  (rfl)

/-- The character is trivial on the diagonal matrices with entries in `ℤ_pˣ`. -/
theorem heckeParameterCharacter_unitsMap (β γ δ : ℂˣ) (u : Fin 2 ⊕ Fin 2 → ℤ_[p]ˣ) :
    heckeParameterCharacter (p := p) β γ δ
      (fun j ↦ Units.map (algebraMap ℤ_[p] ℚ_[p]) (u j)) = 1 := by
  have h (v : ℤ_[p]ˣ) : Units.map (algebraMap ℤ_[p] ℚ_[p]) v = padicIntUnitsInclusion p v :=
    Units.ext (by simp)
  simp [h, -unramifiedCharacter_apply, unramifiedCharacter_padicIntUnitsInclusion]

/-- The roots of the characteristic polynomial in terms of the Hecke parameters. -/
theorem pow_mul_heckeParameterCharacter {α β γ δ : ℂˣ} (h : α * δ = β * γ) (j : Fin 2 ⊕ Fin 2) :
    Sum.elim ![(α * β / p : ℂ), (α * γ / p : ℂ)] ![(γ * δ / p : ℂ), (β * δ / p : ℂ)] j =
      (p : ℂ) ^ (∑ d with flagRank (Fin 2) d < flagRank (Fin 2) j.swap, klingenWeight j d) *
        (heckeParameterCharacter (p := p) β γ δ
          fun b ↦ padicPrimeUnit p ^ klingenWeight j b : ℂ) := by
  have hp : (p : ℂ) ≠ 0 := NeZero.ne _
  have h' : (α : ℂ) = β * γ / δ := by
    rw [eq_div_iff δ.ne_zero]
    exact_mod_cast h
  rcases j with j | j
  · rw [Sum.swap_inl, sum_klingenWeight_inl]
    fin_cases j <;>
      simp [klingenWeight_def, Finset.filter_eq', h'] <;> field_simp
  · rw [Sum.swap_inr, sum_klingenWeight_inr]
    fin_cases j <;>
      simp [klingenWeight_def, Finset.filter_eq', h'] <;> field_simp

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GSp (Fin 2) ℚ_[p]) V}
  {U : Module.End ℂ (invariants (ρ.comp ((klingenLevel (Fin 2) (PadicInt.toZMod (p := p)) 0).map
    (map (Fin 2) (algebraMap ℤ_[p] ℚ_[p]))).subtype))}

/-- **The characteristic polynomial for `GSp₄(ℚ_p)`.** On the Klingen invariants of the unramified
principal series with Hecke parameters `α`, `β`, `γ`, `δ`, the characteristic polynomial of the
double coset operator of `diag(p², p, p, 1)` is
`(X - p⁻¹ α β) (X - p⁻¹ α γ) (X - p⁻¹ β δ) (X - p⁻¹ γ δ)`. -/
theorem charpoly_doubleCosetOperator_klingenLevel_heckeParameterCharacter
    {α β γ δ : ℂˣ} (h : α * δ = β * γ)
    (e : ρ.Equiv ((ofLinearCharacter ((heckeParameterCharacter (p := p) β γ δ).comp
      (borelDiag (Fin 2) ℚ_[p]))).coind
        (borel (Fin 2) ℚ_[p]).subtype).smoothVectors.toRepresentation)
    [FiniteDimensional ℂ (invariants (ρ.comp
      ((klingenLevel (Fin 2) (PadicInt.toZMod (p := p)) 0).map
        (map (Fin 2) (algebraMap ℤ_[p] ℚ_[p]))).subtype))]
    (hU : ∀ v, (U v : V) = ρ.doubleCosetOperator
      ((klingenLevel (Fin 2) (PadicInt.toZMod (p := p)) 0).map
        (map (Fin 2) (algebraMap ℤ_[p] ℚ_[p])))
          (klingenCocharacter (Fin 2) ℚ_[p] (Sum.inl 0) (padicPrimeUnit p)) v) :
    U.charpoly = (X - C (α * β / p : ℂ)) * (X - C (α * γ / p : ℂ)) * (X - C (β * δ / p : ℂ)) *
      (X - C (γ * δ / p : ℂ)) := by
  rw [charpoly_doubleCosetOperator_klingenLevel_toZMod (heckeParameterCharacter_unitsMap β γ δ) e
    hU, Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul_heckeParameterCharacter h j],
    Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **The isolated spherical refinement for `GSp₄(ℚ_p)`.** If `α β` differs from `α γ`, `β δ` and
`γ δ`, then the projection to the `p⁻¹ α β`-eigenspace of the double coset operator of
`diag(p², p, p, 1)` maps the `GSp₄(ℤ_p)`-invariants of the unramified principal series with Hecke
parameters `α`, `β`, `γ`, `δ` bijectively onto this eigenspace. The products `α γ`, `β δ` and `γ δ`
may coincide. -/
theorem bijOn_isolatedRootProjection_klingenLevel_heckeParameterCharacter
    {α β γ δ : ℂˣ} (h : α * δ = β * γ) (h₁ : α * β ≠ α * γ)
    (h₂ : α * β ≠ β * δ) (h₃ : α * β ≠ γ * δ)
    (e : ρ.Equiv ((ofLinearCharacter ((heckeParameterCharacter (p := p) β γ δ).comp
      (borelDiag (Fin 2) ℚ_[p]))).coind
        (borel (Fin 2) ℚ_[p]).subtype).smoothVectors.toRepresentation)
    (hU : ∀ v, (U v : V) = ρ.doubleCosetOperator
      ((klingenLevel (Fin 2) (PadicInt.toZMod (p := p)) 0).map
        (map (Fin 2) (algebraMap ℤ_[p] ℚ_[p])))
          (klingenCocharacter (Fin 2) ℚ_[p] (Sum.inl 0) (padicPrimeUnit p)) v) :
    Set.BijOn (U.isolatedRootProjection (α * β / p : ℂ)
        ((X - C (α * γ / p : ℂ)) * (X - C (β * δ / p : ℂ)) * (X - C (γ * δ / p : ℂ))))
      ((invariants (ρ.comp (map (Fin 2) (algebraMap ℤ_[p] ℚ_[p])).range.subtype)).submoduleOf
        (invariants (ρ.comp ((klingenLevel (Fin 2) (PadicInt.toZMod (p := p)) 0).map
          (map (Fin 2) (algebraMap ℤ_[p] ℚ_[p]))).subtype)))
      (U.eigenspace (α * β / p : ℂ)) := by
  have hp : (p : ℂ) ≠ 0 := NeZero.ne _
  have hne {x y : ℂˣ} (hxy : α * β ≠ x * y) : (x * y / p : ℂ) ≠ α * β / p := fun H ↦
    hxy <| Units.ext <| by simpa using ((div_left_inj₀ hp).1 H).symm
  have hq : (Finset.univ.erase (Sum.inl 0) : Finset (Fin 2 ⊕ Fin 2)) =
      {Sum.inl 1, Sum.inr 1, Sum.inr 0} := by decide
  have H := bijOn_isolatedRootProjection_klingenLevel_toZMod
    (heckeParameterCharacter_unitsMap β γ δ) e (fun j ↦ Fin.zero_le j) hU
    (pow_mul_heckeParameterCharacter h) fun j hj ↦ by
      rcases j with j | j <;> fin_cases j
      exacts [absurd rfl hj, hne h₁, hne h₃, hne h₂]
  simpa [hq, mul_assoc] using H

end GSp

end TauCeti
