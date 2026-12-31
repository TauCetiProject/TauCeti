/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeOperator.KlingenLevel
public import TauCeti.RepresentationTheory.Smooth.Induction.GSp4
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Borel.Cocharacter.Index

/-!
# The Klingen Hecke operator on unramified principal series of `GSp₄(ℚ_p)`

Let `k` be a field in which `p` is invertible, for instance a field of characteristic zero. Let `α`,
`β`, `γ` and `δ` be nonzero elements of `k` with `α δ = β γ`, and consider the unramified principal
series of `GSp₄(ℚ_p)` with these Hecke parameters, the unnormalized smooth induction of
the character `TauCeti.GSp.heckeParameterCharacter β γ δ` of the diagonal torus.

Let `U` be the double coset operator of `diag(p², p, p, 1)` on the invariants under the Klingen
parahoric subgroup.

* The characteristic polynomial of `U` is
  `(X - p⁻¹ α β) (X - p⁻¹ α γ) (X - p⁻¹ β δ) (X - p⁻¹ γ δ)`.
* The characteristic polynomial of `p • U` is `(X - C (α * β))` times the Klingen block
  polynomial, whose roots are `α γ`, `β δ` and `γ δ`.
* If `α β` differs from `α γ`, `β δ` and `γ δ`, then the projection to the eigenspace of `p⁻¹ α β`
  is an isomorphism from the line of the `GSp₄(ℤ_p)`-invariant vectors.

The case `p = 3` and `(α, β, γ, δ) = (1, 1, 9, 9)`, with a repeated root, is in
`TauCeti.Examples.RepresentationTheory.HeckeOperator.KlingenLevel`.

## Main definitions

* `TauCeti.klingenBlockPolynomial`: the product `(X - C (α * γ)) * (X - C (β * δ)) *
  (X - C (γ * δ))` of the three unselected factors.

## Main results

* `TauCeti.GSp.charpoly_doubleCosetOperator_klingenLevel_heckeParameterCharacter`: the
  characteristic polynomial of `U`.
* `TauCeti.GSp.charpoly_smul_doubleCosetOperator_klingenLevel_heckeParameterCharacter`: the
  characteristic polynomial of `p • U` factored into the selected linear factor and the
  Klingen block polynomial.
* `TauCeti.GSp.bijOn_isolatedRootProjection_klingenLevel_heckeParameterCharacter`: the projection of
  the spherical line to the eigenspace of `p⁻¹ α β`.

## References

* V. Pilloni, *Higher coherent cohomology and `p`-adic modular forms of singular weights*, Duke
  Math. J. 169 (2020), no. 9, 1647–1807, Proposition 5.1.5.1 and Lemma 5.1.5.2, for distinct roots.
-/

public section

open Module Polynomial Representation

namespace TauCeti

section BlockPolynomial

variable {R : Type*} [CommRing R]

/-- The polynomial killing the three unselected products of the normalized Klingen operator
when the ordered roots are `r = (α, β, γ, δ)`. -/
noncomputable def klingenBlockPolynomial (r : Fin 4 → R) : R[X] :=
  (X - C (r 0 * r 2)) * (X - C (r 1 * r 3)) * (X - C (r 2 * r 3))

/-- The three unselected linear factors of the normalized Klingen characteristic polynomial. -/
theorem klingenBlockPolynomial_def (r : Fin 4 → R) :
    klingenBlockPolynomial r = (X - C (r 0 * r 2)) * (X - C (r 1 * r 3)) * (X - C (r 2 * r 3)) := by
  rw [klingenBlockPolynomial]

/-- Evaluating the Klingen block polynomial in an algebra multiplies the three linear factors. -/
@[simp]
theorem aeval_klingenBlockPolynomial {S : Type*} [Ring S] [Algebra R S]
    (r : Fin 4 → R) (y : S) :
    aeval y (klingenBlockPolynomial r) =
      (y - algebraMap R S (r 0 * r 2)) * (y - algebraMap R S (r 1 * r 3)) *
        (y - algebraMap R S (r 2 * r 3)) := by
  simp [klingenBlockPolynomial_def]

/-- The value at `y` is the product of `y - α γ`, `y - β δ` and `y - γ δ`. -/
@[simp]
theorem eval_klingenBlockPolynomial (r : Fin 4 → R) (y : R) :
    (klingenBlockPolynomial r).eval y =
      (y - r 0 * r 2) * (y - r 1 * r 3) * (y - r 2 * r 3) := by
  simp [klingenBlockPolynomial_def]

/-- The Klingen block polynomial is compatible with change of coefficients. -/
@[simp]
theorem _root_.RingHom.map_klingenBlockPolynomial {S : Type*} [CommRing S]
    (f : R →+* S) (r : Fin 4 → R) :
    (klingenBlockPolynomial r).map f = klingenBlockPolynomial (f ∘ r) := by
  simp [klingenBlockPolynomial_def]

end BlockPolynomial

namespace GSp

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [NeZero (p : k)]

/-- The roots of the characteristic polynomial in terms of the Hecke parameters: the general formula
for the root at the index `j` gives `p⁻¹ α β`, `p⁻¹ α γ`, `p⁻¹ γ δ` and `p⁻¹ β δ` for `j = inl 0`,
`inl 1`, `inr 0` and `inr 1`. -/
private theorem pow_mul_heckeParameterCharacter {α β γ δ : kˣ} (h : α * δ = β * γ)
    (j : Fin 2 ⊕ Fin 2) :
    Sum.elim ![(α * β / p : k), (α * γ / p : k)] ![(γ * δ / p : k), (β * δ / p : k)] j =
      (p : k) ^ (∑ d with flagRank (Fin 2) d < flagRank (Fin 2) j.swap, klingenWeight j d) *
        (heckeParameterCharacter (p := p) β γ δ
          fun b ↦ padicPrimeUnit p ^ klingenWeight j b : k) := by
  have hp : (p : k) ≠ 0 := NeZero.ne _
  have h' : (α : k) = β * γ / δ := by
    rw [eq_div_iff δ.ne_zero]
    exact_mod_cast h
  rcases j with j | j
  · rw [Sum.swap_inl, sum_filter_flagRank_lt_klingenWeight_inl]
    fin_cases j <;>
      simp [klingenWeight_def, Finset.filter_eq', h'] <;> field_simp
  · rw [Sum.swap_inr, sum_filter_flagRank_lt_klingenWeight_inr]
    fin_cases j <;>
      simp [klingenWeight_def, Finset.filter_eq', h'] <;> field_simp

variable {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k (GSp (Fin 2) ℚ_[p]) V}
  {U : Module.End k (invariants (ρ.comp ((klingenLevel (Fin 2) (PadicInt.toZMod (p := p)) 0).map
    (map (Fin 2) (algebraMap ℤ_[p] ℚ_[p]))).subtype))}

/-- **The characteristic polynomial for `GSp₄(ℚ_p)`.** On the Klingen invariants of the unramified
principal series with Hecke parameters `α`, `β`, `γ`, `δ`, the characteristic polynomial of the
double coset operator of `diag(p², p, p, 1)` is
`(X - p⁻¹ α β) (X - p⁻¹ α γ) (X - p⁻¹ β δ) (X - p⁻¹ γ δ)`. -/
theorem charpoly_doubleCosetOperator_klingenLevel_heckeParameterCharacter
    {α β γ δ : kˣ} (h : α * δ = β * γ)
    (e : ρ.Equiv ((ofLinearCharacter ((heckeParameterCharacter (p := p) β γ δ).comp
      (borelDiag (Fin 2) ℚ_[p]))).coind
        (borel (Fin 2) ℚ_[p]).subtype).smoothVectors.toRepresentation)
    [FiniteDimensional k (invariants (ρ.comp
      ((klingenLevel (Fin 2) (PadicInt.toZMod (p := p)) 0).map
        (map (Fin 2) (algebraMap ℤ_[p] ℚ_[p]))).subtype))]
    (hU : ∀ v, (U v : V) = ρ.doubleCosetOperator
      ((klingenLevel (Fin 2) (PadicInt.toZMod (p := p)) 0).map
        (map (Fin 2) (algebraMap ℤ_[p] ℚ_[p])))
          (klingenCocharacter (Fin 2) ℚ_[p] (Sum.inl 0) (padicPrimeUnit p)) v) :
    U.charpoly = (X - C (α * β / p : k)) * (X - C (α * γ / p : k)) * (X - C (β * δ / p : k)) *
      (X - C (γ * δ / p : k)) := by
  rw [charpoly_doubleCosetOperator_klingenLevel_toZMod (heckeParameterCharacter_unitsMap β γ δ) e
    hU, Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul_heckeParameterCharacter h j],
    Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- On the Klingen-parahoric invariants of the unramified principal series of `GSp₄(ℚ_p)`
with Hecke parameters satisfying `α δ = β γ`, let `U` be the double coset operator of
`diag(p², p, p, 1)`. The characteristic polynomial of `p • U` is
`(X - C (α * β))` times the Klingen block polynomial. -/
theorem charpoly_smul_doubleCosetOperator_klingenLevel_heckeParameterCharacter
    {p : ℕ} [Fact p.Prime] {k V : Type*} [Field k] [NeZero (p : k)] [AddCommGroup V] [Module k V]
    {ρ : Representation k (GSp (Fin 2) ℚ_[p]) V} {α β γ δ : kˣ} (h : α * δ = β * γ)
    {U : Module.End k (invariants (ρ.comp ((klingenLevel (Fin 2) (PadicInt.toZMod (p := p)) 0).map
      (map (Fin 2) (algebraMap ℤ_[p] ℚ_[p]))).subtype))}
    (e : ρ.Equiv ((ofLinearCharacter ((heckeParameterCharacter (p := p) β γ δ).comp
      (borelDiag (Fin 2) ℚ_[p]))).coind
        (borel (Fin 2) ℚ_[p]).subtype).smoothVectors.toRepresentation)
    [FiniteDimensional k (invariants (ρ.comp
      ((klingenLevel (Fin 2) (PadicInt.toZMod (p := p)) 0).map
        (map (Fin 2) (algebraMap ℤ_[p] ℚ_[p]))).subtype))]
    (hU : ∀ v, (U v : V) = ρ.doubleCosetOperator
      ((klingenLevel (Fin 2) (PadicInt.toZMod (p := p)) 0).map
        (map (Fin 2) (algebraMap ℤ_[p] ℚ_[p])))
          (klingenCocharacter (Fin 2) ℚ_[p] (Sum.inl 0) (padicPrimeUnit p)) v) :
    ((p : k) • U).charpoly =
      (X - C ((α : k) * β)) * klingenBlockPolynomial ![(α : k), β, γ, δ] := by
  rw [LinearMap.charpoly_smul_eq_scaleRoots,
    charpoly_doubleCosetOperator_klingenLevel_heckeParameterCharacter h e hU]
  simp [mul_scaleRoots_of_noZeroDivisors, X_sub_C_scaleRoots, klingenBlockPolynomial_def,
    div_mul_cancel₀ _ (NeZero.ne (p : k)), mul_assoc]

/-- **The isolated spherical refinement for `GSp₄(ℚ_p)`.** If `α β` differs from `α γ`, `β δ` and
`γ δ`, then the projection to the `p⁻¹ α β`-eigenspace of the double coset operator of
`diag(p², p, p, 1)` maps the `GSp₄(ℤ_p)`-invariants of the unramified principal series with Hecke
parameters `α`, `β`, `γ`, `δ` bijectively onto this eigenspace. The products `α γ`, `β δ` and `γ δ`
may coincide. -/
theorem bijOn_isolatedRootProjection_klingenLevel_heckeParameterCharacter
    {α β γ δ : kˣ} (h : α * δ = β * γ) (h₁ : α * β ≠ α * γ)
    (h₂ : α * β ≠ β * δ) (h₃ : α * β ≠ γ * δ)
    (e : ρ.Equiv ((ofLinearCharacter ((heckeParameterCharacter (p := p) β γ δ).comp
      (borelDiag (Fin 2) ℚ_[p]))).coind
        (borel (Fin 2) ℚ_[p]).subtype).smoothVectors.toRepresentation)
    (hU : ∀ v, (U v : V) = ρ.doubleCosetOperator
      ((klingenLevel (Fin 2) (PadicInt.toZMod (p := p)) 0).map
        (map (Fin 2) (algebraMap ℤ_[p] ℚ_[p])))
          (klingenCocharacter (Fin 2) ℚ_[p] (Sum.inl 0) (padicPrimeUnit p)) v) :
    Set.BijOn (U.isolatedRootProjection (α * β / p : k)
        ((X - C (α * γ / p : k)) * (X - C (β * δ / p : k)) * (X - C (γ * δ / p : k))))
      ((invariants (ρ.comp (map (Fin 2) (algebraMap ℤ_[p] ℚ_[p])).range.subtype)).submoduleOf
        (invariants (ρ.comp ((klingenLevel (Fin 2) (PadicInt.toZMod (p := p)) 0).map
          (map (Fin 2) (algebraMap ℤ_[p] ℚ_[p]))).subtype)))
      (U.eigenspace (α * β / p : k)) := by
  have hp : (p : k) ≠ 0 := NeZero.ne _
  have hne {x y : kˣ} (hxy : α * β ≠ x * y) : (x * y / p : k) ≠ α * β / p := fun H ↦
    hxy <| Units.ext <| by simpa using ((div_left_inj₀ hp).1 H).symm
  have hq : (Finset.univ.erase (Sum.inl 0) : Finset (Fin 2 ⊕ Fin 2)) =
      {Sum.inl 1, Sum.inr 1, Sum.inr 0} := by decide
  have H := bijOn_isolatedRootProjection_klingenLevel_toZMod
    (heckeParameterCharacter_unitsMap β γ δ) e (fun j ↦ Fin.zero_le j) hU
    (pow_mul_heckeParameterCharacter h) fun j hj ↦ by
      rcases j with j | j <;> fin_cases j
      · exact absurd rfl hj
      · simpa using hne h₁
      · simpa using hne h₃
      · simpa using hne h₂
  rw [hq, Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton,
    ← mul_assoc] at H
  simpa only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] using H

end GSp

end TauCeti
