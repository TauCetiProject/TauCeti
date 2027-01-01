/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.LinearCombination

/-!
# First-order motion of characters along a derivation

Let `Z` be a commutative algebra over a commutative ring `k`, let `S` be a commutative `k`-algebra
and `e ∈ S` a scalar with `e * e = 0`. A derivation `d` of `Z` moves a character `χ : Z → S`, that
is, a homomorphism of `k`-algebras, to the character

`z ↦ χ z + e * χ (d z)`,

which is `χ`, extended to `S ⊗[k] Z`, composed with the automorphism `1 + e d`.

Sums of derivations go to composites, and the motion is natural in `S`. For two square-zero scalars
`e` and `f`, the motions along `d`, `d'`, `-d`, `-d'`, performed in this order, compose to the
motion along `⁅d, d'⁆` with parameter `e * f`.

The main example is the center `Z` of an associative algebra `A`, with the restriction
`TauCeti.derivationLieAlgebra.restrictCenter` of a derivation `D` of `A`. If `χ` is the central
character of an `S`-linear family of `A`-modules, the moved character is the central character of
the family obtained by restricting scalars along `1 + e D`
(`TauCeti.derivationLieAlgebra.firstOrderTransport`). Over the dual numbers and for the parameter
`ε`, the motion of a constant character is `TauCeti.derivationLieAlgebra.characterDeformation`
(`TauCeti.derivationLieAlgebra.characterDeformation_eq_firstOrderCharacter`).

## Main definitions

* `Derivation.firstOrderCharacter d e he χ`: the character `χ + e (χ ∘ d)`.

## Main results

* `Derivation.firstOrderCharacter_add`: sums of derivations go to composites.
* `Derivation.comp_firstOrderCharacter`: naturality in the coefficients.
* `Derivation.firstOrderCharacter_commutator`: the composite of the four motions is the motion along
  the bracket.

## References

* Edward Frenkel, *Langlands Correspondence for Loop Groups* (2007), for the infinitesimal motion
  of central characters of modules at the critical level.
-/

public section

namespace Derivation

section Semiring

variable {k Z S : Type*} [CommSemiring k] [CommSemiring Z] [Algebra k Z] [CommSemiring S]
  [Algebra k S]

/-- The first-order motion `z ↦ χ z + e * χ (d z)` of a character `χ` of a commutative algebra along
a derivation `d`, for a square-zero scalar `e`. -/
def firstOrderCharacter (d : Derivation k Z Z) (e : S) (he : e * e = 0) (χ : Z →ₐ[k] S) :
    Z →ₐ[k] S :=
  AlgHom.ofLinearMap (χ.toLinearMap + LinearMap.mulLeft k e ∘ₗ χ.toLinearMap ∘ₗ d.toLinearMap)
    (by simp) fun z w => by
      have h : (χ z + e * χ (d z)) * (χ w + e * χ (d w)) =
          χ z * χ w + e * (χ z * χ (d w) + χ w * χ (d z)) + e * e * (χ (d z) * χ (d w)) := by ring
      simp [h, he]

variable (d d' : Derivation k Z Z) (e : S) (he : e * e = 0) (χ : Z →ₐ[k] S)

/-- The value of the moved character. -/
@[simp]
theorem firstOrderCharacter_apply (z : Z) :
    d.firstOrderCharacter e he χ z = χ z + e * χ (d z) :=
  (rfl)

/-- The motion along the zero derivation is trivial. -/
@[simp]
theorem firstOrderCharacter_zero : (0 : Derivation k Z Z).firstOrderCharacter e he χ = χ := by
  ext z
  simp

/-- **Sums of derivations go to composites** of the motions of a character. -/
theorem firstOrderCharacter_add :
    (d + d').firstOrderCharacter e he χ =
      d'.firstOrderCharacter e he (d.firstOrderCharacter e he χ) := by
  ext z
  simp only [firstOrderCharacter_apply, add_apply, map_add, mul_add, ← mul_assoc, he, zero_mul,
    add_zero, add_assoc]

/-- The motion is constant exactly when `e` kills all the values `χ (d z)`. -/
theorem firstOrderCharacter_eq_self_iff [IsLeftCancelAdd S] :
    d.firstOrderCharacter e he χ = χ ↔ ∀ z, e * χ (d z) = 0 := by
  simp [AlgHom.ext_iff]

/-- The motion of a character is natural in the coefficients. -/
theorem comp_firstOrderCharacter {T : Type*} [CommSemiring T] [Algebra k T] (f : S →ₐ[k] T) :
    f.comp (d.firstOrderCharacter e he χ) =
      d.firstOrderCharacter (f e) (by rw [← map_mul, he, map_zero]) (f.comp χ) := by
  ext z
  simp

/-- Naturality of the motion of a character, with the scalar and the characters over `T` given up to
equalities. -/
theorem firstOrderCharacter_eq_of_comp_eq {T : Type*} [CommSemiring T] [Algebra k T]
    {f : S →ₐ[k] T} {e' : T} (hf : f e = e') {χ χ' : Z →ₐ[k] S} {ψ ψ' : Z →ₐ[k] T}
    (h : d.firstOrderCharacter e he χ = χ') (hχ : f.comp χ = ψ) (hχ' : f.comp χ' = ψ') :
    d.firstOrderCharacter e' (by rw [← hf, ← map_mul, he, map_zero]) ψ = ψ' := by
  subst hf h hχ hχ'
  exact (d.comp_firstOrderCharacter e he χ f).symm

end Semiring

section Ring

variable {k Z S : Type*} [CommRing k] [CommRing Z] [Algebra k Z] [CommRing S] [Algebra k S]
  (d d' : Derivation k Z Z) (e : S) (he : e * e = 0) (χ : Z →ₐ[k] S)

/-- The motion along `-d` undoes the motion along `d`. -/
@[simp]
theorem firstOrderCharacter_neg_firstOrderCharacter :
    (-d).firstOrderCharacter e he (d.firstOrderCharacter e he χ) = χ := by
  rw [← firstOrderCharacter_add, add_neg_cancel, firstOrderCharacter_zero]

/-- The motion along `d` undoes the motion along `-d`. -/
@[simp]
theorem firstOrderCharacter_firstOrderCharacter_neg :
    d.firstOrderCharacter e he ((-d).firstOrderCharacter e he χ) = χ := by
  rw [← firstOrderCharacter_add, neg_add_cancel, firstOrderCharacter_zero]

/-- **The commutator of two motions.** For square-zero scalars `e` and `f`, moving a character
along `d` with parameter `e`, then along `d'` with parameter `f`, and then back along `d` and along
`d'`, moves it along `⁅d, d'⁆` with parameter `e * f`. -/
theorem firstOrderCharacter_commutator {f : S} (hf : f * f = 0) :
    (-d').firstOrderCharacter f hf ((-d).firstOrderCharacter e he
        (d'.firstOrderCharacter f hf (d.firstOrderCharacter e he χ))) =
      ⁅d, d'⁆.firstOrderCharacter (e * f) (by rw [mul_mul_mul_comm, he, zero_mul]) χ := by
  ext z
  simp only [firstOrderCharacter_apply, map_neg, neg_apply, commutator_apply, map_sub]
  linear_combination
    (-χ (d (d z)) - f * χ (d (d' (d z))) + f * χ (d (d (d' z))) +
      f * f * χ (d (d' (d (d' z))))) * he +
      (-χ (d' (d' z)) - e * χ (d (d' (d' z))) + e * χ (d' (d (d' z)))) * hf

end Ring

end Derivation
