/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.LambdaRing
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Monomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Monomial
import TauCeti.Algebra.MvPolynomial.Map

/-!
# Plethysm of symmetric functions in finite alphabets

Let `A` be a commutative ring with a pre-λ structure. For symmetric functions `f` and `g` over
`A`, the plethysm `f[g]` is the value at `f` of the `A`-algebra homomorphism `Λ_A → Λ_A` sending
`eₙ` to `λⁿ(g)`, for the λ-operations `TauCeti.PreLambdaStructure.symmetricFunction` on `Λ_A`. These
are computed in finite alphabets, so the plethysm is too: the specialization of `f[g]` to `d`
variables is `f[P]` for `P = g(x₀, …, x_(d-1))`.

Over `ℤ`, with the binomial structure, `P = ∑ cₛ xˢ` is an integral combination of monomials in the
`xᵢ`, in which the monomial `xˢ` has the integer multiplicity `cₛ`, possibly negative. When every
`cₛ` is nonnegative, `P` reads as an alphabet in which the letter `xˢ` occurs `cₛ` times.

When the monomial coordinates of `g` are nonnegative, every such `P` is a sum of monomials
`xˢ⁽¹⁾ + ⋯ + xˢ⁽ᵏ⁾` with coefficient `1`, and `f[P]` is the value `f(xˢ⁽¹⁾, …, xˢ⁽ᵏ⁾)`. If the
monomial coordinates of `f` are nonnegative too, so are the coefficients of this value. Hence
plethysm preserves monomial positivity: `f[g]` has nonnegative monomial coordinates whenever `f`
and `g` have.

## Main results

* `TauCeti.SymmetricFunction.specialization_plethysm`: the specialization of `f[g]` to `d`
  variables is the plethysm of `f` with the specialization of `g`, for the line-monomial structure
  on `A[x₀, …, x_(d-1)]`.
* `TauCeti.SymmetricFunction.toMultiplicative_specialization_plethysm`: the same over `ℤ`, written
  as the plethysm `f[P]` by monomials with `P` the specialization of `g`.
* `TauCeti.SymmetricFunction.monomialBasis_repr_plethysm_nonneg`: if `f` and `g` have nonnegative
  monomial coordinates, then so has `f[g]`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*.
-/

public section

open MvPolynomial

namespace TauCeti

namespace SymmetricFunction

open PreLambdaStructure

/-- **Plethysm is computed in finite alphabets**: for `f` and `g` over a pre-λ ring `A`, the
specialization of `f[g]` to `d` variables is `f[P]` for `P` the specialization of `g`, with the
line-monomial structure on `A[x₀, …, x_(d-1)]`. -/
@[simp]
theorem specialization_plethysm {A : Type*} [CommRing A] {Λ : PreLambdaStructure A} (d : ℕ)
    (g f : SymmetricFunction A) :
    specialization A d (plethysm A (symmetricFunction Λ) g f) =
      plethysm A (mvPolynomial Λ (Fin d)) (specialization A d g) f := by
  rw [← coe_symmetricFunctionSpecialization Λ]
  exact (symmetricFunctionSpecialization Λ d).map_plethysm (fun r => by simp) g f

/-- **Plethysm in finite alphabets as plethysm by monomials**: the specialization of `f[g]` to `d`
variables is `f[P]`, where `P = ∑ cₛ [xˢ]` is the specialization `∑ cₛ xˢ` of `g`, read in the
monoid algebra of the monomials in `x₀, …, x_(d-1)`. -/
theorem toMultiplicative_specialization_plethysm (d : ℕ) (g f : SymmetricFunction ℤ) :
    -- `MvPolynomial (Fin d) ℤ` is defined as `AddMonoidAlgebra ℤ (Fin d →₀ ℕ)`
    AddMonoidAlgebra.toMultiplicative ℤ (Fin d →₀ ℕ)
        (specialization ℤ d (plethysm ℤ (symmetricFunction (binomial ℤ)) g f)) =
      plethysmMonoidAlgebra ℤ
        (AddMonoidAlgebra.toMultiplicative ℤ (Fin d →₀ ℕ) (specialization ℤ d g)) f := by
  rw [specialization_plethysm, toMultiplicative_plethysm_mvPolynomial]

/-- **Plethysm preserves monomial positivity**: if `f` and `g` have nonnegative monomial
coordinates, then so has `f[g]`. -/
theorem monomialBasis_repr_plethysm_nonneg {f g : SymmetricFunction ℤ}
    (hf : ∀ μ, 0 ≤ (monomialBasis ℤ).repr f μ) (hg : ∀ μ, 0 ≤ (monomialBasis ℤ).repr g μ) :
    ∀ μ, 0 ≤ (monomialBasis ℤ).repr (plethysm ℤ (symmetricFunction (binomial ℤ)) g f) μ := by
  rw [forall_monomialBasis_repr_nonneg_iff] at hf hg ⊢
  intro d
  -- in `d` variables, `g` is a sum of monomials `xˢ⁽¹⁾ + ⋯ + xˢ⁽ᵏ⁾` with coefficient `1`
  obtain ⟨k, s, hs⟩ :=
    exists_eq_sum_monomial_one_of_mem_range_map (mem_range_map_natCast_iff.2 (hg d))
  -- and `f` has natural-number coefficients in `k` variables
  obtain ⟨q, hq⟩ := mem_range_map_natCast_iff.2 (hf k)
  -- so `f[g]` is `f(xˢ⁽¹⁾, …, xˢ⁽ᵏ⁾)`, which has natural-number coefficients
  have h : specialization ℤ d (plethysm ℤ (symmetricFunction (binomial ℤ)) g f) =
      MvPolynomial.map (Nat.castRingHom ℤ) (aeval (fun i => monomial (s i) 1) q) := by
    rw [specialization_plethysm, hs,
      plethysm_sum_of_isLine _ fun i => isLine_mvPolynomial_monomial_one isLine_binomial_one (s i),
      eval_apply, ← hq, map_aeval_eq_aeval_map_map]
    simp_rw [map_monomial, map_one]
  rw [h]
  exact mem_range_map_natCast_iff.1 ⟨_, rfl⟩

end SymmetricFunction

end TauCeti
