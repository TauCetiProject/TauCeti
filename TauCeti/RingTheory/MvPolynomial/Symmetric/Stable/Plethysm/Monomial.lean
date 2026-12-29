/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.MvPolynomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Basic
import TauCeti.RingTheory.PowerSeries.Binomial.Basic

/-!
# Plethysm with integral combinations of monomials

Let `N` be a commutative monoid and `P = ∑ c_u [u]` an element of the integral monoid algebra
`ℤ[N]`, read as an alphabet in which the letter `u` occurs `c_u` times, where the multiplicities
`c_u` are integers and may be negative. For the line-monomial pre-λ structure on `ℤ[N]`, in which
every monomial `[u]` is a line element, the plethysm `f[P]` of a symmetric function `f` over `ℤ`
is the evaluation `ev_P : Λ_ℤ → ℤ[N]` with `ev_P(eₙ) = λⁿ(P)`. For a symmetric function `f` over
any commutative ring `A`, the plethysm `f[P] ∈ A[N]` is the image of `f` under the `A`-linear
extension of `ev_P`: the coefficients of `f` pass through the bracket, and no λ-structure on `A`
is used.

The plethysm is described by substitution of monomials: `f ↦ f[P]` is the specialization of
`Λ_A` with

`∑ₙ hₙ[P] tⁿ = ∏_u (1 - [u] t) ^ (-c_u)`, `∑ₙ eₙ[P] tⁿ = ∏_u (1 + [u] t) ^ c_u`,

the products over the support of `P`, and `pₙ[P] = ∑_u c_u [u]ⁿ` for `n ≥ 1`. When every
multiplicity is nonnegative, `P = [l₀] + ⋯ + [l_(d-1)]` for a family `l` in which each letter `u`
occurs `c_u` times, and `f[P]` is the value of `f` at `([l₀], …, [l_(d-1)])`.

The polynomial ring `ℤ[σ]` is the integral monoid algebra of the monomials, with the line-monomial
structure `TauCeti.PreLambdaStructure.mvPolynomial (binomial ℤ) σ`; so for an integral polynomial
`p = ∑ cₛ xˢ`, the plethysm `f[p]` is the plethysm by monomials `f[∑ cₛ [xˢ]]`.

Integers count letters while elements of `N` are letters: with `q ∈ N`, `h₂[2] = 3` but
`h₂[[q]] = [q]²`. A negative multiplicity is not a letter with a negative value: `h₂[-1] = 0`, from
the series `1 - t`, while the value of `h₂` at one variable equal to `-1` is `1`.

## Main definitions

* `TauCeti.SymmetricFunction.plethysmMonoidAlgebra A P`: the plethysm `f ↦ f[P]`, as a
  specialization `Λ_A →ₐ[A] A[N]`.

## Main results

* `TauCeti.SymmetricFunction.plethysmMonoidAlgebra_int`: over `ℤ`, `f ↦ f[P]` is the evaluation
  `ev_P` for the line-monomial structure.
* `TauCeti.SymmetricFunction.plethysmMonoidAlgebra_map_algebraMap`: for `f` with integer
  coefficients, `f[P]` is `ev_P(f)` with its coefficients mapped to `A`.
* `TauCeti.SymmetricFunction.hsymmSeriesHom_plethysmMonoidAlgebra`,
  `TauCeti.SymmetricFunction.mk_plethysmMonoidAlgebra_of_stableEsymm`: the generating series
  `∑ₙ hₙ[P] tⁿ = ∏_u (1 - [u] t) ^ (-c_u)` and `∑ₙ eₙ[P] tⁿ = ∏_u (1 + [u] t) ^ c_u`.
* `TauCeti.SymmetricFunction.plethysmMonoidAlgebra_of_stablePsum`: `pₙ[P] = ∑_u c_u [u]ⁿ`.
* `TauCeti.SymmetricFunction.plethysmMonoidAlgebra_sum_of`: `f[[l₀] + ⋯ + [l_(d-1)]]` is the value
  of `f` at `([l₀], …, [l_(d-1)])`.
* `TauCeti.SymmetricFunction.toMultiplicative_plethysm_mvPolynomial`: plethysm with an integral
  polynomial is plethysm by its monomials.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*.
-/

public section

open Finset MonoidAlgebra PowerSeries WithConv

namespace TauCeti

namespace SymmetricFunction

open PreLambdaStructure

variable {N : Type*} [CommMonoid N] {A : Type*} [CommRing A]

variable (A) in
/-- **The plethysm with an integral combination of monomials** `P = ∑ c_u [u] ∈ ℤ[N]`: the
specialization `f ↦ f[P]` of `Λ_A` into `A[N]` sending `eₙ` to `λⁿ(P)`, computed with the
line-monomial structure on `ℤ[N]` and with its coefficients mapped to `A`. -/
noncomputable def plethysmMonoidAlgebra (P : MonoidAlgebra ℤ N) :
    SymmetricFunction A →ₐ[A] MonoidAlgebra A N :=
  liftEsymm A fun r =>
    mapRingHom N (algebraMap ℤ A) ((lineMonomial (binomial ℤ) N).lambda (r + 1) P)

/-- **The plethysm of `eₙ` is the λ-operation**: `eₙ[P] = λⁿ(P)`, with its coefficients mapped
to `A`. -/
@[simp]
theorem plethysmMonoidAlgebra_of_stableEsymm (P : MonoidAlgebra ℤ N) (n : ℕ) :
    plethysmMonoidAlgebra A P (DirectSum.of _ n (stableEsymm A n)) =
      mapRingHom N (algebraMap ℤ A) ((lineMonomial (binomial ℤ) N).lambda n P) := by
  cases n with
  | zero => rw [of_stableEsymm_zero, map_one, lambda_zero, map_one]
  | succ n => exact liftEsymm_apply_of_stableEsymm _ n

/-- **The coefficients of the outer function pass through the bracket**: for a symmetric function
`f` with integer coefficients, `f[P] ∈ A[N]` is the evaluation `ev_P(f) ∈ ℤ[N]` with its
coefficients mapped to `A`. -/
theorem plethysmMonoidAlgebra_map_algebraMap (P : MonoidAlgebra ℤ N) (x : SymmetricFunction ℤ) :
    plethysmMonoidAlgebra A P (map (algebraMap ℤ A) x) =
      mapRingHom N (algebraMap ℤ A) (plethysm ℤ (lineMonomial (binomial ℤ) N) P x) := by
  obtain ⟨p, rfl⟩ := esymmAlgHom_surjective ℤ x
  have h : (plethysmMonoidAlgebra A P).comp (esymmAlgHom A) =
      MvPolynomial.aeval fun r =>
        mapRingHom N (algebraMap ℤ A) ((lineMonomial (binomial ℤ) N).lambda (r + 1) P) :=
    MvPolynomial.algHom_ext fun r => by simp
  rw [map_esymmAlgHom, ← AlgHom.comp_apply, h, plethysm_esymmAlgHom,
    MvPolynomial.map_aeval_eq_aeval_map (algebraMap ℤ A) _ (RingHom.ext_int _ _)]

/-- **Over `ℤ`, the plethysm with `P` is the evaluation `ev_P`** of the line-monomial structure on
`ℤ[N]`. -/
theorem plethysmMonoidAlgebra_int (P : MonoidAlgebra ℤ N) :
    plethysmMonoidAlgebra ℤ P = plethysm ℤ (lineMonomial (binomial ℤ) N) P :=
  algHom_ext fun r => by simp

/-- **The plethysm of `hₙ`**: `hₙ[P] = (-1)ⁿ λⁿ(-P)`, with its coefficients mapped to `A`. -/
@[simp]
theorem plethysmMonoidAlgebra_of_stableHsymm (P : MonoidAlgebra ℤ N) (n : ℕ) :
    plethysmMonoidAlgebra A P (DirectSum.of _ n (stableHsymm A n)) =
      mapRingHom N (algebraMap ℤ A) ((-1) ^ n * (lineMonomial (binomial ℤ) N).lambda n (-P)) := by
  rw [← stableSymmetricMap_stableHsymm (algebraMap ℤ A), ← map_of,
    plethysmMonoidAlgebra_map_algebraMap, plethysm_of_stableHsymm]

/-- **The plethysm of `pₙ`**: `pₙ[P] = ∑_u c_u [u]ⁿ` for `n ≠ 0`, where `c_u` is the coefficient
of `[u]` in `P`. -/
@[simp]
theorem plethysmMonoidAlgebra_of_stablePsum (P : MonoidAlgebra ℤ N) {n : ℕ} (hn : n ≠ 0) :
    plethysmMonoidAlgebra A P (DirectSum.of _ n (stablePsum A hn)) =
      ∑ u ∈ P.coeff.support, P.coeff u • of A N u ^ n := by
  rw [← stableSymmetricMap_stablePsum (algebraMap ℤ A), ← map_of,
    plethysmMonoidAlgebra_map_algebraMap, plethysm_of_stablePsum, lineMonomial_adams hn]
  simp [of_apply]

/-- **The generating series of the `hₙ[P]`** is `∏_u (1 - [u] t) ^ (-c_u)`, the product over the
support of `P = ∑ c_u [u]`. -/
theorem hsymmSeriesHom_plethysmMonoidAlgebra (P : MonoidAlgebra ℤ N) :
    hsymmSeriesHom A (MonoidAlgebra A N) (toConv (plethysmMonoidAlgebra A P)) =
      ∏ u ∈ P.coeff.support, rescale (-of A N u) (binomialSeries _ (-P.coeff u)) := by
  have h : hsymmSeriesHom A (MonoidAlgebra A N) (toConv (plethysmMonoidAlgebra A P)) =
      (rescale (-1) ((lineMonomial (binomial ℤ) N).totalSeries (-P))).map
        (mapRingHom N (algebraMap ℤ A)) := by
    ext n
    simp [coeff_rescale]
  simp only [h, totalSeries_lineMonomial_binomial_int, map_prod, coeff_neg, Finsupp.support_neg]
  refine prod_congr rfl fun u _ => ?_
  rw [rescale_rescale, map_rescale_binomialSeries]
  simp [of_apply]

/-- **The generating series of the `eₙ[P]`** is `∏_u (1 + [u] t) ^ c_u`, the product over the
support of `P = ∑ c_u [u]`. -/
theorem mk_plethysmMonoidAlgebra_of_stableEsymm (P : MonoidAlgebra ℤ N) :
    PowerSeries.mk (fun n => plethysmMonoidAlgebra A P (DirectSum.of _ n (stableEsymm A n))) =
      ∏ u ∈ P.coeff.support, rescale (of A N u) (binomialSeries _ (P.coeff u)) := by
  have h : PowerSeries.mk
      (fun n => plethysmMonoidAlgebra A P (DirectSum.of _ n (stableEsymm A n))) =
      ((lineMonomial (binomial ℤ) N).totalSeries P).map (mapRingHom N (algebraMap ℤ A)) := by
    ext n
    simp
  rw [h, totalSeries_lineMonomial_binomial_int, map_prod]
  refine prod_congr rfl fun u _ => ?_
  rw [map_rescale_binomialSeries]
  simp [of_apply]

/-- **The plethysm with a sum of monomials is evaluation**: `f[[l₀] + ⋯ + [l_(d-1)]]` is the value
of `f` at `([l₀], …, [l_(d-1)])`. An element `P = ∑ c_u [u]` of `ℤ[N]` with every multiplicity
`c_u` nonnegative is such a sum, for a family `l` in which each letter `u` occurs `c_u` times. -/
theorem plethysmMonoidAlgebra_sum_of {d : ℕ} (l : Fin d → N) :
    plethysmMonoidAlgebra A (∑ i, of ℤ N (l i)) = eval A fun i => of A N (l i) := by
  refine algHom_ext fun r => ?_
  -- compute both sides from the evaluation over `ℤ` given by `plethysm_sum_of_isLine`
  rw [← stableSymmetricMap_stableEsymm (algebraMap ℤ A), ← map_of,
    plethysmMonoidAlgebra_map_algebraMap,
    plethysm_sum_of_isLine _ fun i => isLine_lineMonomial_of isLine_binomial_one (l i)]
  rw [eval_apply, eval_apply, specialization_map,
    MvPolynomial.map_aeval_eq_aeval_map (algebraMap ℤ A) _ (RingHom.ext_int _ _)]
  simp [of_apply]

/-- **Plethysm with an integral polynomial is plethysm by its monomials**: for `p = ∑ cₛ xˢ` in
`ℤ[σ]` with the line-monomial structure, `f[p]` is `f[∑ cₛ [xˢ]]` in the monoid algebra of the
monomials. -/
theorem toMultiplicative_plethysm_mvPolynomial {σ : Type*} (p : MvPolynomial σ ℤ)
    (f : SymmetricFunction ℤ) :
    -- `MvPolynomial σ ℤ` is defined as `AddMonoidAlgebra ℤ (σ →₀ ℕ)`, so `toMultiplicative`
    -- applies to `p` directly
    AddMonoidAlgebra.toMultiplicative ℤ (σ →₀ ℕ) (plethysm ℤ (mvPolynomial (binomial ℤ) σ) p f) =
      plethysmMonoidAlgebra ℤ (AddMonoidAlgebra.toMultiplicative ℤ (σ →₀ ℕ) p) f := by
  -- `toMultiplicative` sends the monomial `xˢ` to the line element `[s]`; the cast to a ring hom
  -- on `MvPolynomial σ ℤ` and the rewrite by `single_eq_monomial` use the same unfolding
  have h := (mvPolynomialHomOfIsLine (Λ' := lineMonomial (binomial ℤ) (Multiplicative (σ →₀ ℕ)))
    (AddMonoidAlgebra.toMultiplicative ℤ (σ →₀ ℕ) : MvPolynomial σ ℤ →+* _) fun s => by
      simpa [← MvPolynomial.single_eq_monomial, of_apply] using
        isLine_lineMonomial_of isLine_binomial_one (Multiplicative.ofAdd s)).map_plethysm_int p f
  rw [coe_mvPolynomialHomOfIsLine] at h
  rw [plethysmMonoidAlgebra_int]
  exact h

end SymmetricFunction

end TauCeti
