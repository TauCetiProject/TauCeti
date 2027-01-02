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
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Monomial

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

For `g = hₘ` the monomials of degree `m` each occur once, so `hₙ[hₘ]` is, in `d` variables, `hₙ`
evaluated at the monomials of degree `m` in `x₀, …, x_(d-1)`. Its monomial coordinate at `m_γ`
is therefore the number of multisets of `n` multisets of `m` letters in which each letter `i`
occurs `γᵢ` times in total.

## Main results

* `TauCeti.SymmetricFunction.specialization_plethysm`: the specialization of `f[g]` to `d`
  variables is the plethysm of `f` with the specialization of `g`, for the line-monomial structure
  on `A[x₀, …, x_(d-1)]`.
* `TauCeti.SymmetricFunction.toMultiplicative_specialization_plethysm`: the same over `ℤ`, written
  as the plethysm `f[P]` by monomials with `P` the specialization of `g`.
* `TauCeti.SymmetricFunction.specialization_plethysm_of_specialization_eq_sum_monomial`: if `g` in
  `d` variables is a sum of monomials with coefficient `1`, then `f[g]` in `d` variables is `f` at
  those monomials.
* `TauCeti.SymmetricFunction.monomialBasis_repr_plethysm_nonneg`: if `f` and `g` have nonnegative
  monomial coordinates, then so has `f[g]`.
* `TauCeti.SymmetricFunction.specialization_plethysm_stableHsymm_of_stableHsymm`: `hₙ[hₘ]` in `d`
  variables is `hₙ` at the monomials of degree `m`.
* `TauCeti.SymmetricFunction.monomialBasis_repr_plethysm_stableHsymm_of_stableHsymm`: the monomial
  coordinates of `hₙ[hₘ]` count multisets of `n` multisets of `m` letters.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Appendix 2 to Chapter 7, p. 447.
* `TauCeti.SymmetricFunction.specialization_plethysm_of_specialization_eq_sum_monomial` is adapted
  from `EnumerativeCombinatorics.restrictC_plethysm_eq_aeval` in
  `EnumerativeCombinatorics/GLRepresentation/CompositionPlethysm.lean` of
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa (Apache-2.0, by Colin Defant). There the coefficients
  are rational and the proof expands `f` in power sums; here they lie in a pre-λ ring and the
  proof uses the λ-operations.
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

/-- **Plethysm by a sum of monomials**: if `g`, specialized to `d` variables, is a sum of monomials
`xˢ⁽¹⁾ + ⋯ + xˢ⁽ᵏ⁾` with coefficient `1`, then `f[g]`, specialized to `d` variables, is
`f(xˢ⁽¹⁾, …, xˢ⁽ᵏ⁾)`. This holds over any pre-λ ring in which `1` is a line element, such as `ℤ`
with the binomial structure (`TauCeti.PreLambdaStructure.isLine_binomial_one`). -/
theorem specialization_plethysm_of_specialization_eq_sum_monomial {A : Type*} [CommRing A]
    {Λ : PreLambdaStructure A} (h1 : Λ.IsLine 1) {d k : ℕ} {g : SymmetricFunction A}
    {s : Fin k → Fin d →₀ ℕ} (hg : specialization A d g = ∑ j, monomial (s j) 1)
    (f : SymmetricFunction A) :
    specialization A d (plethysm A (symmetricFunction Λ) g f) =
      aeval (fun j => monomial (s j) 1) (specialization A k f : MvPolynomial (Fin k) A) := by
  rw [specialization_plethysm, hg,
    plethysm_sum_of_isLine _ fun j => isLine_mvPolynomial_monomial_one h1 (s j),
    eval_apply]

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
    rw [specialization_plethysm_of_specialization_eq_sum_monomial isLine_binomial_one hs, ← hq,
      map_aeval_eq_aeval_map_map]
    simp_rw [map_monomial, map_one]
  rw [h]
  exact mem_range_map_natCast_iff.1 ⟨_, rfl⟩

/-- **`hₙ[hₘ]` in finite alphabets**: the specialization of `hₙ[hₘ]` to `d` variables is `hₙ`
evaluated at the monomials of degree `m` in `x₀, …, x_(d-1)`, each once, indexed by the multisets
of `m` letters. -/
theorem specialization_plethysm_stableHsymm_of_stableHsymm (d m n : ℕ) :
    specialization ℤ d (plethysm ℤ (symmetricFunction (binomial ℤ))
        (DirectSum.of _ m (stableHsymm ℤ m)) (DirectSum.of _ n (stableHsymm ℤ n))) =
      aeval (fun s : Sym (Fin d) m => ((s : Multiset (Fin d)).map X).prod)
        (hsymm (Sym (Fin d) m) ℤ n) := by
  -- the alphabet of `hₘ` in `d` variables consists of the monomials of degree `m`, each once
  rw [specialization_plethysm, specialization_of, coe_stableSymmetricProj_stableHsymm,
    hsymm.eq_1 (Fin d), plethysm_sum_of_stableHsymm_of_isLine _ fun s => ?_]
  · simp only [Sym.val_eq_coe]
  · rw [prod_map_X_eq_monomial]
    exact isLine_mvPolynomial_monomial_one isLine_binomial_one _

/-- **The monomial coordinates of `hₙ[hₘ]` count multisets of multisets**: for a partition `γ` of
any size and any `d` at least its number of parts, the coordinate of `hₙ[hₘ]` at `m_γ` is the number
of multisets of `n` multisets of `m` letters from `Fin d` in which each letter `i` occurs `γᵢ`
times in total. In particular it is zero unless `γ` is a partition of `m * n`. -/
theorem monomialBasis_repr_plethysm_stableHsymm_of_stableHsymm (m n : ℕ) {k : ℕ}
    (γ : k.Partition) {d : ℕ} (hd : γ.parts.card ≤ d) :
    (monomialBasis ℤ).repr (plethysm ℤ (symmetricFunction (binomial ℤ))
        (DirectSum.of _ m (stableHsymm ℤ m)) (DirectSum.of _ n (stableHsymm ℤ n))) ⟨k, γ⟩ =
      Nat.card {t : Sym (Sym (Fin d) m) n //
        Multiset.toFinsupp ((t : Multiset (Sym (Fin d) m)).bind (↑)) =
          rowLenWeight d (YoungDiagram.ofPartition γ)} := by
  rw [monomialBasis_repr_eq_coeff_specialization _ ⟨k, γ⟩ hd,
    specialization_plethysm_stableHsymm_of_stableHsymm, coeff_aeval_hsymm_prod_map_X]

end SymmetricFunction

end TauCeti
