/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.CrossingWord.Basic
public import Mathlib.LinearAlgebra.StdBasis

import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Independence of polynomial–crossing normal forms

The operator `polynomialCrossingWordTerm F ω c p` selects the polynomial summand with
source colours `c`, multiplies by `p`, applies the crossings of `ω`, and places the result
in the summand with colours `c ∘ (wordProd ω)⁻¹`. Thus it is the operator of a normal form
`ψ_ω p(y) e(c)`, with the polynomial on the right of the crossings.

For the ordered factors `Parameters.crossingFactor` of a parameter family, these operators,
with one reduced word for each permutation and monomials for `p`,
are linearly independent over any commutative coefficient ring.
The reduced words may be chosen separately for each source sequence. This is the operator
independence needed to turn reduced-crossing spanning into the quiver Hecke basis theorem.
The statement concerns the explicit operators; identifying them with the action of the
presented algebra is separate.

The proof uses uniqueness of right polynomial coefficients from
`Parameters.sum_polynomialCrossingWord_mul_eq_zero_iff`. Testing on a single source
summand separates the colours, and summing the output components recovers that uniqueness
statement. No division or nonzero-ring hypothesis is used.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3, Propositions 3.7–3.8.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
-/

public section

noncomputable section

namespace TauCeti.KLR

open _root_.MvPolynomial

variable {I k : Type*} [CommRing k] {n : ℕ}

/-- A polynomial on a single source summand, followed by a word of crossings.
The polynomial argument is linear over the coefficient ring. -/
def polynomialCrossingWordTerm [DecidableEq I] (F : I → I → MvPolynomial (Fin 2) k)
    (ω : List (Fin (n - 1))) (c : Fin n → I) :
    MvPolynomial (Fin n) k →ₗ[k]
      Module.End k ((Fin n → I) → MvPolynomial (Fin n) k) :=
  (LinearMap.compRight k
    ((LinearMap.single k (fun _ : Fin n → I => MvPolynomial (Fin n) k)
      (c ∘ (((permCoxeterSystem n).wordProd ω)⁻¹ : Equiv.Perm (Fin n)))).comp
        (polynomialCrossingWord F ω c))).comp
    ((LinearMap.lcomp k _ (LinearMap.proj c)).comp
      (LinearMap.mul k (MvPolynomial (Fin n) k)))

/-- The output is supported on the transported source sequence. -/
@[simp]
theorem polynomialCrossingWordTerm_apply [DecidableEq I] (F : I → I → MvPolynomial (Fin 2) k)
    (ω : List (Fin (n - 1))) (c : Fin n → I) (p : MvPolynomial (Fin n) k)
    (f : (Fin n → I) → MvPolynomial (Fin n) k) :
    polynomialCrossingWordTerm F ω c p f =
      Pi.single (c ∘ (((permCoxeterSystem n).wordProd ω)⁻¹ : Equiv.Perm (Fin n)))
        (polynomialCrossingWord F ω c (p * f c)) := (rfl)

private def crossingWordExpansion [DecidableEq I]
    (F : I → I → MvPolynomial (Fin 2) k)
    (ω : (Fin n → I) → Equiv.Perm (Fin n) → List (Fin (n - 1))) :
    ((Fin n → I) →₀ (Equiv.Perm (Fin n) → MvPolynomial (Fin n) k)) →ₗ[k]
      Module.End k ((Fin n → I) → MvPolynomial (Fin n) k) :=
  Finsupp.lsum k fun c => LinearMap.lsum k _ k
    (fun w => polynomialCrossingWordTerm F (ω c w) c)

private theorem crossingWordExpansion_single [DecidableEq I]
    (F : I → I → MvPolynomial (Fin 2) k)
    (ω : (Fin n → I) → Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (g : (Fin n → I) →₀ (Equiv.Perm (Fin n) → MvPolynomial (Fin n) k))
    (c : Fin n → I) (f : MvPolynomial (Fin n) k) :
    crossingWordExpansion F ω g (Pi.single c f) =
      ∑ w, Pi.single (c ∘ (((permCoxeterSystem n).wordProd (ω c w))⁻¹ : Equiv.Perm (Fin n)))
        (polynomialCrossingWord F (ω c w) c (g c w * f)) := by
  classical
  let : IsZeroApply (Module.End k ((Fin n → I) → MvPolynomial (Fin n) k)) := {}
  let : IsAddApply (Module.End k ((Fin n → I) → MvPolynomial (Fin n) k)) := {}
  rw [crossingWordExpansion, Finsupp.lsum_apply,
    Finsupp.sum_apply]
  rw [Finsupp.sum_eq_single c]
  · simp only [LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, polynomialCrossingWordTerm_apply, Pi.single_eq_same]
  · intro c' _ hc
    simp [LinearMap.lsum_apply, polynomialCrossingWordTerm_apply, Pi.single_eq_of_ne hc]
  · simp

private theorem crossingWordExpansion_injective [DecidableEq I]
    {A : SymmetrizableDatum I} (P : Parameters A k) (F : I → I → MvPolynomial (Fin 2) k)
    (hF : ∀ i j, i ≠ j → F i j * rename (Equiv.swap 0 1) (F j i) = P.Q i j)
    (ω : (Fin n → I) → Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ c w, (permCoxeterSystem n).IsReduced (ω c w))
    (hprod : ∀ c w, (permCoxeterSystem n).wordProd (ω c w) = w) :
    Function.Injective (crossingWordExpansion F ω) := by
  classical
  apply (crossingWordExpansion F ω).ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro g hg
  apply Finsupp.ext
  intro c
  funext w
  apply (P.sum_polynomialCrossingWord_mul_eq_zero_iff F hF
    (ω c) (hω c) (hprod c) c (g c)).mp ?_ w
  intro f
  let targets : Finset (Fin n → I) :=
    Finset.univ.image fun w : Equiv.Perm (Fin n) => c ∘ (w⁻¹ : Equiv.Perm (Fin n))
  have h := congrArg (fun T : Module.End k ((Fin n → I) → MvPolynomial (Fin n) k) =>
    ∑ j ∈ targets, T (Pi.single c f) j) hg
  simp only [crossingWordExpansion_single, Finset.sum_apply, hprod,
    LinearMap.zero_apply, Pi.zero_apply, Finset.sum_const_zero] at h
  rw [Finset.sum_comm] at h
  simpa [targets] using h

/-- For any factorization of the parameter polynomials, monomials on source summands followed by
crossings are independent as operators, with one chosen reduced expression for each permutation
and source sequence. -/
theorem Parameters.linearIndependent_polynomialCrossingWordTerm [DecidableEq I]
    {A : SymmetrizableDatum I} (P : Parameters A k) (F : I → I → MvPolynomial (Fin 2) k)
    (hF : ∀ i j, i ≠ j → F i j * rename (Equiv.swap 0 1) (F j i) = P.Q i j)
    (ω : (Fin n → I) → Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ c w, (permCoxeterSystem n).IsReduced (ω c w))
    (hprod : ∀ c w, (permCoxeterSystem n).wordProd (ω c w) = w) :
    LinearIndependent k (fun b : Σ _ : Fin n → I, Σ _ : Equiv.Perm (Fin n), Fin n →₀ ℕ =>
      polynomialCrossingWordTerm F (ω b.1 b.2.1) b.1
        (monomial b.2.2 1)) := by
  classical
  let B := Finsupp.basis fun _ : Fin n → I =>
    Pi.basis fun _ : Equiv.Perm (Fin n) => MvPolynomial.basisMonomials (Fin n) k
  have h := B.linearIndependent.map' (crossingWordExpansion F ω)
    (LinearMap.ker_eq_bot.mpr (crossingWordExpansion_injective P F hF ω hω hprod))
  convert h using 1
  funext b
  simp only [B, Function.comp_apply, Finsupp.coe_basis, Pi.basis_apply,
    MvPolynomial.coe_basisMonomials, crossingWordExpansion, Finsupp.lsum_single,
    LinearMap.lsum_piSingle]

end TauCeti.KLR
