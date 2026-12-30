/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Lex
public import TauCeti.Data.Finset.Sort
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
public import TauCeti.RingTheory.Trace.WeightedHermiteQuery

/-!
# Multiplication tables of finite polynomial quotients from normal forms

Let `G` be a Gröbner basis of an ideal `I` of `MvPolynomial σ R` whose nonzero members have unit
leading coefficients, and suppose that `I` has finitely many standard monomials, so that the
quotient `MvPolynomial σ R ⧸ I` is a finite free `R`-module with the standard monomial basis
`MonomialOrder.IsGroebnerBasis.basisQuotient`. For a linearly ordered set of variables, this file
indexes that basis by `Fin N`, listing the standard monomials in increasing lexicographic order of
their exponent vectors, and reads off the multiplication table of the quotient in this basis from
normal forms: the unit vector holds the coefficients of the normal form of `1`, and the structure
constant `c[i, j, k]` is the coefficient of the `k`-th standard monomial in the normal form of the
product of the `i`-th and the `j`-th. The coordinates of the class of any polynomial are the
coefficients of its normal form, or equally of any remainder on division by `G`.

The weighted Hermite matrices of the quotient, and hence its Tarski queries, are thus computed
from normal forms with respect to `G` alone. Over an ordered field `K`, the table query at the
normal form of `g` is the sum of the signs of `g` at the points of `I` in any real closed field
containing `K` as an ordered subfield.

## Main definitions

* `MonomialOrder.standardMonomialsLexEquiv m hfin`: the increasing enumeration, in the
  lexicographic order of exponents, of a finite set of standard monomials.
* `MonomialOrder.IsGroebnerBasis.basisQuotientLex`: the standard monomial basis of the quotient,
  indexed by `Fin N` in lexicographic order.
* `MonomialOrder.IsGroebnerBasis.multiplicationTable`: the multiplication table read off from
  normal forms.

## Main results

* `MonomialOrder.strictMono_standardMonomialsLexEquiv`: the enumeration is increasing for the
  lexicographic order.
* `MonomialOrder.standardMonomialsLexEquiv_unique`: it is the only such enumeration.
* `MonomialOrder.IsGroebnerBasis.basisQuotientLex_repr_mk`,
  `MonomialOrder.IsGroebnerBasis.basisQuotientLex_repr_mk_of_isRemainder`: the coordinates of a
  class are the coefficients of the normal form, or of any remainder, of a representative.
* `MonomialOrder.IsGroebnerBasis.represents_multiplicationTable`: the table represents the
  lexicographically indexed basis.
* `MonomialOrder.IsGroebnerBasis.tarskiQuery_multiplicationTable`: the table query at the normal
  form of `g` sums the signs of `g` over the real points of `I`.

## References

* S. Basu, R. Pollack, M.-F. Roy,
  [*Algorithms in Real Algebraic Geometry*](https://doi.org/10.1007/3-540-33099-2),
  2nd ed., Springer, 2006. Algorithms 12.4–12.5, pp. 453–454, for the multiplication table of a
  zero-dimensional quotient from normal forms, and Algorithm 12.7, p. 455, for the Tarski query
  computed from it.
-/

public section

open MvPolynomial

namespace MonomialOrder

variable {σ : Type*} [LinearOrder σ] {m : MonomialOrder σ}

section CommSemiring

variable {R : Type*} [CommSemiring R] {I : Ideal (MvPolynomial σ R)}

variable (m) in
/-- The increasing enumeration of a finite set of standard monomials of `I` in the lexicographic
order of their exponent vectors (`MonomialOrder.strictMono_standardMonomialsLexEquiv`). -/
noncomputable def standardMonomialsLexEquiv (hfin : (m.standardMonomials I).Finite) :
    Fin hfin.toFinset.card ≃ m.standardMonomials I :=
  hfin.toFinset.lexEquivOfFin.trans (Equiv.subtypeEquivRight fun _ ↦ hfin.mem_toFinset)

/-- The `i`-th standard monomial in lexicographic order is the `i`-th entry of the lexicographic
enumeration `Finset.lexEquivOfFin` of the finset of standard monomials. -/
theorem coe_standardMonomialsLexEquiv (hfin : (m.standardMonomials I).Finite)
    (i : Fin hfin.toFinset.card) :
    (m.standardMonomialsLexEquiv hfin i : σ →₀ ℕ) = hfin.toFinset.lexEquivOfFin i :=
  (rfl)

/-- The enumeration of the standard monomials is increasing for the lexicographic order of
exponents. -/
theorem strictMono_standardMonomialsLexEquiv (hfin : (m.standardMonomials I).Finite) :
    StrictMono fun i ↦ toLex (m.standardMonomialsLexEquiv hfin i : σ →₀ ℕ) := by
  simpa only [coe_standardMonomialsLexEquiv] using hfin.toFinset.strictMono_lexEquivOfFin

/-- Any enumeration of the standard monomials by `Fin N` that is increasing for the lexicographic
order of exponents is `MonomialOrder.standardMonomialsLexEquiv`. -/
theorem standardMonomialsLexEquiv_unique (hfin : (m.standardMonomials I).Finite)
    {f : Fin hfin.toFinset.card → σ →₀ ℕ} (hfs : ∀ i, f i ∈ m.standardMonomials I)
    (hf : StrictMono fun i ↦ toLex (f i)) :
    f = fun i ↦ (m.standardMonomialsLexEquiv hfin i : σ →₀ ℕ) := by
  simpa only [coe_standardMonomialsLexEquiv] using
    Finset.lexEquivOfFin_unique (fun i ↦ hfin.mem_toFinset.2 (hfs i)) hf

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] {I : Ideal (MvPolynomial σ R)} {G : Set (MvPolynomial σ R)}
  (h : m.IsGroebnerBasis G I) (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
  (hfin : (m.standardMonomials I).Finite)

/-- **The lexicographic standard monomial basis.** For a Gröbner basis of `I` whose nonzero
members have unit leading coefficients and finitely many standard monomials, the standard monomial
basis of `MvPolynomial σ R ⧸ I`, indexed by `Fin N` in increasing lexicographic order of the
exponents. -/
noncomputable def IsGroebnerBasis.basisQuotientLex :
    Module.Basis (Fin hfin.toFinset.card) R (MvPolynomial σ R ⧸ I) :=
  (h.basisQuotient hG).reindex (m.standardMonomialsLexEquiv hfin).symm

/-- The `i`-th vector of the lexicographic standard monomial basis is the class of the `i`-th
standard monomial. -/
@[simp]
theorem IsGroebnerBasis.basisQuotientLex_apply (i : Fin hfin.toFinset.card) :
    h.basisQuotientLex hG hfin i =
      Ideal.Quotient.mk I (monomial (m.standardMonomialsLexEquiv hfin i : σ →₀ ℕ) 1) := by
  simp [basisQuotientLex]

/-- The coordinates of a class in the lexicographic standard monomial basis are the coefficients
of the normal form of any representative. -/
@[simp]
theorem IsGroebnerBasis.basisQuotientLex_repr_mk (f : MvPolynomial σ R)
    (i : Fin hfin.toFinset.card) :
    (h.basisQuotientLex hG hfin).repr (Ideal.Quotient.mk I f) i =
      (h.normalForm hG f).coeff (m.standardMonomialsLexEquiv hfin i) := by
  simp [basisQuotientLex]

/-- The coordinates of the class of `f` in the lexicographic standard monomial basis are the
coefficients of any remainder of `f` on division by the Gröbner basis. -/
theorem IsGroebnerBasis.basisQuotientLex_repr_mk_of_isRemainder {f r : MvPolynomial σ R}
    (hr : m.IsRemainder f G r) (i : Fin hfin.toFinset.card) :
    (h.basisQuotientLex hG hfin).repr (Ideal.Quotient.mk I f) i =
      r.coeff (m.standardMonomialsLexEquiv hfin i) := by
  rw [h.basisQuotientLex_repr_mk, ← (h.isRemainder_iff_eq_normalForm hG).1 hr]

/-- **The multiplication table from normal forms.** In the lexicographic standard monomial basis,
the unit vector consists of the coefficients of the normal form of `1`, and the structure constant
`product i j k` is the coefficient of the `k`-th standard monomial in the normal form of the
product of the `i`-th and the `j`-th standard monomials
(`MonomialOrder.IsGroebnerBasis.represents_multiplicationTable`). -/
noncomputable def IsGroebnerBasis.multiplicationTable :
    TauCeti.MultiplicationTable R hfin.toFinset.card where
  unit k := (h.normalForm hG 1).coeff (m.standardMonomialsLexEquiv hfin k)
  product i j k := (h.normalForm hG
      (monomial ((m.standardMonomialsLexEquiv hfin i : σ →₀ ℕ) +
        (m.standardMonomialsLexEquiv hfin j : σ →₀ ℕ)) 1)).coeff
    (m.standardMonomialsLexEquiv hfin k)

/-- The unit vector of the table consists of the coefficients of the normal form of `1`. -/
@[simp]
theorem IsGroebnerBasis.multiplicationTable_unit (k : Fin hfin.toFinset.card) :
    (h.multiplicationTable hG hfin).unit k =
      (h.normalForm hG 1).coeff (m.standardMonomialsLexEquiv hfin k) :=
  (rfl)

/-- The structure constants of the table are the coefficients of the normal forms of the products
of two standard monomials. -/
@[simp]
theorem IsGroebnerBasis.multiplicationTable_product (i j k : Fin hfin.toFinset.card) :
    (h.multiplicationTable hG hfin).product i j k =
      (h.normalForm hG (monomial ((m.standardMonomialsLexEquiv hfin i : σ →₀ ℕ) +
        (m.standardMonomialsLexEquiv hfin j : σ →₀ ℕ)) 1)).coeff
          (m.standardMonomialsLexEquiv hfin k) :=
  (rfl)

/-- The multiplication table read off from normal forms represents the lexicographic standard
monomial basis. -/
theorem IsGroebnerBasis.represents_multiplicationTable :
    (h.multiplicationTable hG hfin).Represents (h.basisQuotientLex hG hfin) := by
  refine TauCeti.MultiplicationTable.represents_iff.2 ⟨fun k ↦ ?_, fun i j k ↦ ?_⟩
  · rw [← map_one (Ideal.Quotient.mk I), h.basisQuotientLex_repr_mk,
      h.multiplicationTable_unit]
  · rw [h.basisQuotientLex_apply, h.basisQuotientLex_apply, ← map_mul, monomial_mul_monomial,
      one_mul, h.basisQuotientLex_repr_mk, h.multiplicationTable_product]

end CommRing

/-- **The Tarski query from normal forms.** Let `G` be a Gröbner basis of an ideal `I` of
`MvPolynomial σ K` over an ordered field `K`, with finitely many standard monomials, and let `R`
be a real closed field containing `K` as an ordered subfield. The table query of the multiplication
table read off from normal forms, at the coefficients of the normal form of `g`, is the sum of the
signs of `g` at the points of `I` over `R`. -/
theorem IsGroebnerBasis.tarskiQuery_multiplicationTable {K R : Type*} [Field K] [LinearOrder K]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [Algebra K R]
    (hKR : StrictMono (algebraMap K R)) {I : Ideal (MvPolynomial σ K)}
    {G : Set (MvPolynomial σ K)} (h : m.IsGroebnerBasis G I)
    (hfin : (m.standardMonomials I).Finite) (g : MvPolynomial σ K) :
    (h.multiplicationTable (fun _ _ ↦ m.isUnit_leadingCoeff.2) hfin).tarskiQuery
        (fun k ↦ (h.normalForm (fun _ _ ↦ m.isUnit_leadingCoeff.2) g).coeff
          (m.standardMonomialsLexEquiv hfin k)) =
      ∑ᶠ a : MvPolynomial.zeroLocus R I, (SignType.sign (aeval a.val g) : ℤ) := by
  simp only [← h.basisQuotientLex_repr_mk _ hfin]
  rw [TauCeti.MultiplicationTable.tarskiQuery_eq_weightedHermiteQuery _ _
    (h.represents_multiplicationTable _ hfin)]
  exact TauCeti.weightedHermiteQuery_mk_eq_finsum_zeroLocus hKR I _ g

end MonomialOrder
