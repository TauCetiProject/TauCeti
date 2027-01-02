/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced.Basic
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Radical membership by Gröbner bases

Let `I` be an ideal of `MvPolynomial σ R` and `f` a polynomial. Adjoining the variable `X none`,
`f` lies in the radical of `I` exactly when the ideal `I + (f X_none - 1)` is the unit ideal
(`Ideal.mem_radical_iff_map_rename_some_sup_span_eq_top`). Over a nontrivial ring a reduced monic
Gröbner basis of the unit ideal is `{1}`, so a reduced monic Gröbner basis of the auxiliary ideal,
for any monomial order, decides membership in the radical. Over a field such a basis exists and is
unique (`MonomialOrder.existsUnique_isReducedGroebnerBasis`).

## Main results

* `MonomialOrder.IsReducedGroebnerBasis.eq_singleton_one_iff_mem_radical`: a reduced monic Gröbner
  basis of `I + (f X_none - 1)` is `{1}` exactly when `f` lies in the radical of `I`.

## References

* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, Chapter 4, §2,
  Proposition 8 and the radical membership algorithm, pp. 184–185.
-/

public section

open MvPolynomial

namespace MonomialOrder

/-- **The radical membership test.** Over a nontrivial ring, a reduced monic Gröbner basis of
`I + (f X_none - 1)`, for any monomial order, is `{1}` exactly when `f` lies in the radical
of `I`. -/
theorem IsReducedGroebnerBasis.eq_singleton_one_iff_mem_radical {σ R : Type*} [CommRing R]
    [Nontrivial R] {m : MonomialOrder (Option σ)} {G : Set (MvPolynomial (Option σ) R)}
    {I : Ideal (MvPolynomial σ R)} {f : MvPolynomial σ R}
    (hG : m.IsReducedGroebnerBasis G
      (I.map (rename (R := R) (σ := σ) some) ⊔ Ideal.span {rename some f * X none - 1})) :
    G = {1} ↔ f ∈ I.radical := by
  rw [hG.eq_singleton_one_iff, Ideal.mem_radical_iff_map_rename_some_sup_span_eq_top]

end MonomialOrder
