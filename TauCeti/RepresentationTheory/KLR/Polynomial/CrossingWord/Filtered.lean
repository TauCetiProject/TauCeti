/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.CrossingWord.Basic
public import TauCeti.RepresentationTheory.KLR.CrossingDegree
public import TauCeti.RepresentationTheory.KLR.Polynomial.Symbols

/-!
# Filtered polynomial crossing words and their symbols

For filtered parameters, a crossing word respects the shifted polynomial filtration,
with degree equal to its colour-tracking word degree. On the top component its action
is the crossing word for the homogeneous part of the parameters, applied to the top
input component. This holds on arbitrary filtered representatives, including words
with repeated crossings and negative degrees from equal colours.

These identities identify the operators on associated graded polynomial summands with
the homogeneous polynomial action. They provide the word-level comparison used for
the homogeneous degeneration of a quiver Hecke algebra. No reducedness, field or
nonzero-ring assumption is needed.

The operators and their colour tracking are `polynomialCrossingWord` from
`TauCeti.RepresentationTheory.KLR.Polynomial.CrossingWord.Basic`; the homogeneous
degree calculation is in the adjacent `Grading` module.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2–3.2.3.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum
  groups I*, §2.3.
-/

public section

noncomputable section

namespace TauCeti.KLR.Parameters

open _root_.MvPolynomial BraidGroup

variable {I k : Type*} [LinearOrder I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

/-- Every polynomial crossing word respects the shifted filtration with its
colour-tracking word degree. The word need not be reduced. -/
theorem IsFiltered.polynomialCrossingWord_mem_polynomialFiltration (hP : P.IsFiltered)
    (ω : List (Fin (n - 1))) (c : Fin n → I) {d : ℤ} {f : MvPolynomial (Fin n) k}
    (hf : f ∈ polynomialFiltration A c d) :
    polynomialCrossingWord P.crossingFactor ω c f ∈
      polynomialFiltration A (c ∘ ⇑((permCoxeterSystem n).wordProd ω)⁻¹)
        (d + A.wordDegree ω c) := by
  induction ω with
  | nil => simpa using hf
  | cons r ω ih =>
    have h := hP.polynomialCrossing_mem_polynomialFiltration
      (c ∘ ⇑((permCoxeterSystem n).wordProd ω)⁻¹)
      (Fin.covBy_of_val_add_one_eq (by simp) : strand r ⋖ strandSucc r) ih
    have hcolours : c ∘ ⇑((permCoxeterSystem n).wordProd (r :: ω))⁻¹ =
        (c ∘ ⇑((permCoxeterSystem n).wordProd ω)⁻¹) ∘
          Equiv.swap (strand r) (strandSucc r) := by
      simp only [CoxeterSystem.wordProd_cons, mul_inv_rev, permCoxeterSystem_simple,
        Equiv.Perm.coe_mul, transposition_eq_swap, Equiv.swap_inv, Function.comp_assoc]
    rw [polynomialCrossingWord_cons, mul_apply_eq_comp, hcolours]
    simp only [Function.comp_apply] at h
    convert h using 2
    rw [SymmetrizableDatum.wordDegree_cons,
      SymmetrizableDatum.crossingDegree_eq_neg_symmetrizer_mul_cartan]
    ring

/-- The top component of a filtered crossing word is its homogeneous-parameter
operator on the top input component. Lower terms of both the parameters and the
input disappear, including for non-reduced words and negative output degrees. -/
theorem IsFiltered.coe_decompose_polynomialGrade_polynomialCrossingWord
    (hP : P.IsFiltered) (ω : List (Fin (n - 1))) (c : Fin n → I)
    {d : ℤ} {f : MvPolynomial (Fin n) k} (hf : f ∈ polynomialFiltration A c d) :
    (DirectSum.decompose
        (polynomialGrade A (c ∘ ⇑((permCoxeterSystem n).wordProd ω)⁻¹))
        (polynomialCrossingWord P.crossingFactor ω c f) (d + A.wordDegree ω c) :
          MvPolynomial (Fin n) k) =
      polynomialCrossingWord P.homogeneousPart.crossingFactor ω c
        (DirectSum.decompose (polynomialGrade A c) f d : MvPolynomial (Fin n) k) := by
  induction ω with
  | nil => simp [Equiv.Perm.one_def]
  | cons r ω ih =>
    have h := hP.coe_decompose_polynomialGrade_polynomialCrossing
      (c ∘ ⇑((permCoxeterSystem n).wordProd ω)⁻¹)
      (Fin.covBy_of_val_add_one_eq (by simp) : strand r ⋖ strandSucc r)
      (hP.polynomialCrossingWord_mem_polynomialFiltration ω c hf)
    rw [ih] at h
    have hcolours : c ∘ ⇑((permCoxeterSystem n).wordProd (r :: ω))⁻¹ =
        (c ∘ ⇑((permCoxeterSystem n).wordProd ω)⁻¹) ∘
          Equiv.swap (strand r) (strandSucc r) := by
      simp only [CoxeterSystem.wordProd_cons, mul_inv_rev, permCoxeterSystem_simple,
        Equiv.Perm.coe_mul, transposition_eq_swap, Equiv.swap_inv, Function.comp_assoc]
    rw [polynomialCrossingWord_cons, polynomialCrossingWord_cons,
      mul_apply_eq_comp, mul_apply_eq_comp, hcolours]
    simp only [Function.comp_apply] at h
    have hd : d + A.wordDegree (r :: ω) c = d + A.wordDegree ω c -
        (A.symmetrizer (c (((permCoxeterSystem n).wordProd ω)⁻¹ (strand r))) : ℤ) *
          A.cartan (c (((permCoxeterSystem n).wordProd ω)⁻¹ (strand r)))
            (c (((permCoxeterSystem n).wordProd ω)⁻¹ (strandSucc r))) := by
      rw [SymmetrizableDatum.wordDegree_cons,
        SymmetrizableDatum.crossingDegree_eq_neg_symmetrizer_mul_cartan]
      ring
    rw [hd]
    exact h

end TauCeti.KLR.Parameters
