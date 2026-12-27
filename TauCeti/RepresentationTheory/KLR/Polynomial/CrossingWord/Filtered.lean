/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.CrossingWord.Basic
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
  exact polynomialCrossingWord_mem A P.crossingFactor (polynomialFiltration A)
    (fun c r ↦ hP.polynomialCrossing_mem_polynomialFiltration c
      (Fin.covBy_of_val_add_one_eq (by simp) : strand r ⋖ strandSucc r)) ω c hf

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
    rw [polynomialCrossingWord_cons, polynomialCrossingWord_cons,
      mul_apply_eq_comp, mul_apply_eq_comp, comp_inv_permCoxeterSystem_wordProd_cons,
      A.wordDegree_cons_eq_sub_symmetrizer_mul_cartan, ← add_sub_assoc]
    simp only [Function.comp_apply] at h
    exact h

end TauCeti.KLR.Parameters
