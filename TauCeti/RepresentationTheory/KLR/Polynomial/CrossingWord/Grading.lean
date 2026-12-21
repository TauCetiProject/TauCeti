/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.CrossingWord.Basic
public import TauCeti.RepresentationTheory.KLR.Polynomial.Grading
public import TauCeti.RepresentationTheory.KLR.CrossingDegree

/-!
# Degrees of polynomial crossing words

For homogeneous parameters, the polynomial operator of a crossing word has degree
`SymmetrizableDatum.wordDegree`, with the target colours transported by the inverse of
the word's permutation. This holds for every word, including non-reduced words, and over
every commutative coefficient ring. The operators therefore commute with homogeneous
projections after shifting the degree. Multiplying the input by a weighted homogeneous
polynomial adds its weight to the operator degree, as required for polynomial–crossing
normal forms.

For reduced words, `SymmetrizableDatum.wordDegree_eq_permutationDegree` identifies this
degree with the sum over inversions of the permutation at the source colours. Thus the
degree of a reduced normal form is independent of the choice of reduced expression.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3, for the graded polynomial representation and its normal forms.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3.
-/

public section

noncomputable section

namespace TauCeti.KLR.Parameters

open _root_.MvPolynomial BraidGroup

variable {I k : Type*} [LinearOrder I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

/-- A polynomial crossing word is homogeneous of its colour-tracking word degree, with
source and target carrying their prescribed polynomial shifts. -/
theorem IsHomogeneous.polynomialCrossingWord_mem_polynomialGrade (hP : P.IsHomogeneous)
    (ω : List (Fin (n - 1))) (c : Fin n → I) {d : ℤ} {f : MvPolynomial (Fin n) k}
    (hf : f ∈ polynomialGrade A c d) :
    polynomialCrossingWord P.crossingFactor ω c f ∈
      polynomialGrade A (c ∘ ⇑((permCoxeterSystem n).wordProd ω)⁻¹)
        (d + A.wordDegree ω c) := by
  induction ω with
  | nil => simpa using hf
  | cons r ω ih =>
    have hlocal := hP.polynomialCrossing_mem_polynomialGrade
      (c ∘ ⇑((permCoxeterSystem n).wordProd ω)⁻¹)
      (Fin.covBy_of_val_add_one_eq (by simp) : strand r ⋖ strandSucc r) ih
    have hcolours :
        c ∘ ⇑((permCoxeterSystem n).wordProd (r :: ω))⁻¹ =
          (c ∘ ⇑((permCoxeterSystem n).wordProd ω)⁻¹) ∘
            Equiv.swap (strand r) (strandSucc r) := by
      simp only [CoxeterSystem.wordProd_cons, mul_inv_rev, permCoxeterSystem_simple,
        Equiv.Perm.coe_mul, transposition_eq_swap, Equiv.swap_inv, Function.comp_assoc]
    rw [polynomialCrossingWord_cons, mul_apply_eq_comp, hcolours]
    simp only [Function.comp_apply] at hlocal
    convert hlocal using 2
    rw [SymmetrizableDatum.wordDegree_cons,
      SymmetrizableDatum.crossingDegree_eq_neg_symmetrizer_mul_cartan]
    ring

/-- Taking a homogeneous component of a crossing-word output is the word applied to the
corresponding source component. The degree shift includes all crossings, including
negative-degree equal-colour crossings. -/
theorem IsHomogeneous.decompose_polynomialCrossingWord (hP : P.IsHomogeneous)
    (ω : List (Fin (n - 1))) (c : Fin n → I) (d : ℤ) (f : MvPolynomial (Fin n) k) :
    (DirectSum.decompose
        (polynomialGrade A (c ∘ ⇑((permCoxeterSystem n).wordProd ω)⁻¹))
        (polynomialCrossingWord P.crossingFactor ω c f) (d + A.wordDegree ω c) :
          MvPolynomial (Fin n) k) =
      polynomialCrossingWord P.crossingFactor ω c
        (DirectSum.decompose (polynomialGrade A c) f d : MvPolynomial (Fin n) k) := by
  exact (DirectSum.map_decompose_shift (polynomialGrade A c)
    (polynomialGrade A (c ∘ ⇑((permCoxeterSystem n).wordProd ω)⁻¹))
    (polynomialCrossingWord P.crossingFactor ω c).toAddMonoidHom
    (fun i ↦ i + A.wordDegree ω c) (add_left_injective _)
    (fun _ _ hf ↦ hP.polynomialCrossingWord_mem_polynomialGrade ω c hf) d f).symm

/-- A homogeneous polynomial on the source followed by a crossing word has degree the
sum of the polynomial weight and the colour-tracking crossing degree. -/
theorem IsHomogeneous.polynomialCrossingWord_mul_mem_polynomialGrade (hP : P.IsHomogeneous)
    (ω : List (Fin (n - 1))) (c : Fin n → I) {e d : ℤ}
    {p f : MvPolynomial (Fin n) k}
    (hp : p.IsWeightedHomogeneous (fun r ↦ (2 * A.symmetrizer (c r) : ℤ)) e)
    (hf : f ∈ polynomialGrade A c d) :
    polynomialCrossingWord P.crossingFactor ω c (p * f) ∈
      polynomialGrade A (c ∘ ⇑((permCoxeterSystem n).wordProd ω)⁻¹)
        (d + e + A.wordDegree ω c) := by
  apply hP.polynomialCrossingWord_mem_polynomialGrade
  rw [mem_polynomialGrade] at hf ⊢
  convert hp.mul hf using 1
  ring

end TauCeti.KLR.Parameters
