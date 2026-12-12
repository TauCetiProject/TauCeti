/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.Independence
public import TauCeti.RepresentationTheory.KLR.Polynomial.Grading
public import TauCeti.RepresentationTheory.KLR.CrossingDegree

import TauCeti.Data.Fin.Basic

/-!
# Degrees of polynomial crossing words

A word of polynomial crossings carries the shifted summand of its source colours to the
summand of its target colours. Its degree is the sum of the local crossing degrees, with
colours transported through the suffixes. For a reduced word this is the inversion degree
of its permutation. Multiplication by a homogeneous polynomial on the source adds its
weighted degree, giving the degrees of the polynomial–crossing normal-form operators.

The projection formulas apply to arbitrary input polynomials, so homogeneous components
can be extracted before applying a normal-form operator. These degree formulas grade the
normal-form operators whose linear independence is
`Parameters.linearIndependent_polynomialCrossingWordTerm`.
No faithfulness of an action of the presented algebra is assumed.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3, Propositions 3.7–3.8.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.

The proofs combine `polynomialCrossing_mem_polynomialGrade` with the suffix-colour
convention of `polynomialCrossingWord` and `SymmetrizableDatum.wordDegree`.
-/

public section

noncomputable section

namespace TauCeti.KLR

open _root_.MvPolynomial BraidGroup

variable {I k : Type*} [LinearOrder I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

/-- A crossing word has its coloured word degree on the shifted polynomial summands,
without any reducedness assumption. -/
theorem Parameters.IsHomogeneous.polynomialCrossingWord_mem_polynomialGrade
    (hP : P.IsHomogeneous) (ω : List (Fin (n - 1))) (c : Fin n → I)
    {d : ℤ} {f : MvPolynomial (Fin n) k} (hf : f ∈ polynomialGrade A c d) :
    polynomialCrossingWord P.crossingFactor ω c f ∈
      polynomialGrade A (c ∘ (((permCoxeterSystem n).wordProd ω)⁻¹ : Equiv.Perm (Fin n)))
        (d + A.wordDegree ω c) := by
  induction ω with
  | nil => simpa using hf
  | cons r ω ih =>
    have hlocal := hP.polynomialCrossing_mem_polynomialGrade
      (c ∘ (((permCoxeterSystem n).wordProd ω)⁻¹ : Equiv.Perm (Fin n)))
      (Fin.covBy_of_val_add_one_eq (a := strand r) (b := strandSucc r) (by simp)) ih
    rw [polynomialCrossingWord_cons, mul_apply_eq_comp]
    convert hlocal using 2
    · funext t
      simp only [CoxeterSystem.wordProd_cons, permCoxeterSystem_simple, mul_inv_rev,
        Equiv.Perm.coe_mul, transposition_eq_swap, Equiv.swap_inv,
        Function.comp_apply]
    · rw [SymmetrizableDatum.wordDegree_cons,
        SymmetrizableDatum.crossingDegree_eq_neg_symmetrizer_mul_cartan]
      simp only [Function.comp_apply]
      ring
    · rfl

/-- A reduced crossing operator has the inversion degree of its permutation. -/
theorem Parameters.IsHomogeneous.polynomialCrossingWord_mem_polynomialGrade_of_isReduced
    (hP : P.IsHomogeneous) (ω : List (Fin (n - 1)))
    (hω : (permCoxeterSystem n).IsReduced ω) (c : Fin n → I)
    {d : ℤ} {f : MvPolynomial (Fin n) k} (hf : f ∈ polynomialGrade A c d) :
    polynomialCrossingWord P.crossingFactor ω c f ∈
      polynomialGrade A (c ∘ (((permCoxeterSystem n).wordProd ω)⁻¹ : Equiv.Perm (Fin n)))
        (d + A.permutationDegree ((permCoxeterSystem n).wordProd ω) c) := by
  simpa only [A.wordDegree_eq_permutationDegree ω hω c] using
    hP.polynomialCrossingWord_mem_polynomialGrade ω c hf

/-- Homogeneous projection commutes with a crossing word after shifting by its degree.
The input polynomial need not be homogeneous. -/
theorem Parameters.IsHomogeneous.decompose_polynomialCrossingWord
    (hP : P.IsHomogeneous) (ω : List (Fin (n - 1))) (c : Fin n → I)
    (f : MvPolynomial (Fin n) k) (d : ℤ) :
    (DirectSum.decompose
      (polynomialGrade A (c ∘ (((permCoxeterSystem n).wordProd ω)⁻¹ : Equiv.Perm (Fin n))))
      (polynomialCrossingWord P.crossingFactor ω c f) (d + A.wordDegree ω c) :
        MvPolynomial (Fin n) k) =
      polynomialCrossingWord P.crossingFactor ω c
        (DirectSum.decompose (polynomialGrade A c) f d) := by
  exact (DirectSum.map_decompose_shift (polynomialGrade A c)
    (polynomialGrade A (c ∘ (((permCoxeterSystem n).wordProd ω)⁻¹ : Equiv.Perm (Fin n))))
    (polynomialCrossingWord P.crossingFactor ω c).toAddMonoidHom
    (fun d => d + A.wordDegree ω c) (add_left_injective _)
    (fun _ _ hf => hP.polynomialCrossingWord_mem_polynomialGrade ω c hf) d f).symm

/-- A polynomial–crossing normal form adds the polynomial's source weight to the crossing
word degree. Only the selected source coordinate of the input needs to be homogeneous. -/
theorem Parameters.IsHomogeneous.polynomialCrossingWordTerm_mem_polynomialGrade
    (hP : P.IsHomogeneous) (ω : List (Fin (n - 1))) (c : Fin n → I)
    {p : MvPolynomial (Fin n) k} {e d : ℤ}
    (hp : p.IsWeightedHomogeneous (fun a => (2 * A.symmetrizer (c a) : ℤ)) e)
    (f : (Fin n → I) → MvPolynomial (Fin n) k) (hf : f c ∈ polynomialGrade A c d)
    (j : Fin n → I) :
    polynomialCrossingWordTerm P.crossingFactor ω c p f j ∈
      polynomialGrade A j (d + e + A.wordDegree ω c) := by
  classical
  have hmul : p * f c ∈ polynomialGrade A c (d + e) := by
    rw [mem_polynomialGrade] at hf ⊢
    convert hp.mul hf using 1; ring
  rw [polynomialCrossingWordTerm_apply]
  by_cases hj : j = c ∘ (((permCoxeterSystem n).wordProd ω)⁻¹ : Equiv.Perm (Fin n))
  · subst j
    simpa only [Pi.single_eq_same] using
      hP.polynomialCrossingWord_mem_polynomialGrade ω c hmul
  · rw [Pi.single_eq_of_ne hj]
    exact (polynomialGrade A j _).zero_mem

/-- The monomial normal-form operators of a reduced crossing basis are homogeneous of
source monomial weight plus inversion degree. This degree is independent of the chosen
reduced expression. -/
theorem Parameters.IsHomogeneous.polynomialCrossingWordTerm_monomial_mem_polynomialGrade
    (hP : P.IsHomogeneous) (ω : List (Fin (n - 1)))
    (hω : (permCoxeterSystem n).IsReduced ω) (c : Fin n → I) (a : Fin n →₀ ℕ)
    (f : (Fin n → I) → MvPolynomial (Fin n) k) {d : ℤ}
    (hf : f c ∈ polynomialGrade A c d) (j : Fin n → I) :
    polynomialCrossingWordTerm P.crossingFactor ω c (monomial a 1) f j ∈
      polynomialGrade A j
        (d + Finsupp.weight (fun t => (2 * A.symmetrizer (c t) : ℤ)) a +
          A.permutationDegree ((permCoxeterSystem n).wordProd ω) c) := by
  simpa only [A.wordDegree_eq_permutationDegree ω hω c] using
    hP.polynomialCrossingWordTerm_mem_polynomialGrade ω c
      (isWeightedHomogeneous_monomial _ a (1 : k) rfl) f hf j

/-- Projecting a polynomial–crossing normal form to its shifted output degree is the same
as projecting its selected input coordinate before applying the operator. -/
theorem Parameters.IsHomogeneous.decompose_polynomialCrossingWordTerm
    (hP : P.IsHomogeneous) (ω : List (Fin (n - 1))) (c : Fin n → I)
    {p : MvPolynomial (Fin n) k} {e : ℤ}
    (hp : p.IsWeightedHomogeneous (fun a => (2 * A.symmetrizer (c a) : ℤ)) e)
    (f : (Fin n → I) → MvPolynomial (Fin n) k) (d : ℤ) (j : Fin n → I) :
    (DirectSum.decompose (polynomialGrade A j)
      (polynomialCrossingWordTerm P.crossingFactor ω c p f j)
        (d + e + A.wordDegree ω c) : MvPolynomial (Fin n) k) =
      polynomialCrossingWordTerm P.crossingFactor ω c p
        (Pi.single c (DirectSum.decompose (polynomialGrade A c) (f c) d)) j := by
  classical
  let T : MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k :=
    (LinearMap.proj j).comp
      ((polynomialCrossingWordTerm P.crossingFactor ω c p).comp
        (LinearMap.single k (fun _ : Fin n → I => MvPolynomial (Fin n) k) c))
  have hT : ∀ d q, q ∈ polynomialGrade A c d →
      T q ∈ polynomialGrade A j (d + e + A.wordDegree ω c) := by
    intro d q hq
    exact hP.polynomialCrossingWordTerm_mem_polynomialGrade ω c hp
      (Pi.single c q) (by simpa only [Pi.single_eq_same] using hq) j
  have hproj := DirectSum.map_decompose_shift (polynomialGrade A c) (polynomialGrade A j)
    T.toAddMonoidHom (fun d => d + e + A.wordDegree ω c)
    ((add_left_injective _).comp (add_left_injective _)) hT d (f c)
  simpa only [T, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
    LinearMap.toAddMonoidHom_coe, polynomialCrossingWordTerm_apply,
    Pi.single_eq_same] using hproj.symm

end TauCeti.KLR
