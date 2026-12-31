/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Grading
public import TauCeti.RepresentationTheory.KLR.Spanning
import TauCeti.Algebra.DirectSum.Component
import TauCeti.GroupTheory.Coxeter.Length

/-!
# Finiteness of the homogeneous pieces of quiver Hecke algebras

Fix a reduced expression `ω w` for each permutation `w`. The straightening elements
`ψ_(ω w) y^a e(i)` are homogeneous: the crossing word on the sequence `i` has the inversion degree
`SymmetrizableDatum.permutationDegree w i`, and the dot monomial `y^a` adds `2 a_r d_(i_r)` for
each strand `r`. They span the quiver Hecke algebra. When the word spans form a direct-sum
decomposition, the piece of degree `d` is spanned by the straightening elements of degree `d`
(`QuiverHeckeAlgebra.gradedPiece_eq_span`). Only finitely many have a given degree, because the
dot degrees `2dᵢ` are positive. Hence:

* every homogeneous piece is a finitely generated module over the coefficient ring
  (`QuiverHeckeAlgebra.instFiniteGradedPiece`);
* the pieces vanish in sufficiently negative degree
  (`QuiverHeckeAlgebra.exists_forall_lt_gradedPiece_eq_bot`).

These are the finiteness properties needed to define graded dimensions as Laurent series and to
apply graded Nakayama arguments. Everything holds over every commutative
ring whenever the word spans form a decomposition, in particular for homogeneous parameters;
freeness of the pieces needs the basis theorem.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti.KLR.QuiverHeckeAlgebra

section Finite

variable {I : Type*} [Finite I] {A : SymmetrizableDatum I} {n : ℕ}

/-- The triples indexing normal forms of degree at most a fixed bound form a finite set. -/
private theorem finite_setOf_degree_le (d : ℤ) :
    {x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I) |
      A.permutationDegree x.1 x.2.2 +
        Finsupp.weight (fun r => 2 * A.symmetrizer (x.2.2 r)) x.2.1 ≤ d}.Finite := by
  have hfin (w : Equiv.Perm (Fin n)) (i : Fin n → I) :
      {a : Fin n →₀ ℕ | A.permutationDegree w i +
        Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a ≤ d}.Finite :=
    (Finsupp.finite_of_nat_weight_le (fun r => 2 * A.symmetrizer (i r))
      (fun r => by simp) (d - A.permutationDegree w i).toNat).subset fun a ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        omega
  refine (Set.finite_iUnion fun wi : Equiv.Perm (Fin n) × (Fin n → I) =>
    (hfin wi.1 wi.2).image fun a => (wi.1, a, wi.2)).subset ?_
  rintro ⟨w, a, i⟩ hx
  exact Set.mem_iUnion.mpr ⟨(w, i), a, hx, rfl⟩

/-- The degrees of all reduced normal forms have a common lower bound, since crossing
degrees form a finite set and dots have nonnegative degree. -/
theorem exists_forall_le_normalForm_degree :
    ∃ N : ℤ, ∀ (w : Equiv.Perm (Fin n)) (a : Fin n →₀ ℕ) (i : Fin n → I),
      N ≤ A.permutationDegree w i +
        Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a := by
  obtain ⟨N, hN⟩ := (Set.finite_range fun wi : Equiv.Perm (Fin n) × (Fin n → I) =>
    A.permutationDegree wi.1 wi.2).bddBelow
  refine ⟨N, fun w a i => ?_⟩
  have hle : N ≤ A.permutationDegree w i := hN ⟨(w, i), rfl⟩
  omega

end Finite

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) {n : ℕ}

/-- Only finitely many reduced normal-form elements have degree at most a fixed bound.
No reducedness assumption on the chosen crossing words is needed for this counting result. -/
theorem finite_setOf_normalForm_degree_le
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1))) (d : ℤ) :
    {z | ∃ (w : Equiv.Perm (Fin n)) (a : Fin n →₀ ℕ) (i : Fin n → I),
      A.permutationDegree w i + Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a ≤ d ∧
      ((ω w).map psi).prod * orderedProdEval y (monomial a (1 : k)) * e (P := P) i = z}.Finite := by
  refine ((finite_setOf_degree_le (A := A) d).image fun x =>
    ((ω x.1).map psi).prod * orderedProdEval y (monomial x.2.1 (1 : k)) *
      e (P := P) x.2.2).subset ?_
  rintro _ ⟨w, a, i, hd, rfl⟩
  exact ⟨(w, a, i), hd, rfl⟩

/-! ### Spanning and finiteness of the pieces -/

variable [DirectSum.Decomposition (gradedPiece P n)]

/-- **Homogeneous straightening.** When the word spans form a decomposition, for any choice
of reduced expressions `ω w`, the piece of degree `d` is spanned by the elements
`ψ_(ω w) y^a e(i)` of degree `d`. -/
theorem gradedPiece_eq_span (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) (d : ℤ) :
    gradedPiece P n d = Submodule.span k {z | ∃ (w : Equiv.Perm (Fin n)) (a : Fin n →₀ ℕ)
      (i : Fin n → I), A.permutationDegree w i +
        Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a = d ∧
      ((ω w).map psi).prod * orderedProdEval y (monomial a (1 : k)) * e (P := P) i = z} := by
  rw [← TauCeti.span_image_eq_of_span_range_eq_top (gradedPiece P n)
    (fun x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I) =>
      ((ω x.1).map psi).prod * orderedProdEval y (monomial x.2.1 (1 : k)) * e (P := P) x.2.2)
    (fun x => A.permutationDegree x.1 x.2.2 +
      Finsupp.weight (fun r => 2 * A.symmetrizer (x.2.2 r)) x.2.1)
    (fun x => by
      have hx := psi_prod_mul_monomial_mul_e_mem_gradedPiece P (ω x.1) x.2.1 x.2.2
      rwa [A.wordDegree_eq_permutationDegree _ (hω x.1), hprod] at hx)
    (span_psi_mul_monomial_mul_e_eq_top ω hω hprod) d]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]

/-- When the word spans form a decomposition, every homogeneous piece of the quiver Hecke algebra
is a finitely generated module over the coefficient ring. -/
instance instFiniteGradedPiece (d : ℤ) : Module.Finite k (gradedPiece P n d) := by
  let cs := permCoxeterSystem n
  rw [Module.Finite.iff_fg, gradedPiece_eq_span P cs.reducedWord cs.isReduced_reducedWord
    cs.wordProd_reducedWord d]
  refine Submodule.fg_span ((finite_setOf_normalForm_degree_le P cs.reducedWord d).subset ?_)
  rintro _ ⟨w, a, i, hd, rfl⟩
  exact ⟨w, a, i, le_of_eq hd, rfl⟩

/-- When the word spans form a decomposition, the homogeneous pieces of the quiver Hecke algebra
vanish in sufficiently negative degree. -/
theorem exists_forall_lt_gradedPiece_eq_bot :
    ∃ N : ℤ, ∀ d < N, gradedPiece P n d = ⊥ := by
  obtain ⟨N, hN⟩ := exists_forall_le_normalForm_degree (A := A) (n := n)
  refine ⟨N, fun d hd => ?_⟩
  let cs := permCoxeterSystem n
  rw [gradedPiece_eq_span P cs.reducedWord cs.isReduced_reducedWord cs.wordProd_reducedWord d,
    Submodule.span_eq_bot]
  rintro _ ⟨w, a, i, hwi, rfl⟩
  have hle := hN w a i
  omega

end TauCeti.KLR.QuiverHeckeAlgebra
