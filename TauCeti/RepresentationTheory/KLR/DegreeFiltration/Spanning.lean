/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.DegreeFiltration.Grading
public import TauCeti.RepresentationTheory.KLR.GradedFinite
import TauCeti.Algebra.Module.GradedModule.Coarsen

/-!
# Degree-bounded straightening for quiver Hecke algebras

When the coloured word spans form a direct-sum decomposition, reduced-crossing normal forms
of degree at most a bound span exactly that stage of the degree filtration. This includes
homogeneous parameters and supplies the source filtration description for associated-graded
comparisons. Independence of normal forms and faithfulness of the polynomial action are not needed.
The exact-degree statement is `gradedPiece_eq_span`.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2, for the presentation and
  reduced-crossing normal forms.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ)
  [DirectSum.Decomposition (gradedPiece P n)]

/-- **Degree straightening when the word spans form a decomposition.** The degree filtration
is spanned by reduced-crossing normal forms of degree at most its bound. -/
theorem degreeFiltration_eq_span_psi_mul_monomial_mul_e
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) (d : ℤ) :
    degreeFiltration P n d = Submodule.span k {z | ∃ (w : Equiv.Perm (Fin n))
      (a : Fin n →₀ ℕ) (i : Fin n → I),
      A.permutationDegree w i + Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a ≤ d ∧
      ((ω w).map psi).prod * orderedProdEval y (MvPolynomial.monomial a (1 : k)) * e i = z} := by
  let v (x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I)) :=
    ((ω x.1).map psi).prod * orderedProdEval y (MvPolynomial.monomial x.2.1 (1 : k)) *
      e (P := P) x.2.2
  let deg (x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I)) :=
    A.permutationDegree x.1 x.2.2 +
      Finsupp.weight (fun r => 2 * A.symmetrizer (x.2.2 r)) x.2.1
  have hspan (c : ℤ) : gradedPiece P n c = Submodule.span k (v '' {x | deg x = c}) := by
    rw [gradedPiece_eq_span P ω hω hprod]
    congr 1
    ext z
    simp [v, deg]
  have h := congrFun (TauCeti.coarsenGrading_span_image_fiber
    (R := k) (fun c : ℤ => decide (c ≤ d)) v deg) true
  rw [degreeFiltration_eq_iSup_gradedPiece, iSup_subtype'']
  simp only [← hspan, TauCeti.coarsenGrading_apply, decide_eq_true_eq] at h
  simp only [Set.mem_Iic]
  rw [h]
  congr 1
  ext z
  simp [v, deg]

end TauCeti.KLR.QuiverHeckeAlgebra
