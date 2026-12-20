/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.DegreeFiltration.Spanning

/-!
# Finiteness and a lower bound for the coloured degree filtration

For filtered parameters, every stage of the coloured degree filtration is finite over the
coefficient ring, and all sufficiently negative stages vanish. In particular the filtration
is separated, even when the parameters are not homogeneous.

Reduced normal forms have a uniformly bounded crossing degree. Their dot degrees are
positive, so only finitely many normal forms have degree below any fixed bound. These facts
supply the finiteness and boundedness needed to pass between filtered algebras and their
associated graded algebras, and descend to cyclotomic quotients. No Noetherian, domain or
nonzero-ring hypothesis is required.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3, for the reduced normal forms.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open _root_.MvPolynomial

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

end Finite

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) {n : ℕ}

/-- For filtered parameters, every stage of the degree filtration is finitely generated over
the coefficient ring. -/
theorem finite_degreeFiltration_of_isFiltered (hP : P.IsFiltered) (d : ℤ) :
    Module.Finite k (degreeFiltration P n d) := by
  choose ω hω using (permCoxeterSystem n).exists_isReduced
  rw [Module.Finite.iff_fg,
    degreeFiltration_eq_span_psi_mul_monomial_mul_e_of_isFiltered P n hP ω
      (fun w => (hω w).1) (fun w => (hω w).2.symm) d]
  refine Submodule.fg_span (((finite_setOf_degree_le (A := A) d).image fun x =>
    ((ω x.1).map psi).prod * orderedProdEval y (monomial x.2.1 (1 : k)) *
      e (P := P) x.2.2).subset ?_)
  rintro _ ⟨w, a, i, hd, rfl⟩
  exact ⟨(w, a, i), hd, rfl⟩

/-- For filtered parameters, the degree filtration vanishes in sufficiently negative degree.
The bound is uniform over all elements of the algebra. -/
theorem exists_forall_lt_degreeFiltration_eq_bot_of_isFiltered (hP : P.IsFiltered) :
    ∃ N : ℤ, ∀ d < N, degreeFiltration P n d = ⊥ := by
  obtain ⟨N, hN⟩ := (Set.finite_range fun wi : Equiv.Perm (Fin n) × (Fin n → I) =>
    A.permutationDegree wi.1 wi.2).bddBelow
  refine ⟨N, fun d hd => ?_⟩
  choose ω hω using (permCoxeterSystem n).exists_isReduced
  rw [degreeFiltration_eq_span_psi_mul_monomial_mul_e_of_isFiltered P n hP ω
    (fun w => (hω w).1) (fun w => (hω w).2.symm) d, Submodule.span_eq_bot]
  rintro _ ⟨w, a, i, hwi, rfl⟩
  have hle : N ≤ A.permutationDegree w i := hN ⟨(w, i), rfl⟩
  omega

/-- The degree filtration for filtered parameters is separated. -/
@[simp]
theorem iInf_degreeFiltration_of_isFiltered (hP : P.IsFiltered) :
    ⨅ d, degreeFiltration P n d = ⊥ := by
  obtain ⟨N, hN⟩ := exists_forall_lt_degreeFiltration_eq_bot_of_isFiltered P hP (n := n)
  exact le_antisymm ((iInf_le _ (N - 1)).trans (by rw [hN _ (by omega)])) bot_le

end TauCeti.KLR.QuiverHeckeAlgebra
