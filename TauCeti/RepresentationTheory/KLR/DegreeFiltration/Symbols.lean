/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.DegreeFiltration.AssociatedGraded
public import TauCeti.RepresentationTheory.KLR.DegreeFiltration.Spanning

/-!
# Straightening symbols in the degree associated graded algebra

For filtered quiver Hecke parameters, the degree `d` piece of the associated graded algebra
is spanned by the symbols of reduced normal forms of degree exactly `d`. The terms of smaller
degree in filtered straightening vanish on passage to symbols. The choice of a reduced
expression for each permutation is arbitrary.

This is the spanning half of the filtered PBW comparison. It holds over every commutative
coefficient ring and does not require linear independence of the normal forms.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2, for filtered straightening
  and the associated graded comparison.
-/

public section

noncomputable section

open MvPolynomial TauCeti.laurentCoeffSubalgebra

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

/-- **Exact-degree straightening of symbols.** For filtered parameters, the degree `d` piece
of the associated graded algebra is spanned by symbols of reduced normal forms of degree `d`.
No independence or nontriviality assumption on the coefficient ring is needed. -/
theorem degreeAssociatedGraded_gradedPiece_eq_span (hP : P.IsFiltered)
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) (d : ℤ) :
    laurentCoeffSubalgebra.gradedPiece (degreeFiltration P n)
        (one_mem_degreeFiltration_one P n) d =
      Submodule.span k {z | ∃ (w : Equiv.Perm (Fin n)) (a : Fin n →₀ ℕ)
        (i : Fin n → I),
        A.permutationDegree w i + Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a = d ∧
        totalSymbol (degreeFiltration P n) (one_mem_degreeFiltration_one P n) d
          (((ω w).map psi).prod * orderedProdEval y (monomial a (1 : k)) * e i) = z} := by
  have hspan := degreeFiltration_eq_span_psi_mul_monomial_mul_e_of_isFiltered P n hP ω hω hprod
  apply le_antisymm
  · have htop : Submodule.span k (((↑) : degreeFiltration P n d → QuiverHeckeAlgebra P n) ⁻¹'
        {z | ∃ (w : Equiv.Perm (Fin n)) (a : Fin n →₀ ℕ) (i : Fin n → I),
          A.permutationDegree w i + Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a ≤ d ∧
          ((ω w).map psi).prod * orderedProdEval y (monomial a (1 : k)) * e i = z}) = ⊤ := by
      rw [hspan d]
      exact Submodule.span_span_coe_preimage
    intro z hz
    obtain ⟨x, rfl⟩ := (laurentCoeffSubalgebra.mem_gradedPiece_iff _).mp hz
    refine (Submodule.map_span_le _ _ _).mpr ?_
      (Submodule.mem_map_of_mem (htop ▸ Submodule.mem_top))
    rintro ⟨_, hx⟩ ⟨w, a, i, hd, rfl⟩
    rw [← totalSymbol_coe]
    rcases hd.lt_or_eq with hd | hd
    · rw [totalSymbol_eq_zero_of_mem _ (by
        rw [hspan (d - 1)]
        exact Submodule.subset_span ⟨w, a, i, Int.le_sub_one_of_lt hd, rfl⟩)]
      exact zero_mem _
    · exact Submodule.subset_span ⟨w, a, i, hd, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro z ⟨w, a, i, _, rfl⟩
    exact totalSymbol_mem_gradedPiece _ _ _

end TauCeti.KLR.QuiverHeckeAlgebra
