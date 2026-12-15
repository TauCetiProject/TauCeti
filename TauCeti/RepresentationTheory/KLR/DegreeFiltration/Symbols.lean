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
expression for each permutation is arbitrary. The comparison map from the homogeneous
parameter algebra also sends every word in coloured generators to the symbol of the same
word in its assigned degree.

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

/-- The filtered comparison sends a coloured generator to its symbol in its assigned degree. -/
@[simp]
theorem toDegreeAssociatedGraded_coloredGenerator (hP : P.IsFiltered)
    (s : Generator I n × (Fin n → I)) :
    toDegreeAssociatedGraded n hP (coloredGenerator P.homogeneousPart s) =
      totalSymbol (degreeFiltration P n) (one_mem_degreeFiltration_one P n)
        (generatorDegree A n s) (coloredGenerator P s) := by
  obtain ⟨g, i⟩ := s
  cases g with
  | idempotent j =>
    simp only [coloredGenerator_idempotent, generatorDegree_idempotent, map_mul,
      toDegreeAssociatedGraded_e]
    rw [← totalSymbol_of_mem _ (e_mem_degreeFiltration j),
      ← totalSymbol_of_mem _ (e_mem_degreeFiltration i),
      totalSymbol_mul_totalSymbol _ (e_mem_degreeFiltration j) (e_mem_degreeFiltration i),
      add_zero]
  | dot r =>
    simp only [coloredGenerator_dot, generatorDegree_dot, toDegreeAssociatedGraded_y_mul_e]
    exact (totalSymbol_of_mem _ (y_mul_e_mem_degreeFiltration r i)).symm
  | crossing r =>
    simp only [coloredGenerator_crossing, generatorDegree_crossing,
      toDegreeAssociatedGraded_psi_mul_e]
    exact (totalSymbol_of_mem _ (psi_mul_e_mem_degreeFiltration r i)).symm

/-- The filtered comparison sends any word in coloured generators to the symbol of the same
word in the sum of the assigned degrees. This does not require the word to be reduced. -/
theorem toDegreeAssociatedGraded_prod_coloredGenerator (hP : P.IsFiltered)
    (l : List (Generator I n × (Fin n → I))) :
    toDegreeAssociatedGraded n hP (l.map (coloredGenerator P.homogeneousPart)).prod =
      totalSymbol (degreeFiltration P n) (one_mem_degreeFiltration_one P n)
        (l.map (generatorDegree A n)).sum (l.map (coloredGenerator P)).prod := by
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul,
      toDegreeAssociatedGraded_coloredGenerator, ih]
    exact totalSymbol_mul_totalSymbol _
      (gradedPiece_le_degreeFiltration P n _ (coloredGenerator_mem_gradedPiece P s))
      (gradedPiece_le_degreeFiltration P n _ (word_mem_gradedPiece P rfl))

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
  let sym := totalSymbol (degreeFiltration P n) (one_mem_degreeFiltration_one P n) d
  let N := Submodule.span k {z | ∃ (w : Equiv.Perm (Fin n)) (a : Fin n →₀ ℕ)
    (i : Fin n → I),
    A.permutationDegree w i + Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a = d ∧
    sym (((ω w).map psi).prod * orderedProdEval y (monomial a (1 : k)) * e i) = z}
  have hmem {x : QuiverHeckeAlgebra P n} (hx : x ∈ degreeFiltration P n d) : sym x ∈ N := by
    rw [degreeFiltration_eq_span_psi_mul_monomial_mul_e_of_isFiltered P n hP ω hω hprod] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, a, i, hd, rfl⟩ := hx
      rcases hd.lt_or_eq with hd | hd
      · dsimp only [sym]
        rw [totalSymbol_eq_zero_of_mem _ (degreeFiltration_mono P n
          (Int.le_sub_one_of_lt hd) (gradedPiece_le_degreeFiltration P n _ (by
            have h := psi_prod_mul_monomial_mul_e_mem_gradedPiece P (ω w) a i
            rwa [A.wordDegree_eq_permutationDegree _ (hω w), hprod] at h)))]
        exact zero_mem N
      · exact Submodule.subset_span ⟨w, a, i, hd, rfl⟩
    | zero => simp [sym]
    | add x z hx hz ihx ihz =>
      have hx' : x ∈ degreeFiltration P n d := by
        rwa [degreeFiltration_eq_span_psi_mul_monomial_mul_e_of_isFiltered P n hP ω hω hprod]
      have hz' : z ∈ degreeFiltration P n d := by
        rwa [degreeFiltration_eq_span_psi_mul_monomial_mul_e_of_isFiltered P n hP ω hω hprod]
      dsimp only [sym] at ihx ihz ⊢
      rw [totalSymbol_add _ hx' hz']
      exact add_mem ihx ihz
    | smul c x hx ih =>
      have hx' : x ∈ degreeFiltration P n d := by
        rwa [degreeFiltration_eq_span_psi_mul_monomial_mul_e_of_isFiltered P n hP ω hω hprod]
      dsimp only [sym] at ih ⊢
      rw [totalSymbol_smul _ hx']
      exact Submodule.smul_mem N c ih
  apply le_antisymm
  · intro z hz
    obtain ⟨x, rfl⟩ := (laurentCoeffSubalgebra.mem_gradedPiece_iff _).mp hz
    simpa only [sym, totalSymbol_coe] using hmem x.property
  · refine Submodule.span_le.mpr ?_
    rintro z ⟨w, a, i, _, rfl⟩
    exact totalSymbol_mem_gradedPiece _ _ _

end TauCeti.KLR.QuiverHeckeAlgebra
