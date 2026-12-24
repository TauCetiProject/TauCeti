/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Concatenation.Basic
public import TauCeti.RepresentationTheory.KLR.Grading
public import TauCeti.RingTheory.GradedAlgebra.TensorProduct

/-!
# Degrees under strand-block placement

Placing a quiver Hecke algebra on a consecutive block of strands preserves coloured degrees.
The image of a coloured generator is a sum over extensions of its colour sequence; each
summand has the original degree. Thus block placement is a graded algebra map for homogeneous
parameters. In particular, multiplying the images of two homogeneous elements on disjoint
blocks adds their degrees, as required by graded induction. The shuffle generators
`ψ_ω e(i)` have the degree given by the pairs of strands from different source blocks
that the shuffle reverses. For homogeneous parameters, concatenation `Rₙ ⊗ Rₘ → Rₙ₊ₘ` is
graded for the unsigned total-degree grading of the tensor product
(`TauCeti.KLR.QuiverHeckeAlgebra.tensorProductGrading`), never the Koszul-signed one.
This tensor-product grading, its graded-algebra instance and the proof that concatenation is
graded follow the nilHecke versions `TauCeti.NilHeckeAlgebra.tensorProductGrading` and
`TauCeti.NilHeckeAlgebra.concat_mem_gradedPiece`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.6.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {a n m : ℕ} (h : a + n ≤ m)

/-- A block placement sends sequence idempotents to degree zero. -/
theorem blockMap_e_mem_gradedPiece (i : Fin n → I) :
    blockMap P a n m h (e i) ∈ gradedPiece P m 0 := by
  rw [blockMap_e]
  exact sum_mem fun j _ => e_mem_gradedPiece P j

/-- Block placement preserves the degree of a coloured dot. -/
theorem blockMap_y_mul_e_mem_gradedPiece (r : Fin n) (i : Fin n → I) :
    blockMap P a n m h (y r * e i) ∈ gradedPiece P m (2 * A.symmetrizer (i r)) := by
  rw [map_mul, blockMap_y, blockMap_e, Finset.mul_sum]
  refine sum_mem fun j hj => ?_
  have hi := congrFun (Finset.mem_filter.mp hj).2 r
  simpa only [hi] using y_mul_e_mem_gradedPiece P ⟨a + r, by omega⟩ j

/-- Block placement preserves the degree of a coloured crossing. -/
theorem blockMap_psi_mul_e_mem_gradedPiece (r : Fin (n - 1)) (i : Fin n → I) :
    blockMap P a n m h (psi r * e i) ∈
      gradedPiece P m (A.crossingDegree (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩)) := by
  rw [map_mul, blockMap_psi, blockMap_e, Finset.mul_sum]
  refine sum_mem fun j hj => ?_
  have hi := (Finset.mem_filter.mp hj).2
  have h₀ := congrFun hi ⟨r, by omega⟩
  have h₁ := congrFun hi ⟨r + 1, by omega⟩
  simpa only [Nat.add_assoc, h₀, h₁] using
    psi_mul_e_mem_gradedPiece P ⟨a + r, by omega⟩ j

/-- Block placement preserves the coloured-word pieces, even before homogeneity is assumed. -/
theorem blockMap_mem_gradedPiece {d : ℤ} {x : QuiverHeckeAlgebra P n}
    (hx : x ∈ gradedPiece P n d) :
    blockMap P a n m h x ∈ gradedPiece P m d := by
  rw [gradedPiece_def] at hx
  apply TauCeti.GradedAlgebra.map_mem_of_mem_wordSpan
    (blockMap P a n m h) (AddMonoidHom.id ℤ) (x := x) _ hx
  rintro ⟨g, i⟩
  cases g with
  | idempotent j =>
    by_cases hji : j = i
    · simp only [hji, coloredGenerator_idempotent, e_mul_e,
        generatorDegree_idempotent, AddMonoidHom.id_apply]
      exact blockMap_e_mem_gradedPiece h i
    · simp [coloredGenerator_idempotent, e_mul_e, hji]
  | dot r =>
    simpa only [coloredGenerator_dot, generatorDegree_dot, AddMonoidHom.id_apply] using
      blockMap_y_mul_e_mem_gradedPiece h r i
  | crossing r =>
    simpa only [coloredGenerator_crossing, generatorDegree_crossing, AddMonoidHom.id_apply] using
      blockMap_psi_mul_e_mem_gradedPiece h r i

/-- Consecutive-block placement as a graded algebra map. -/
def blockMapGraded [Fact P.IsHomogeneous] : gradedPiece P n →ₐᵍ[k] gradedPiece P m where
  __ := blockMap P a n m h
  map_mem := blockMap_mem_gradedPiece h

@[simp]
theorem blockMapGraded_toAlgHom [Fact P.IsHomogeneous] :
    (blockMapGraded (P := P) h).toAlgHom = blockMap P a n m h := (rfl)

@[simp]
theorem blockMapGraded_apply [Fact P.IsHomogeneous] (x : QuiverHeckeAlgebra P n) :
    blockMapGraded (P := P) h x = blockMap P a n m h x := (rfl)

/-- Concatenation of homogeneous elements has the sum of their degrees. The tensor product
here is the ordinary unsigned tensor product. -/
theorem concat_tmul_mem_gradedPiece {l : ℕ} {d d' : ℤ}
    {x : QuiverHeckeAlgebra P n} {z : QuiverHeckeAlgebra P l}
    (hx : x ∈ gradedPiece P n d) (hz : z ∈ gradedPiece P l d') :
    concat P n l (x ⊗ₜ[k] z) ∈ gradedPiece P (n + l) (d + d') := by
  rw [concat_tmul]
  exact SetLike.mul_mem_graded (blockMap_mem_gradedPiece (by omega) hx)
    (blockMap_mem_gradedPiece le_rfl hz)

/-- A reduced shuffle crossing followed by a source idempotent is homogeneous. Its degree
is the negative sum of the symmetrized Cartan entries over the cross-block pairs reversed
by the shuffle, as required for the graded induction generators. No homogeneity hypothesis
on the parameters is needed for membership in the coloured-word pieces. -/
theorem psi_prod_mul_e_mem_gradedPiece_of_isMinimalCosetRep_blockParabolicSet
    {l : ℕ} {w : Equiv.Perm (Fin (n + l))}
    (hw : (permCoxeterSystem (n + l)).IsMinimalCosetRep (blockParabolicSet n l) w)
    {ω : List (Fin (n + l - 1))} (hω : (permCoxeterSystem (n + l)).IsReduced ω)
    (hprod : (permCoxeterSystem (n + l)).wordProd ω = w) (i : Fin (n + l) → I) :
    (ω.map psi).prod * e (P := P) i ∈ gradedPiece P (n + l)
      (∑ a : Fin n, ∑ b : Fin l,
        if w (Fin.natAdd n b) < w (Fin.castAdd l a) then
          A.crossingDegree (i (Fin.castAdd l a)) (i (Fin.natAdd n b)) else 0) := by
  rw [← A.permutationDegree_of_isMinimalCosetRep_blockParabolicSet hw i, ← hprod,
    ← A.wordDegree_eq_permutationDegree ω hω]
  exact psi_prod_mul_e_mem_gradedPiece P ω i

section TensorProduct

open scoped TensorProduct

variable [Fact P.IsHomogeneous]

variable (P n m) in
/-- The unsigned total-degree grading of the parabolic quiver Hecke algebra `Rₙ ⊗ Rₘ`, for
homogeneous parameters. -/
abbrev tensorProductGrading :
    InternalGrading k (QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m) ℤ :=
  (InternalGrading.ofDecomposition (gradedPiece P n)).tensorProduct
    (InternalGrading.ofDecomposition (gradedPiece P m))

/-- The total-degree grading of `Rₙ ⊗ Rₘ` is compatible with its ordinary multiplication. -/
instance : GradedAlgebra (tensorProductGrading P n m).piece :=
  tensorProductGradedAlgebra (gradedPiece P n) (gradedPiece P m)

/-- **Concatenation is graded** for the unsigned total-degree grading of `Rₙ ⊗ Rₘ`. -/
theorem concat_mem_gradedPiece {d : ℤ}
    {z : QuiverHeckeAlgebra P n ⊗[k] QuiverHeckeAlgebra P m}
    (hz : z ∈ (tensorProductGrading P n m).piece d) :
    concat P n m z ∈ gradedPiece P (n + m) d := by
  refine InternalGrading.tensorProduct_piece_le
    (C := (gradedPiece P (n + m) d).comap (concat P n m).toLinearMap) _ _
    (fun p x hx y hy ↦ ?_) hz
  rw [InternalGrading.ofDecomposition_piece] at hx hy
  simpa [Submodule.mem_comap] using concat_tmul_mem_gradedPiece hx hy

end TensorProduct

end TauCeti.KLR.QuiverHeckeAlgebra
