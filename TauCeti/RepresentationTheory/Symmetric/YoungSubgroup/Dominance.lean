/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
public import TauCeti.GroupTheory.Perm.Parabolic.Intersection
public import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup.Parabolic

/-!
# Dominance and simple-generator collisions

A distinguished row-column double-coset representative is increasing on each source row,
and its inverse is increasing on each target column. If a partial row sum of the source
shape exceeds that of the target shape, two labels share a source row and a target column.
The distinguished conditions turn this collision into adjacent transpositions `s_i`, `s_j`
with `d s_i = s_j d`.

This is the combinatorial input to integral row-symmetrizer/column-antisymmetrizer
annihilation in the Hecke algebra. The simple generators, rather than just a nontrivial
intersection element, permit cancellation even when the two Hecke eigenvalues coincide.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public section

namespace TauCeti

open BraidGroup

/-- A collision-free matching between the blocks of `μ` and `ν` forces `ν.conjugate` to
dominate `μ`. The blocks of `ν` are the columns of the conjugate shape. -/
theorem conjugate_dominates_of_youngBlock_injective {n : ℕ} {μ ν : n.Partition}
    {d : Equiv.Perm (Fin n)}
    (h : Function.Injective fun x => (youngBlock μ x, youngBlock ν (d x))) :
    ν.conjugate.Dominates μ := by
  let e := youngBlocksEquiv ν
  let f (x : Fin n) : ℕ × ℕ := ((e.symm (d x)).2.val, (e.symm (d x)).1.val)
  have hf (x : Fin n) : f x ∈ (YoungDiagram.ofPartition ν.conjugate).cells := by
    rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.mem_cells,
      YoungDiagram.mem_transpose, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition]
    simpa only [f, Prod.swap_prod_mk, List.getD_eq_getElem _ _ (e.symm (d x)).1.isLt,
      List.get_eq_getElem] using
      (e.symm (d x)).2.isLt
  have hinj : Function.Injective f := by
    intro x y hxy
    apply d.injective
    apply e.symm.injective
    have hfst : (e.symm (d x)).1 = (e.symm (d y)).1 := Fin.ext (congrArg Prod.snd hxy)
    exact Sigma.ext hfst ((Fin.heq_ext_iff (congrArg
      (fun i => (ν.parts.sort (· ≥ ·)).get i) hfst)).mpr (congrArg Prod.fst hxy))
  rw [Nat.Partition.dominates_iff]
  intro k
  rw [← card_filter_youngBlock_lt μ k]
  rw [← YoungDiagram.rowLens_ofPartition_eq_sort_parts ν.conjugate]
  apply YoungDiagram.card_filter_le_sum_take_rowLens _ (fun x => (youngBlock μ x).val)
    f hf hinj _ k
  intro x y hrow hcol
  apply h
  refine Prod.ext (Fin.ext hrow) ?_
  have he (z : Fin n) : youngBlock ν (d z) = (e.symm (d z)).1 := by
    simpa only [e, Equiv.apply_symm_apply] using youngBlock_youngBlocksEquiv ν (e.symm (d z))
  simpa only [he] using Fin.ext hcol

/-- If `ν` does not dominate `μ`, a distinguished double-coset representative from the
`μ`-row parabolic to the `ν`-column parabolic intertwines simple generators from both.
This supplies the adjacent-generator collision needed for integral Hecke annihilation. -/
theorem exists_mul_transposition_eq_transposition_mul_of_not_dominates
    {n : ℕ} {μ ν : n.Partition} {d : Equiv.Perm (Fin n)}
    (hd : (permCoxeterSystem n).IsMinimalCosetRep (youngParabolicSet μ) d)
    (hdi : (permCoxeterSystem n).IsMinimalCosetRep (youngParabolicSet ν.conjugate) d⁻¹)
    (h : ¬ν.Dominates μ) :
    ∃ i ∈ youngParabolicSet μ, ∃ j ∈ youngParabolicSet ν.conjugate,
      d * transposition i = transposition j * d := by
  have hs (ξ : n.Partition) : youngParabolicSet ξ = levelParabolicSet (youngBlock ξ) :=
    Set.ext fun i => (mem_youngParabolicSet_iff ξ i).trans mem_levelParabolicSet.symm
  simp_rw [hs] at hd hdi ⊢
  apply exists_mul_transposition_eq_transposition_mul_of_isMinimalCosetRep_of_not_injective
    (youngBlock_mono μ) (youngBlock_mono ν.conjugate) hd hdi
  intro hinj
  exact h (by simpa only [Nat.Partition.conjugate_conjugate] using
    conjugate_dominates_of_youngBlock_injective hinj)

end TauCeti
