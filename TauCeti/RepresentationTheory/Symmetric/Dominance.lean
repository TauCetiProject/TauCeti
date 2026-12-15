/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Dominance
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.Basic
public import TauCeti.RepresentationTheory.Symmetric.Symmetrizer

/-!
# Dominance between the shape of a tableau and the shape of a tabloid

A `μ`-tabloid is a coset of the Young subgroup `youngSubgroup μ`, so it records a partition of the
labels into rows and nothing more.  This file compares such a tabloid with a tableau `t` of a
Young diagram `lam`, and proves **James's dominance lemma**: if the column antisymmetrizer `b_t`
does not annihilate the `μ`-tabloid `q` inside the Young permutation module `M^μ`, then the shape
of `t` dominates `μ` (`TauCeti.dominates_of_asAlgebraHom_columnAntisymmetrizer_ne_zero`).

The argument runs in three steps.  The tabloid `q = gH` has rows the fibers of
`youngBlock μ ∘ g⁻¹`, and its stabilizer is exactly the group of permutations preserving those
fibers (`TauCeti.stabilizer_quotientGroup_mk_youngSubgroup`); counting the labels in the first `k`
of those rows recovers the partial sums of `μ` (`TauCeti.card_filter_youngBlock_lt`), which is
what feeds the counting core `YoungDiagram.card_filter_le_sum_take_rowLens` of
`TauCeti/Combinatorics/Young/Diagram.lean` and yields dominance from the row/column condition.
If a nonidentity column permutation `p` fixes `q`, a label `x` moved by `p` and its image `p x`
share a column of `t` and a row of `q`.  Swapping two such labels fixes `q`, and right
multiplication by the swap pairs the terms of `b_t · q` with opposite signs.  The pairs cancel
even in characteristic two (`TauCeti.asAlgebraHom_subgroupCharSum_apply_eq_zero_of_orderOf_eq_two`).

Over `ℚ`, composing a Specht isomorphism `S^{lam} ≅ S^μ` with the inclusion `S^μ ↪ M^μ` gives
an injective intertwining map `f : S^{lam} → M^μ` (`Specht/Distinctness.lean`).  Projection
along an invariant complement extends `f` to `M^{lam}`.  In fact, `Specht/Dominance.lean` only
needs the projection `e` of the tabloid `{t}` onto `S^{lam}`: it satisfies `b_t · e = e_t`,
the polytabloid of `t`.  Thus `b_t · f e = f e_t ≠ 0`, so `lam` dominates `μ`.  Applying the
same argument to the inverse isomorphism gives equality of the shapes.

## Main results

* `TauCeti.dominates_of_youngBlock_colIndex_injective`: dominance from the row/column condition.
* `TauCeti.dominates_of_forall_swap_smul_ne`: dominance from the absence of a column
  transposition fixing the tabloid.
* `TauCeti.asAlgebraHom_columnAntisymmetrizer_single_eq_zero` and
  `TauCeti.dominates_of_asAlgebraHom_columnAntisymmetrizer_ne_zero`: the sign cancellation, and
  James's dominance lemma itself.
* `TauCeti.YoungTableau.asAlgebraHom_columnAntisymmetrizer_eq_zero_of_not_dominates`: the zero
  operator on `M^μ` when the shape of `t` fails to dominate `μ`.
* `TauCeti.YoungTableau.asAlgebraHom_columnAntisymmetrizer_apply_eq_zero_of_not_dominates` and
  `TauCeti.YoungTableau.dominates_of_asAlgebraHom_columnAntisymmetrizer_apply_ne_zero`:
  vanishing and dominance for an arbitrary vector of `M^μ`.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Lemma 3.15.
-/

public section

namespace TauCeti

open YoungTableau

/-- **The dominance lemma for a tableau and a tabloid.** If the labels of each row of the
`μ`-tabloid `gH` occupy pairwise distinct columns of the `lam`-tableau `t`, then the shape of `t`
dominates `μ`. -/
theorem dominates_of_youngBlock_colIndex_injective {lam : YoungDiagram} (t : YoungTableau lam)
    (μ : lam.card.Partition) (g : Equiv.Perm (Fin lam.card))
    (h : ∀ x y, youngBlock μ (g⁻¹ x) = youngBlock μ (g⁻¹ y) → colIndex t x = colIndex t y →
      x = y) :
    (shapePartition lam).Dominates μ := by
  classical
  refine Nat.Partition.dominates_iff.mpr fun k => ?_
  rw [shapePartition_parts_sort, ← card_filter_youngBlock_lt μ k]
  -- Transport the count along `g`, then feed it to the counting core.
  have hcard : (Finset.univ.filter fun x : Fin lam.card => (youngBlock μ x : ℕ) < k).card =
      (Finset.univ.filter fun x : Fin lam.card => (youngBlock μ (g⁻¹ x) : ℕ) < k).card :=
    Finset.card_equiv (g : Equiv.Perm (Fin lam.card)) fun x => by
      simp [Equiv.Perm.inv_def]
  rw [hcard]
  refine YoungDiagram.card_filter_le_sum_take_rowLens lam (fun x => (youngBlock μ (g⁻¹ x) : ℕ))
    (fun x => ((t.symm x : ↥lam.cells) : ℕ × ℕ)) (fun x => (t.symm x).property)
    (fun x y hxy => t.symm.injective (Subtype.ext hxy)) (fun x y hr hc => ?_) k
  exact h x y (Fin.ext hr) (by simpa only [colIndex_def] using hc)

/-- **The dominance lemma in its group-theoretic form.** If no transposition of two labels lying
in a common column of the `lam`-tableau `t` fixes the `μ`-tabloid `q`, then the shape of `t`
dominates `μ`.

This is the form the Specht-module argument uses: such a transposition is an odd element of the
column group of `t` fixing `q`, so the column antisymmetrizer of `t` annihilates `q`. -/
theorem dominates_of_forall_swap_smul_ne {lam : YoungDiagram} (t : YoungTableau lam)
    (μ : lam.card.Partition) (q : Equiv.Perm (Fin lam.card) ⧸ youngSubgroup μ)
    (h : ∀ x y : Fin lam.card, x ≠ y → colIndex t x = colIndex t y → Equiv.swap x y • q ≠ q) :
    (shapePartition lam).Dominates μ := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  refine dominates_of_youngBlock_colIndex_injective t μ g fun x y hr hc => ?_
  by_contra hxy
  refine h x y hxy hc ?_
  -- the transposition preserves the rows of the tabloid, hence lies in its stabilizer
  have hmem : Equiv.swap x y ∈
      MulAction.stabilizer (Equiv.Perm (Fin lam.card))
        ((g : Equiv.Perm (Fin lam.card) ⧸ youngSubgroup μ)) := by
    rw [stabilizer_quotientGroup_mk_youngSubgroup]
    exact swap_mem_fiberSubgroup hr
  exact MulAction.mem_stabilizer_iff.mp hmem

/-! ## The column antisymmetrizer acting on a tabloid -/

attribute [local instance] YoungTableau.decidablePredMemColSubgroup

variable {R : Type*} [CommRing R]

/-- Over every commutative ring, the column antisymmetrizer kills a tabloid fixed by any
nonidentity column permutation, in particular by any odd column permutation. -/
theorem asAlgebraHom_columnAntisymmetrizer_single_eq_zero {lam : YoungDiagram}
    (t : YoungTableau lam) (μ : lam.card.Partition)
    (q : Equiv.Perm (Fin lam.card) ⧸ youngSubgroup μ) {p : Equiv.Perm (Fin lam.card)}
    (hp : p ∈ colSubgroup t) (hp1 : p ≠ 1) (hfix : p • q = q) :
    (permutationModule (R := R) μ).ρ.asAlgebraHom (columnAntisymmetrizer (R := R) t)
      (MonoidAlgebra.single q 1) = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, p x ≠ x := by
    simpa only [Equiv.Perm.one_apply] using DFunLike.exists_ne hp1
  have hswap : Equiv.swap (p x) x • q = q := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← MulAction.mem_stabilizer_iff, stabilizer_quotientGroup_mk_youngSubgroup] at hfix ⊢
    exact swap_mem_fiberSubgroup (mem_fiberSubgroup.mp hfix x)
  rw [columnAntisymmetrizer_eq_subgroupCharSum]
  refine asAlgebraHom_subgroupCharSum_apply_eq_zero_of_orderOf_eq_two _ _ _
    (swap_mem_colSubgroup (mem_colSubgroup.mp hp x))
    (Equiv.Perm.IsSwap.orderOf ⟨p x, x, hx, rfl⟩) (by simp [signLinearCharacter_swap hx]) ?_
  rw [Representation.ofMulAction_single, hswap]

/-- **James's dominance lemma.**  If the column antisymmetrizer of a `lam`-tableau `t` does not
annihilate the `μ`-tabloid `q`, then the shape of `t` dominates `μ`.

This is the statement the classification of the Specht modules consumes: a homomorphism
`M^{lam} → M^μ` that does not kill the polytabloid `b_t · {t}` carries it to a combination of the
vectors `b_t · q`, so one of those is nonzero and the shape of `t` dominates `μ`. -/
theorem dominates_of_asAlgebraHom_columnAntisymmetrizer_ne_zero {lam : YoungDiagram}
    (t : YoungTableau lam) (μ : lam.card.Partition)
    (q : Equiv.Perm (Fin lam.card) ⧸ youngSubgroup μ)
    (h : (permutationModule (R := R) μ).ρ.asAlgebraHom (columnAntisymmetrizer (R := R) t)
      (MonoidAlgebra.single q 1) ≠ 0) :
    (shapePartition lam).Dominates μ :=
  dominates_of_forall_swap_smul_ne t μ q fun _ _ hxy hcol hfix =>
    h (asAlgebraHom_columnAntisymmetrizer_single_eq_zero t μ q (swap_mem_colSubgroup hcol)
      (Equiv.swap_eq_one_iff.not.mpr hxy) hfix)

namespace YoungTableau

/-- If the shape of `t` fails to dominate `μ`, its column antisymmetrizer acts as the zero
endomorphism of `M^μ` over every commutative ring. -/
@[simp]
theorem asAlgebraHom_columnAntisymmetrizer_eq_zero_of_not_dominates {lam : YoungDiagram}
    (t : YoungTableau lam) (μ : lam.card.Partition) (h : ¬(shapePartition lam).Dominates μ) :
    (permutationModule (R := R) μ).ρ.asAlgebraHom (columnAntisymmetrizer (R := R) t) = 0 := by
  refine (permutationModuleBasis (R := R) μ).ext fun q => ?_
  rw [MonoidAlgebra.basis_apply, LinearMap.zero_apply]
  by_contra hne
  exact h (dominates_of_asAlgebraHom_columnAntisymmetrizer_ne_zero t μ q hne)

/-- The column antisymmetrizer of a non-dominating shape annihilates each vector of `M^μ`. -/
theorem asAlgebraHom_columnAntisymmetrizer_apply_eq_zero_of_not_dominates {lam : YoungDiagram}
    (t : YoungTableau lam) (μ : lam.card.Partition) (h : ¬(shapePartition lam).Dominates μ)
    (x : (permutationModule (R := R) μ).V) :
    (permutationModule (R := R) μ).ρ.asAlgebraHom (columnAntisymmetrizer (R := R) t) x = 0 := by
  rw [asAlgebraHom_columnAntisymmetrizer_eq_zero_of_not_dominates t μ h, LinearMap.zero_apply]

/-- **James's dominance lemma for an arbitrary vector.**  If the column antisymmetrizer of a
`lam`-tableau does not annihilate some vector of `M^μ`, then the shape of `lam` dominates `μ`. -/
theorem dominates_of_asAlgebraHom_columnAntisymmetrizer_apply_ne_zero {lam : YoungDiagram}
    (t : YoungTableau lam) (μ : lam.card.Partition) {x : (permutationModule (R := R) μ).V}
    (hx : (permutationModule (R := R) μ).ρ.asAlgebraHom (columnAntisymmetrizer (R := R) t) x ≠ 0) :
    (shapePartition lam).Dominates μ := by
  by_contra h
  exact hx (asAlgebraHom_columnAntisymmetrizer_apply_eq_zero_of_not_dominates t μ h x)

end YoungTableau

end TauCeti
