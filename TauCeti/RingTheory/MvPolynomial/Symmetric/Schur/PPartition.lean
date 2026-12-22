/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.PPartition
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import TauCeti.Combinatorics.Young.CellPoset

/-!
# Schur polynomials as P-partition enumerators

Label the cells of a Young diagram `μ` by any `γ` that increases from left to right along each row
and decreases from top to bottom down each column. The semistandard Young tableaux of shape `μ` with
entries below `n` are then the P-partitions of the poset of cells with values in `Fin n`
(`TauCeti.BoundedSSYT.pPartitionEquiv`), so the Schur polynomial `s_μ` in `n` variables is the
P-partition enumerator of the labelled poset of cells.

## Main results

* `TauCeti.diagramSchurPoly_eq_pPartitionEnumerator`: a Schur polynomial is the P-partition
  enumerator of its cells.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19, the proof of Theorem 7.19.7.
-/

public section

namespace TauCeti

open MvPolynomial

/-- **A Schur polynomial is a P-partition enumerator**: for a labelling `γ` of the cells of `μ` that
increases from left to right along each row and decreases from top to bottom down each column, the
Schur polynomial `s_μ` in `n` variables is the P-partition enumerator `K_(P,γ)` of the poset `P` of
cells of `μ`, ordered componentwise. -/
theorem diagramSchurPoly_eq_pPartitionEnumerator (n : ℕ) (R : Type*) [CommSemiring R]
    {μ : YoungDiagram} {L : Type*} [Preorder L] {γ : ↥μ.cells → L}
    (hrow : ∀ c d : ↥μ.cells, c.val.1 = d.val.1 → c.val.2 < d.val.2 → γ c < γ d)
    (hcol : ∀ c d : ↥μ.cells, c.val.2 = d.val.2 → c.val.1 < d.val.1 → γ d < γ c) :
    diagramSchurPoly n R μ = pPartitionEnumerator (Fin n) R γ := by
  classical
  rw [diagramSchurPoly_eq_sum, pPartitionEnumerator_def,
    Finset.sum_subtype _ (p := IsPPartition γ) (by simp)]
  refine Fintype.sum_equiv (BoundedSSYT.pPartitionEquiv hrow hcol) _ _ fun T => ?_
  simp only [BoundedSSYT.coe_pPartitionEquiv_apply]
  rw [← BoundedSSYT.prod_pow_weight_eq_prod_cells, monomial_eq, C_1, one_mul,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _]

end TauCeti
