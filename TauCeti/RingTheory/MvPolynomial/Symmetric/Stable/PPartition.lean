/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.PPartition
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.PPartition

/-!
# Schur functions as P-partition enumerators

Label the cells of a Young diagram `μ` by any `γ` that never decreases from left to right along a
row and decreases from top to bottom down each column. Then the Schur function `s_μ`, viewed as a
quasisymmetric function, is the P-partition enumerator of the poset of cells of `μ`. This is the
identity `TauCeti.diagramSchurPoly_eq_pPartitionEnumerator` of polynomials, in all finite alphabets
at once.

The linear extensions of the poset of cells are the standard Young tableaux of shape `μ`
(`TauCeti.StandardYoungTableau.linearExtensionEquiv`). So, for an injective `γ` with values
in a linear order, the expansion of the P-partition enumerator over linear extensions
(`TauCeti.stablePPartitionEnumerator_eq_sum_stablePPartitionEnumerator_comp`) is an expansion of
`s_μ` over these tableaux.

## Main results

* `TauCeti.stableSymmetricToQuasisymmetric_stableSchur_eq_stablePPartitionEnumerator`: as a
  quasisymmetric function, `s_μ` is the P-partition enumerator of the cells of `μ`.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19, the proof of Theorem 7.19.7.
-/

public section

namespace TauCeti

/-- **A Schur function is a P-partition enumerator**: for a labelling `γ` of the cells of `μ` that
never decreases from left to right along a row and decreases from top to bottom down each column,
the Schur function `s_μ`, as a quasisymmetric function, is the P-partition enumerator `K_(P,γ)` of
the poset `P` of cells of `μ`, ordered componentwise. -/
theorem stableSymmetricToQuasisymmetric_stableSchur_eq_stablePPartitionEnumerator (R : Type*)
    [CommSemiring R] {μ : YoungDiagram} {L : Type*} [LT L] {γ : ↥μ.cells → L}
    (hrow : ∀ c d : ↥μ.cells, c.val.1 = d.val.1 → c.val.2 < d.val.2 → ¬ γ d < γ c)
    (hcol : ∀ c d : ↥μ.cells, c.val.2 = d.val.2 → c.val.1 < d.val.1 → γ d < γ c) :
    stableSymmetricToQuasisymmetric R μ.card (stableSchur R (shapePartition μ)) =
      stablePPartitionEnumerator R γ (Fintype.card_coe μ.cells) :=
  stableQuasisymmetricSubmodule_ext fun d => by
    simp [diagramSchurPoly_eq_pPartitionEnumerator d R hrow hcol]

end TauCeti
