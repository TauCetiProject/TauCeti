/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.InverseDescent
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MultiplicativeBasis

/-!
# Permutations by descents and inverse descents, and the Hall inner product

For a composition `α = (a_0, …, a_(k-1))` write `h_α = h_(a_0) ⋯ h_(a_(k-1))` for the product of the
complete homogeneous symmetric functions of its parts. For compositions `α` and `β` of `n`, the
Hall inner product `⟨h_α, h_β⟩` in the symmetric functions over a commutative ring `R` is the image
in `R` of the number of permutations `w` of `Fin n` such that `i + 1` is a partial sum of `α` for
every descent `i` of `w`, and a partial sum of `β` for every descent `i` of `w⁻¹`. Both sides count
the matrices of natural numbers with row sums the parts of `α` and column sums the parts of `β`.

This is the coarse form of the count of permutations with prescribed descent compositions for `w`
and `w⁻¹`. Descents are counted from `0`, so a descent `i` corresponds to the partial sum `i + 1`.
Let `N` be the number of `w` such that `{i + 1 | i is a descent of w}` is the set of interior
partial sums of `α`, and `{i + 1 | i is a descent of w⁻¹}` is the set of interior partial sums of
`β`. By inclusion and exclusion over the compositions coarser than `α` and `β`, the image of `N` in
`R` is the inner product of the corresponding alternating sums of the `h_γ`, the ribbon Schur
functions. The inclusion–exclusion step is not formalized here.

## Main results

* `hallInner_prod_blocksFun_of_stableHsymm_eq_natCard_perm_descentSet_subset_and_inv_subset`,
  in the namespace `TauCeti.SymmetricFunction`: `⟨h_α, h_β⟩` is the image in `R` of a number of
  permutations `w`, counted by the descents of `w` and of `w⁻¹`.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.23.
-/

public section

open DirectSum

namespace TauCeti.SymmetricFunction

variable {R : Type*} [CommRing R]

/-- **The Hall inner product `⟨h_α, h_β⟩` counts permutations by the descents of `w` and of
`w⁻¹`**: for compositions `α` and `β` of `n`, it is the number, cast to the coefficient ring `R`, of
permutations `w` of `Fin n` such that `i + 1` is a partial sum of `α` for every descent `i` of `w`,
and a partial sum of `β` for every descent `i` of `w⁻¹`. These conditions are stated as inclusions
between the boundaries of compositions. -/
theorem hallInner_prod_blocksFun_of_stableHsymm_eq_natCard_perm_descentSet_subset_and_inv_subset
    {n : ℕ} (α β : Composition n) :
    hallInner R (∏ i, (of _ (α.blocksFun i) (stableHsymm R (α.blocksFun i)) : SymmetricFunction R))
        (∏ j, (of _ (β.blocksFun j) (stableHsymm R (β.blocksFun j)) : SymmetricFunction R)) =
      Nat.card {w : Equiv.Perm (Fin n) //
        (Composition.ofDescentSet n (descentSet w)).boundaries ⊆ α.boundaries ∧
          (Composition.ofDescentSet n (descentSet ⇑w⁻¹)).boundaries ⊆ β.boundaries} := by
  rw [α.natCard_perm_descentSet_subset_and_inv_subset_eq_card β,
    hallInner_prod_of_stableHsymm_prod_of_stableHsymm]

end TauCeti.SymmetricFunction
