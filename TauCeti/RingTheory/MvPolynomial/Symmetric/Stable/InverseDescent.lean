/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.InverseDescent
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MultiplicativeBasis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Ribbon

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
The fine form replaces the `h_α` by the ribbon Schur functions `r_α`: the Hall inner product
`⟨r_α, r_β⟩` is the image in `R` of the number of permutations `w` of `Fin n` such that `w` has
descent composition `α` and `w⁻¹` has descent composition `β`, that is, such that
`{i + 1 | i is a descent of w}` is the set of interior partial sums of `α` and
`{i + 1 | i is a descent of w⁻¹}` is the set of interior partial sums of `β`. Since
`r_α = ∑_γ (-1)^(ℓ(α) - ℓ(γ)) h_γ` over the compositions `γ` coarser than `α`
(`TauCeti.SymmetricFunction.ribbonSchur_eq_sum_neg_one_pow_mul_prod_of_stableHsymm`), the fine
form follows from the coarse one by inclusion and exclusion
(`Composition.natCast_natCard_perm_descentSet_eq_and_inv_eq`).

For instance, for `n = 3` and `α = β = (2, 1)` the permutations `w` with descent set `{1}` are
`0 2 1` and `1 2 0` in one-line notation. The inverse of the first is itself, and the inverse of
the second is `2 0 1`, with descent set `{0}`, so `⟨r_(2,1), r_(2,1)⟩ = 1`.

## Main results

* `hallInner_prod_blocksFun_of_stableHsymm_eq_natCard_perm_descentSet_subset_and_inv_subset`,
  in the namespace `TauCeti.SymmetricFunction`: `⟨h_α, h_β⟩` is the image in `R` of a number of
  permutations `w`, counted by the descents of `w` and of `w⁻¹`.
* `hallInner_ribbonSchur_eq_natCard_perm_descentSet_eq_and_inv_eq`, in the namespace
  `TauCeti.SymmetricFunction`: `⟨r_α, r_β⟩` is the image in `R` of the number of permutations `w`
  such that `w` has descent composition `α` and `w⁻¹` has descent composition `β`.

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

/-- **The Hall inner product `⟨r_α, r_β⟩` of two ribbon Schur functions counts permutations by the
descent compositions of `w` and of `w⁻¹`**: for compositions `α` and `β` of `n`, it is the number,
cast to the coefficient ring `R`, of permutations `w` of `Fin n` such that `w` has descent
composition `α` and `w⁻¹` has descent composition `β`. -/
theorem hallInner_ribbonSchur_eq_natCard_perm_descentSet_eq_and_inv_eq {n : ℕ}
    (α β : Composition n) :
    hallInner R (ribbonSchur R α) (ribbonSchur R β) =
      Nat.card {w : Equiv.Perm (Fin n) //
        Composition.ofDescentSet n (descentSet w) = α ∧
          Composition.ofDescentSet n (descentSet ⇑w⁻¹) = β} := by
  -- Expand `r_α = π(R_α)` and `r_β = π(R_β)` in the `h_γ` and compare with the inclusion and
  -- exclusion formula, term by term.
  rw [Composition.natCast_natCard_perm_descentSet_eq_and_inv_eq,
    ← NoncommSymmetricFunction.toSymmetricFunction_ribbon,
    ← NoncommSymmetricFunction.toSymmetricFunction_ribbon, NoncommSymmetricFunction.ribbon_def,
    NoncommSymmetricFunction.ribbon_def]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    NoncommSymmetricFunction.toSymmetricFunction_hsymmComposition,
    hallInner_prod_blocksFun_of_stableHsymm_eq_natCard_perm_descentSet_subset_and_inv_subset,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..)

end TauCeti.SymmetricFunction
