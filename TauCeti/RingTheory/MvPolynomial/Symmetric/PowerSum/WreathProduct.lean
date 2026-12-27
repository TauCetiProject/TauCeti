/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.WreathProduct.CycleProduct
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic

/-!
# Power-sum polynomials of the cycle types of block permutations

An element `w = (f, v)` of the wreath product `Sym(κ) ≀ Sym(ι)` permutes `ι × κ`, permuting the
blocks `{i} × κ` by `v`. A cycle of `v` of length `ℓ` with cycle product `g`, a permutation of `κ`,
contributes to the cycle type of `w` the lengths `ℓ a`, for `a` running over the cycle lengths of
`g`, fixed points included. The substitution `xᵢ ↦ xᵢ^ℓ`, which is `MvPolynomial.expand ℓ`, sends
the power sum `p_a` to `p_(ℓ a)`, so the power-sum product of the cycle type of `w` is the product
over the cycles of `v` of the power-sum products of the cycle types of the `g` after these
substitutions.

The version for symmetric functions, without an alphabet, is in
`TauCeti/RingTheory/MvPolynomial/Symmetric/Stable/Adams/WreathProduct.lean`.

## Main results

* `TauCeti.psumPart_partition_imprimitiveToPerm`: the power-sum product of the cycle type of a block
  permutation.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Appendix A.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/SymmetricGroupCharacter/WreathInduction.lean`: the proof follows that
  of `EnumerativeCombinatorics.psumPartFun_wreathToPerm`, which states the formula for power series
  over `ℚ`.
-/

public section

namespace TauCeti

open Equiv Function MulAction MvPolynomial

open WreathProduct (cycleProduct imprimitiveToPerm)

variable (R : Type*) [CommSemiring R]

/-- **The power-sum product of the cycle type of a block permutation**, in a finite alphabet: each
cycle of the top permutation of `w`, of length `ℓ` and with cycle product `g`, contributes the
power-sum product of the cycle type of `g` with every variable raised to the power `ℓ`. -/
theorem psumPart_partition_imprimitiveToPerm {σ ι κ : Type*} [Fintype σ] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (w : WreathProduct (Perm κ) ι)
    [Fintype (orbitRel.Quotient (Subgroup.zpowers w.right) ι)] :
    psumPart σ R (imprimitiveToPerm (Perm κ) ι κ w).partition =
      ∏ q : orbitRel.Quotient (Subgroup.zpowers w.right) ι,
        expand (minimalPeriod w.right q.out) (psumPart σ R (cycleProduct w q.out).partition) := by
  rw [psumPart, WreathProduct.parts_partition_imprimitiveToPerm, ← Multiset.coe_mapAddMonoidHom,
    map_sum, Multiset.prod_sum]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  simp [psumPart, map_multiset_prod, psum, pow_mul', Function.comp_def]

end TauCeti
