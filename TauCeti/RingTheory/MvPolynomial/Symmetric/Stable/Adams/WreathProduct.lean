/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Cycle.Enumeration
public import TauCeti.GroupTheory.Perm.WreathProduct.CycleProduct
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Adams.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.WreathProduct

/-!
# Adams operations and the cycle types of block permutations

Let a group `D` act on a finite set `κ`. An element `w = (f, v)` of the wreath product `D ≀ Sym(ι)`
permutes `ι × κ`, permuting the blocks `{i} × κ` by `v`. Let `p_(cyc(w))` be the product of the
power sums `p_a`, for `a` running over the cycle lengths of this permutation, fixed points included.
A cycle `c` of `v` of length `ℓ` with cycle product `g_c` contributes the cycle lengths `ℓ a`, for
`a` a cycle length of `g_c` on `κ`. Since the substitution `xᵢ ↦ xᵢ^ℓ` sends `p_a` to `p_(ℓ a)`,
this gives

`p_(cyc(w)) = ∏_c ψ_ℓ(p_(cyc(g_c)))`,

the product over the cycles `c` of `v`, where `ψ_ℓ` is the Adams operation
`TauCeti.SymmetricFunction.adams`.

In a finite alphabet, where `ψ_ℓ` is `MvPolynomial.expand ℓ`, the formula is
`TauCeti.psumPart_partition_imprimitiveToPerm`. For the block embedding of `Sₖ ≀ Sₘ` in `S_(mk)` it
is `TauCeti.SymmetricFunction.of_stablePsumPart_wreathEmbedding`.

## Main results

* `TauCeti.SymmetricFunction.of_stablePsumPart_partition_imprimitiveToPerm`: the power-sum product
  of the cycle type of a block permutation, in the ring of symmetric functions.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Appendix A.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999, Chapter 7,
  Appendix 2, Theorem A2.8.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/SymmetricGroupCharacter/WreathInduction.lean`: the formula is
  `EnumerativeCombinatorics.psumPartFun_wreathToPerm` there, for power series over `ℚ`.
-/

public section

namespace TauCeti

open Equiv Function MulAction MvPolynomial

open WreathProduct (cycleProduct imprimitiveToPerm)

namespace SymmetricFunction

variable (R : Type*) [CommSemiring R]

/-- **The power-sum product of the cycle type of a block permutation** is a product over the cycles
of its top permutation: a cycle of length `ℓ` with cycle product `g` contributes `ψ_ℓ(p_(cyc(g)))`,
where `cyc(g)` is the cycle type of `g` on `κ`, fixed points included. -/
theorem of_stablePsumPart_partition_imprimitiveToPerm {ι κ D : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Group D] [MulAction D κ] (w : WreathProduct D ι)
    [Fintype (orbitRel.Quotient (Subgroup.zpowers w.right) ι)] :
    DirectSum.of _ (Fintype.card (ι × κ))
        (stablePsumPart R (imprimitiveToPerm D ι κ w).partition) =
      ∏ q : orbitRel.Quotient (Subgroup.zpowers w.right) ι,
        adams R (minimalPeriod w.right q.out) (DirectSum.of _ (Fintype.card κ)
          (stablePsumPart R (toPerm (cycleProduct w q.out) : Perm κ).partition)) :=
  ext_specialization fun d ↦ by
    simp [specialization_of, psumPart_partition_imprimitiveToPerm]

end SymmetricFunction

end TauCeti
