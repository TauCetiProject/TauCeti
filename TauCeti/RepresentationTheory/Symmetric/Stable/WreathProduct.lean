/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Cycle.Enumeration
public import TauCeti.GroupTheory.Perm.WreathProduct.CycleProduct
public import TauCeti.GroupTheory.Perm.WreathProduct.Embedding
public import TauCeti.RepresentationTheory.Symmetric.Partitions
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Adams.Basic
import TauCeti.RepresentationTheory.Symmetric.PermutationModule.PowerSum
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.WreathProduct

/-!
# Power sums of the cycle types of block permutations

An element `w = (f, v)` of the wreath product `Sym(κ) ≀ Sym(ι)` permutes `ι × κ`, permuting the
blocks `{i} × κ` by `v`. Let `p_(cyc(w))` be the product of the power sums `p_a`, for `a` running
over the cycle lengths of this permutation, fixed points included. A cycle `c` of `v` of length `ℓ`
with cycle product `g_c`, a permutation of `κ`, contributes the cycle lengths `ℓ a`, for `a` a cycle
length of `g_c`. Since the substitution `xᵢ ↦ xᵢ^ℓ` sends `p_a` to `p_(ℓ a)`, this gives

`p_(cyc(w)) = ∏_c ψ_ℓ(p_(cyc(g_c)))`,

the product over the cycles `c` of `v`, where `ψ_ℓ` is the Adams operation
`TauCeti.SymmetricFunction.adams`. The Frobenius characteristic of a character induced from
`Sₖ ≀ Sₘ` to `S_(mk)` is a weighted average of the functions `p_(cyc(w))`, and the formula writes
them in terms of the cycle types of permutations of one block. This is a step in the proof that, for
representations `σ` of `Sₖ` and `τ` of `Sₘ`, the characteristic of the character induced from the
representation `σ ≀ τ` of `Sₖ ≀ Sₘ` is a plethysm.

## Main results

* `TauCeti.SymmetricFunction.of_stablePsumPart_wreathEmbedding`: the formula for the block embedding
  `TauCeti.wreathEmbedding` of `Sₖ ≀ Sₘ` in `S_(mk)`, with cycle types read as partitions of `m * k`
  and of `k`.

For finite types `ι` and `κ` in place of `Fin m` and `Fin k`, the formula is
`TauCeti.SymmetricFunction.of_stablePsumPart_partition_imprimitiveToPerm`.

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

/-- **The power-sum product of the cycle type of an element of `Sₖ ≀ Sₘ` in `S_(mk)`**:
`p_(cyc(w)) = ∏_c ψ_ℓ(p_(cyc(g_c)))`, the product over the cycles `c` of the top permutation of `w`,
with `ℓ` the length of `c` and `g_c` its cycle product. The cycle types are the partitions of
`m * k` and of `k` that index the conjugacy classes. -/
theorem of_stablePsumPart_wreathEmbedding {k m : ℕ} (w : WreathProduct (Perm (Fin k)) (Fin m))
    [Fintype (orbitRel.Quotient (Subgroup.zpowers w.right) (Fin m))] :
    DirectSum.of _ (m * k) (stablePsumPart R
        ((partitionEquivConjClasses (m * k)).symm (ConjClasses.mk (wreathEmbedding k m w)))) =
      ∏ q : orbitRel.Quotient (Subgroup.zpowers w.right) (Fin m),
        adams R (minimalPeriod w.right q.out) (DirectSum.of _ k (stablePsumPart R
          ((partitionEquivConjClasses k).symm (ConjClasses.mk (cycleProduct w q.out))))) := by
  have h {n : ℕ} (d : ℕ) (π : Perm (Fin n)) :
      psumPart (Fin d) R ((partitionEquivConjClasses n).symm (ConjClasses.mk π)) =
        psumPart (Fin d) R π.partition :=
    psumPart_eq_psumPart_partition R ((partitionEquivConjClasses n).apply_symm_apply _).symm
  refine ext_specialization fun d ↦ ?_
  simp only [map_prod, specialization_adams, specialization_of,
    coe_stableSymmetricProj_stablePsumPart, h, wreathEmbedding_apply,
    psumPart_partition_permCongr, psumPart_partition_imprimitiveToPerm]

end SymmetricFunction

end TauCeti
