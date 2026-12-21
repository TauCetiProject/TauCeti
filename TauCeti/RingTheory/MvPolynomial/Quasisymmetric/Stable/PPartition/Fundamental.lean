/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.PPartition.Fundamental
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Fundamental
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.PPartition

/-!
# The fundamental theorem of P-partitions in the quasisymmetric functions

The P-partition enumerator of the chain `Fin n` labelled by a word `u`, as a quasisymmetric function
of degree `n`, is the fundamental quasisymmetric function `F_α` of the descent composition `α` of
`u`, the composition of `n` whose interior partial sums are the `i + 1` for the descents `i` of `u`
(`TauCeti.stablePPartitionEnumerator_fin`). With the expansion of `K_(P,γ)` over the linear
extensions of `P` this is the fundamental theorem of P-partitions in `QSymⁿ`: for a poset `P` with
`n` elements and an injective labelling `γ` in a linear order,

`K_(P,γ) = ∑_w F_(comp(γ ∘ w))`,

the sum over the linear extensions `w : Fin n ≃ P` of `P`, where `comp(γ ∘ w)` is the descent
composition of the word `γ ∘ w`. Reading off coordinates in the fundamental basis, the coordinate of
`K_(P,γ)` at `F_α` is the number of linear extensions `w` whose word `γ ∘ w` has descent
composition `α`.

These are the statements `TauCeti.pPartitionEnumerator_fin` and
`TauCeti.pPartitionEnumerator_eq_sum_fundamentalQuasisymmetric` in each finite alphabet, assembled
over all alphabets at once.

## Main results

* `TauCeti.stablePPartitionEnumerator_fin`: the P-partition enumerator of a labelled chain is a
  fundamental quasisymmetric function.
* `TauCeti.stablePPartitionEnumerator_eq_sum_stableFundamentalQuasisymmetric`: the expansion of
  `K_(P,γ)` in the fundamental quasisymmetric functions.
* `TauCeti.stableFundamentalQuasisymmetricBasis_repr_stablePPartitionEnumerator`: the coordinates of
  `K_(P,γ)` in the fundamental basis count linear extensions by descent composition.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19.
* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984), Theorem 1.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, Theorem 5.2.11.
-/

public section

namespace TauCeti

open Function

variable {L : Type*} [LinearOrder L] {P : Type*} [Fintype P] [PartialOrder P] {n : ℕ}

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- **The P-partition enumerator of a labelled chain is a fundamental quasisymmetric function**:
for the chain `Fin n` labelled by a word `u`, `K_(Fin n, u)` is the `F_α` of the descent composition
`α` of `u`. -/
@[simp]
theorem stablePPartitionEnumerator_fin (u : Fin n → L) (hn : Fintype.card (Fin n) = n) :
    stablePPartitionEnumerator R u hn =
      stableFundamentalQuasisymmetric R (Composition.ofDescentSet n (descentSet u)) :=
  stableQuasisymmetricSubmodule_ext fun d => by simp

/-- **The fundamental theorem of P-partitions**: for a poset `P` with `n` elements and an injective
labelling `γ`, the P-partition enumerator `K_(P,γ)` is the sum, over the linear extensions
`w : Fin n ≃ P` of `P` (the bijections with `w.symm` strictly monotone), of the fundamental
quasisymmetric functions `F_α` of the descent compositions `α` of the words `γ ∘ w`. -/
theorem stablePPartitionEnumerator_eq_sum_stableFundamentalQuasisymmetric {γ : P → L}
    (hγ : Injective γ) (hn : Fintype.card P = n) [Fintype {w : Fin n ≃ P // StrictMono w.symm}] :
    stablePPartitionEnumerator R γ hn =
      ∑ w : {w : Fin n ≃ P // StrictMono w.symm},
        stableFundamentalQuasisymmetric R (Composition.ofDescentSet n (descentSet (γ ∘ w.val))) :=
  stableQuasisymmetricSubmodule_ext fun d => by
    simp [pPartitionEnumerator_eq_sum_fundamentalQuasisymmetric hγ hn]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- **The fundamental coordinates of the P-partition enumerator**: for an injective labelling `γ`
of a poset `P` with `n` elements, the coordinate of `K_(P,γ)` at `F_α` is the number of linear
extensions `w : Fin n ≃ P` of `P` such that the word `γ ∘ w` has descent composition `α`, a natural
number cast into `R`. -/
theorem stableFundamentalQuasisymmetricBasis_repr_stablePPartitionEnumerator {γ : P → L}
    (hγ : Injective γ) (hn : Fintype.card P = n) [Fintype {w : Fin n ≃ P // StrictMono w.symm}]
    (α : Composition n) :
    (stableFundamentalQuasisymmetricBasis R n).repr (stablePPartitionEnumerator R γ hn) α =
      (Finset.univ.filter fun w : {w : Fin n ≃ P // StrictMono w.symm} =>
        Composition.ofDescentSet n (descentSet (γ ∘ w.val)) = α).card := by
  simp [stablePPartitionEnumerator_eq_sum_stableFundamentalQuasisymmetric hγ hn,
    Finsupp.single_apply, eq_comm]

end CommRing

end TauCeti
