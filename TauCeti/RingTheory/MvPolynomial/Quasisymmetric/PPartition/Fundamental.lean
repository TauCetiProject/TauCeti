/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Fundamental
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.PPartition
public import TauCeti.Combinatorics.Enumerative.PPartition.Chain

/-!
# P-partition enumerators in the fundamental quasisymmetric polynomials

The P-partition enumerator of the chain `Fin n` labelled by a word `u` is the fundamental
quasisymmetric polynomial `F_α` of the descent composition `α` of `u`, the composition of `n` whose
interior partial sums are the `i + 1` for the descents `i` of `u`
(`TauCeti.pPartitionEnumerator_fin`). The expansion of a P-partition enumerator over the linear
extensions of the poset is therefore an expansion in fundamental quasisymmetric polynomials: for a
poset `P` with `n` elements and an injective labelling `γ`, `K_(P,γ)` is the sum of the `F` of the
descent compositions of the words `γ ∘ w`, over the linear extensions `w : Fin n ≃ P` of `P`
(`TauCeti.pPartitionEnumerator_eq_sum_fundamentalQuasisymmetric`).

For the disjoint union of two chains this is the product rule for the fundamental quasisymmetric
polynomials (`TauCeti.fundamentalQuasisymmetric_mul`). Let `u` and `v` be
words of lengths `m` and `n` such that the letters of `u` and of `v` together are distinct. The
linear extensions `w : Fin (m + n) ≃ Fin m ⊕ Fin n` of the disjoint union are the ways to shuffle
the `m` positions of `u` with the `n` positions of `v`, keeping the order within each word, and
`Sum.elim u v ∘ w` is the shuffled word. The product of the `F` of the descent compositions of `u`
and `v` is the sum of the `F` of the descent compositions of the shuffles.

For a permutation `w` of `Fin n`, the words `i : Fin n → σ` with standardization `w` are, read along
`w⁻¹`, the P-partitions of the chain labelled by `w⁻¹` (`Tuple.standardize_eq_iff_isPPartition`).
So the sum of the monomials of these words is the `F_α` of the descent composition of `w⁻¹`
(`TauCeti.sum_prod_X_filter_standardize_eq`). Evaluated at a probability vector, it is Stanley's
law of a biased riffle shuffle: the probability that a random word with independent letters
standardizes to `w`.

## Main results

* `TauCeti.pPartitionEnumerator_fin`: the P-partition enumerator of a labelled chain.
* `TauCeti.sum_prod_X_filter_standardize_eq`: the words with a given standardization sum to a
  fundamental quasisymmetric polynomial.
* `TauCeti.pPartitionEnumerator_eq_sum_fundamentalQuasisymmetric`: the expansion of `K_(P,γ)` in
  fundamental quasisymmetric polynomials.
* `TauCeti.fundamentalQuasisymmetric_mul`: the product of two fundamental
  quasisymmetric polynomials is a sum over shuffles.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, §5.2.
* R. P. Stanley, *Generalized riffle shuffles and quasisymmetric functions*,
  arXiv:math/9912025v4; Annals of Combinatorics 5 (2001), 479–491, Theorem 2.1.
-/

public section

namespace TauCeti

open Function MvPolynomial

variable {σ R L : Type*} [Fintype σ] [LinearOrder σ] [CommSemiring R] [LinearOrder L]

/-- **The P-partition enumerator of a labelled chain is a fundamental quasisymmetric polynomial**:
for the chain `Fin n` labelled by a word `u`, it is the `F_α` of the descent composition `α` of
`u`. -/
@[simp]
theorem pPartitionEnumerator_fin {n : ℕ} (u : Fin n → L) :
    pPartitionEnumerator σ R u =
      fundamentalQuasisymmetric σ R (Composition.ofDescentSet n (descentSet u)) := by
  rw [pPartitionEnumerator_def, fundamentalQuasisymmetric_ofDescentSet]
  refine Finset.sum_congr (Finset.ext fun f => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPPartition_fin_iff_monotone_descentSet]

/-- **Standardization classes sum to fundamental quasisymmetric polynomials**: for a permutation
`w` of `Fin n`, the sum of the monomials `x_(i 0) ⋯ x_(i (n-1))` over the words `i : Fin n → σ`
with standardization `w` is the fundamental quasisymmetric polynomial `F_α` of the descent
composition `α` of `w⁻¹`, the sum of the monomials of the weakly increasing words that increase
strictly after every descent of `w⁻¹`. Evaluated at a probability vector, the left side is the
probability that a random word with independent letters standardizes to `w`. -/
theorem sum_prod_X_filter_standardize_eq (w : Equiv.Perm (Fin n)) :
    ∑ i : Fin n → σ with Tuple.standardize i = w, ∏ j, X (i j) =
      fundamentalQuasisymmetric σ R (Composition.ofDescentSet n (descentSet ⇑w⁻¹)) := by
  rw [← pPartitionEnumerator_fin, pPartitionEnumerator_def]
  -- Reading a word along `w⁻¹` turns the standardization class of `w` into the P-partitions of
  -- the chain labelled by `w⁻¹`, and permutes the factors of the monomial.
  refine Finset.sum_equiv (Equiv.arrowCongr w (Equiv.refl σ)) (fun i => ?_) fun i _ => ?_
  · have hi : Equiv.arrowCongr w (Equiv.refl σ) i = i ∘ ⇑w⁻¹ :=
      funext fun x => by simp [Equiv.Perm.inv_def]
    simp [Tuple.standardize_eq_iff_isPPartition, hi]
  · exact (Equiv.prod_comp w.symm fun j => X (i j)).symm

/-- **P-partition enumerators expand in fundamental quasisymmetric polynomials**: for a poset `P`
with `n` elements and an injective labelling `γ`, `K_(P,γ)` is the sum, over the linear extensions
`w : Fin n ≃ P` of `P` (the bijections with `w.symm` strictly monotone), of the `F_α` of the
descent composition `α` of the word `γ ∘ w`. -/
theorem pPartitionEnumerator_eq_sum_fundamentalQuasisymmetric {P : Type*} [Fintype P]
    [PartialOrder P] {γ : P → L} (hγ : Injective γ) {n : ℕ} (hn : Fintype.card P = n)
    [Fintype {w : Fin n ≃ P // StrictMono w.symm}] :
    pPartitionEnumerator σ R γ =
      ∑ w : {w : Fin n ≃ P // StrictMono w.symm},
        fundamentalQuasisymmetric σ R (Composition.ofDescentSet n (descentSet (γ ∘ w.val))) := by
  subst hn
  rw [pPartitionEnumerator_eq_sum_pPartitionEnumerator_comp hγ]
  -- The `Fintype` instance of the statement may differ from the one of the expansion.
  exact Finset.sum_congr (Finset.ext fun w => by simp only [Finset.mem_univ]) fun w _ =>
    pPartitionEnumerator_fin _

open Classical in
/-- **The product of two fundamental quasisymmetric polynomials is a sum over shuffles**: for words
`u` and `v` whose letters are all distinct, the product of the `F` of their descent compositions is
the sum of the `F` of the descent compositions of the shuffles of `u` and `v`. A shuffle is given by
a bijection `w : Fin (m + n) ≃ Fin m ⊕ Fin n` that lists the positions of `u`, and those of `v`, in
increasing order; its word is `Sum.elim u v ∘ w`.

Every composition is the descent composition of a permutation, by
`Composition.exists_perm_ofDescentSet_descentSet_eq`, and shifting the letters of `v` past those of
`u` does not change its descent set (`StrictMono.descentSet_comp`), so this computes every product
of two fundamental quasisymmetric polynomials. -/
theorem fundamentalQuasisymmetric_mul {m n : ℕ} {u : Fin m → L}
    {v : Fin n → L} (h : Injective (Sum.elim u v)) :
    fundamentalQuasisymmetric σ R (Composition.ofDescentSet m (descentSet u)) *
        fundamentalQuasisymmetric σ R (Composition.ofDescentSet n (descentSet v)) =
      ∑ w : {w : Fin (m + n) ≃ Fin m ⊕ Fin n // StrictMono w.symm},
        fundamentalQuasisymmetric σ R
          (Composition.ofDescentSet (m + n) (descentSet (Sum.elim u v ∘ w.val))) := by
  have hcard : Fintype.card (Fin m ⊕ Fin n) = m + n := by simp
  rw [← pPartitionEnumerator_fin, ← pPartitionEnumerator_fin, ← pPartitionEnumerator_sumElim,
    pPartitionEnumerator_eq_sum_fundamentalQuasisymmetric h hcard]

end TauCeti
