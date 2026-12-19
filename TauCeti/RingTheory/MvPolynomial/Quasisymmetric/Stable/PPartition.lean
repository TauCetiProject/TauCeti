/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.PPartition
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Basis
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Reverse

/-!
# The P-partition enumerator as a quasisymmetric function

Let `P` be a finite poset with `n` elements and a labelling `γ : P → L`. The P-partition
enumerators `K_(P,γ)` in the alphabets `Fin d` (`TauCeti.pPartitionEnumerator`) are quasisymmetric,
homogeneous of degree `n` and compatible under setting the last variable to zero, so they form a
quasisymmetric function of degree `n`, `TauCeti.stablePPartitionEnumerator R γ hn`. The proof
`hn : Fintype.card P = n` records the degree, so that enumerators of different posets with `n`
elements lie in the same module.

Its coordinate at the monomial quasisymmetric function `M_α`, for a composition
`α = (a_0, …, a_(k-1))` of `n`, is the number of `(P, γ)`-partitions `P → Fin k` that take each
value `i` exactly `a_i` times, a natural number cast into `R`
(`TauCeti.stableMonomialQuasisymmetricBasis_repr_stablePPartitionEnumerator`).

The properties of the enumerators in finite alphabets hold for these quasisymmetric functions:
for an injective labelling `γ` in a linear order, `K_(P,γ)` is the sum, over the linear extensions
`w` of `P`, of the enumerators of the chains `Fin n` labelled by `γ ∘ w`; the enumerator of a
disjoint union is the product of the enumerators in the ring `QSym_R`; and, for labels in a linear
order, `K_(P,γ)` depends on `γ` only through the covering pairs it labels decreasingly. The reversal
`ρ` of `QSym_R` turns the enumerator of `P` into that of the dual poset, with the labels compared in
the reversed order.

## Main definitions

* `TauCeti.stablePPartitionEnumerator R γ hn`: the P-partition enumerator `K_(P,γ)` as a
  quasisymmetric function of degree `n`.

## Main results

* `TauCeti.stableMonomialQuasisymmetricBasis_repr_stablePPartitionEnumerator`: the monomial
  coordinates of `K_(P,γ)`.
* `TauCeti.stablePPartitionEnumerator_eq_sum_stablePPartitionEnumerator_comp`: the expansion of
  `K_(P,γ)` over the linear extensions of `P`.
* `TauCeti.of_stablePPartitionEnumerator_sumElim`: the enumerator of a disjoint union is the
  product.
* `TauCeti.stablePPartitionEnumerator_congr_label`: the dependence on the labelling.
* `TauCeti.stableQuasisymmetricReverse_stablePPartitionEnumerator`: the reversal of `K_(P,γ)`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19.
* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984), Theorem 1.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, §5.2.
-/

public section

namespace TauCeti

open MvPolynomial Function

variable {R : Type*} [CommSemiring R] {P L : Type*} [Fintype P] [PartialOrder P] {n : ℕ}

section LT

variable [LT L]

variable (R) in
/-- **The P-partition enumerator** `K_(P,γ)` of a poset `P` with `n` elements and a labelling `γ`,
as a quasisymmetric function of degree `n`: the compatible family of the P-partition enumerators
`TauCeti.pPartitionEnumerator (Fin d) R γ` in all finite alphabets. -/
noncomputable def stablePPartitionEnumerator (γ : P → L) (hn : Fintype.card P = n) :
    stableQuasisymmetricSubmodule R n :=
  ⟨fun d => pPartitionEnumerator (Fin d) R γ, mem_stableQuasisymmetricSubmodule.mpr fun d =>
    ⟨isQuasisymmetric_pPartitionEnumerator γ, hn ▸ isHomogeneous_pPartitionEnumerator γ,
      aeval_snoc_zero_pPartitionEnumerator d γ⟩⟩

/-- The projection of `K_(P,γ)` to `d` variables is the P-partition enumerator in the alphabet
`Fin d`. -/
@[simp]
theorem stableQuasisymmetricProj_stablePPartitionEnumerator (d : ℕ) (γ : P → L)
    (hn : Fintype.card P = n) :
    stableQuasisymmetricProj R n d (stablePPartitionEnumerator R γ hn) =
      pPartitionEnumerator (Fin d) R γ := by
  rw [stablePPartitionEnumerator, stableQuasisymmetricProj_mk]

open Classical in
/-- **The monomial coordinates of the P-partition enumerator**: for a composition
`α = (a_0, …, a_(k-1))` of `n`, the coordinate of `K_(P,γ)` at `M_α` is the number of
`(P, γ)`-partitions `f : P → Fin k` that take each value `i` exactly `a_i` times, a natural number
cast into `R`. -/
@[simp]
theorem stableMonomialQuasisymmetricBasis_repr_stablePPartitionEnumerator (γ : P → L)
    (hn : Fintype.card P = n) (α : Composition n) :
    (stableMonomialQuasisymmetricBasis R n).repr (stablePPartitionEnumerator R γ hn) α =
      (Finset.univ.filter fun f : P → Fin α.length =>
        IsPPartition γ f ∧ ∀ i, (Finset.univ.filter (f · = i)).card = α.blocksFun i).card := by
  rw [stableMonomialQuasisymmetricBasis_repr_apply _ α strictMono_id,
    stableQuasisymmetricProj_stablePPartitionEnumerator, coeff_pPartitionEnumerator,
    Finset.filter_filter]
  simp [Finsupp.ext_iff, Finsupp.single_apply, eq_comm]

/-- The P-partition enumerator of the empty poset is the quasisymmetric function `1`. -/
@[simp]
theorem of_stablePPartitionEnumerator_of_isEmpty [IsEmpty P] (γ : P → L)
    (hn : Fintype.card P = n) :
    DirectSum.of _ n (stablePPartitionEnumerator R γ hn) = (1 : QuasisymmetricFunction R) :=
  QuasisymmetricFunction.ext_specialization fun d => by simp

/-- **The P-partition enumerator of a disjoint union is the product of the enumerators** in the
ring of quasisymmetric functions: for the disjoint union `P ⊕ Q`, with no relations between the two
parts, labelled by `Sum.elim γ δ`, `K_(P ⊕ Q, Sum.elim γ δ) = K_(P,γ) K_(Q,δ)`. -/
theorem of_stablePPartitionEnumerator_sumElim {Q : Type*} [Fintype Q] [PartialOrder Q] {k m : ℕ}
    (γ : P → L) (δ : Q → L) (hk : Fintype.card (P ⊕ Q) = k) (hn : Fintype.card P = n)
    (hm : Fintype.card Q = m) :
    (DirectSum.of _ k (stablePPartitionEnumerator R (Sum.elim γ δ) hk) :
        QuasisymmetricFunction R) =
      DirectSum.of _ n (stablePPartitionEnumerator R γ hn) *
        DirectSum.of _ m (stablePPartitionEnumerator R δ hm) :=
  QuasisymmetricFunction.ext_specialization fun d => by simp

/-- **The reversal passes to the dual poset**: the reversal `ρ` of the order of the variables sends
`K_(P,γ)` to the P-partition enumerator of the dual poset `Pᵒᵈ`, with the labels compared in the
reversed order. -/
@[simp]
theorem stableQuasisymmetricReverse_stablePPartitionEnumerator (γ : P → L)
    (hn : Fintype.card P = n) :
    stableQuasisymmetricReverse R n (stablePPartitionEnumerator R γ hn) =
      stablePPartitionEnumerator R (OrderDual.toDual ∘ γ ∘ OrderDual.ofDual : Pᵒᵈ → Lᵒᵈ)
        ((Fintype.card_orderDual P).trans hn) :=
  stableQuasisymmetricSubmodule_ext fun d => by
    simp [rename_pPartitionEnumerator_of_strictAnti Fin.rev_strictAnti Fin.rev_surjective]

end LT

section LinearOrder

variable [LinearOrder L]

/-- **The P-partition enumerator depends on the labelling only through its descents along
covering pairs**: if two labellings `γ` and `γ'` label the same covering pairs `s ⋖ t`
decreasingly, then `K_(P,γ) = K_(P,γ')`. -/
theorem stablePPartitionEnumerator_congr_label {L' : Type*} [LinearOrder L'] {γ : P → L}
    {γ' : P → L'} (hn : Fintype.card P = n) (h : ∀ ⦃s t⦄, s ⋖ t → (γ t < γ s ↔ γ' t < γ' s)) :
    stablePPartitionEnumerator R γ hn = stablePPartitionEnumerator R γ' hn :=
  stableQuasisymmetricSubmodule_ext fun d => by simp [pPartitionEnumerator_congr_label h]

open Classical in
/-- **The expansion of the P-partition enumerator over linear extensions**: for an injective
labelling `γ` of a poset `P` with `n` elements, `K_(P,γ)` is the sum, over the linear extensions
`w : Fin n ≃ P` of `P` (the bijections with `w.symm` strictly monotone), of the enumerators
`K_(Fin n, γ ∘ w)` of the labelled chains. -/
theorem stablePPartitionEnumerator_eq_sum_stablePPartitionEnumerator_comp {γ : P → L}
    (hγ : Injective γ) (hn : Fintype.card P = n) :
    stablePPartitionEnumerator R γ hn =
      ∑ w : {w : Fin n ≃ P // StrictMono w.symm},
        stablePPartitionEnumerator R (γ ∘ w.val) (Fintype.card_fin n) := by
  subst hn
  exact stableQuasisymmetricSubmodule_ext fun d => by
    simp [pPartitionEnumerator_eq_sum_pPartitionEnumerator_comp hγ]

end LinearOrder

end TauCeti
