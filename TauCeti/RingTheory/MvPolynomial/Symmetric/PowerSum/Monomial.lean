/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.MergeCount
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis
import TauCeti.Combinatorics.Young.Partitions

/-!
# The monomial expansion of the power sums

Expanding a product of power sums `∏ᵢ p_{aᵢ} = ∏ᵢ (∑ₖ xₖ ^ aᵢ)` chooses a letter `φ i` of the
alphabet for each factor, so the coefficient of `x^d` counts the maps `φ` whose fibre over each
letter `k` has total weight `d k` (`TauCeti.coeff_prod_psum`). For the power-sum product
`p_μ = p_{μ₀} p_{μ₁} ⋯` of a partition, and the sorted monomial `x₀^{ν₀} x₁^{ν₁} ⋯` of a second
partition `ν`, these maps are the ways of merging the parts of `μ` into the parts of `ν`, counted
by `Nat.Partition.mergeCount μ ν`. Hence

`p_μ = ∑_ν mergeCount μ ν • m_ν`

in every finite alphabet (`TauCeti.psumPart_eq_sum_mergeCount_smul_msymm`): this is the
transition matrix `L(p, m)` from the power sums to the monomial symmetric polynomials. It is
triangular for dominance (`Nat.Partition.dominates_of_mergeCount_ne_zero`), with diagonal
entries `∏ⱼ mⱼ(μ)!` (`Nat.Partition.mergeCount_self`).

## Main results

* `TauCeti.coeff_prod_psum`: the coefficients of a product of power sums count maps with
  prescribed fibre weights.
* `TauCeti.coeff_psumPart_eq_mergeCount`: the coefficient of `p_μ` at a monomial of degree `n` is
  the number of merges of `μ` into the partition of the exponents of that monomial.
* `TauCeti.psumPart_eq_sum_mergeCount_smul_msymm`: **`p_μ = ∑_ν mergeCount μ ν • m_ν`**.
* `TauCeti.msymm_indiscrete`: `m_(n) = p_n` for `n ≠ 0`; in the expansion of `p_(n)` only the term
  of `(n)` survives, no other partition dominating the top `(n)` of the dominance order.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 6, the matrix `L(p, m)`.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Proposition 7.7.1.
-/

public section

open Finset MvPolynomial YoungDiagram Nat.Partition

namespace TauCeti

variable {σ : Type*} [Fintype σ] (R : Type*) [CommSemiring R] {n : ℕ}

/-- **Expanding a product of power sums**: `∏ᵢ p_{aᵢ} = ∑_φ ∏ᵢ x_{φ i} ^ aᵢ`, one letter `φ i` of
the alphabet being chosen for each factor. -/
theorem prod_psum_eq_sum_monomial {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ) :
    ∏ i, psum σ R (a i) = ∑ φ : ι → σ, monomial (∑ i, Finsupp.single (φ i) (a i)) 1 := by
  simp only [psum, X_pow_eq_monomial, Fintype.prod_sum, monomial_sum_one]

/-- **The coefficients of a product of power sums**: the coefficient of `x^d` in `∏ᵢ p_{aᵢ}` is the
number of maps `φ` from the factors to the alphabet such that, over each letter `k`, the factors
`i` with `φ i = k` have total weight `∑ aᵢ = d k`. -/
theorem coeff_prod_psum [DecidableEq σ] {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ)
    (d : σ →₀ ℕ) :
    (∏ i, psum σ R (a i)).coeff d = #{φ : ι → σ | ∀ k, ∑ i with φ i = k, a i = d k} := by
  rw [prod_psum_eq_sum_monomial, coeff_sum]
  simp only [coeff_monomial]
  rw [sum_boole]
  -- The exponent vector of the monomial chosen by `φ` records the fibre weights of `φ`.
  congr 3
  ext φ
  simp only [Finsupp.ext_iff, sum_apply, Finsupp.single_apply, ← sum_filter, eq_comm]

/-- **The power-sum product of a partition, factor by factor**: `p_μ = ∏ᵢ p_{μᵢ}`, the parts
`μ₀ ≥ μ₁ ≥ ⋯` being numbered by the rows of the Young diagram of `μ`. -/
theorem psumPart_eq_prod_psum_rowLen (μ : n.Partition) :
    psumPart σ R μ = ∏ i : Fin μ.parts.card, psum σ R ((ofPartition μ).rowLen i) := by
  rw [psumPart, prod_rowLen_ofPartition]

/-- **The coefficients of a power-sum product**: the coefficient of `x^d` in `p_μ` is the number of
maps `φ` from the parts of `μ` to the alphabet such that the parts sent to each letter `k` add up
to `d k`. -/
theorem coeff_psumPart [DecidableEq σ] (μ : n.Partition) (d : σ →₀ ℕ) :
    (psumPart σ R μ).coeff d =
      #{φ : Fin μ.parts.card → σ | ∀ k, ∑ i with φ i = k, (ofPartition μ).rowLen i = d k} := by
  rw [psumPart_eq_prod_psum_rowLen, coeff_prod_psum]

/-- **The coefficient of `p_μ` at the sorted monomial of `ν` is the merge count**: in an alphabet
with at least as many letters as `ν` has parts, the coefficient of `x₀^{ν₀} x₁^{ν₁} ⋯` in `p_μ` is
the number of ways of merging the parts of `μ` into those of `ν`. -/
theorem coeff_partWeight_psumPart (μ ν : n.Partition) (hν : ν.parts.card ≤ Fintype.card σ) :
    (psumPart σ R μ).coeff (partWeight σ ν) = mergeCount μ ν := by
  classical
  set e := Fintype.equivFin σ
  rw [coeff_psumPart, mergeCount_eq_card μ ν (g := e.symm ∘ Fin.castLE hν)
    (e.symm.injective.comp (Fin.castLE_injective hν)) (w := partWeight σ ν)
    (fun j => by simp [e]) fun _ => partWeight_eq_zero_of_notMem_range hν]

/-- **The coefficients of `p_μ` are merge counts**: at a monomial of total degree `n`, the
coefficient of `p_μ` is the number of ways of merging the parts of `μ` into those of the partition
of the exponents of the monomial. -/
theorem coeff_psumPart_eq_mergeCount [DecidableEq σ] (μ : n.Partition) {d : σ →₀ ℕ}
    (hd : d.degree = n) :
    (psumPart σ R μ).coeff d = mergeCount μ (weightPartition d hd) := by
  rw [coeff_eq_coeff_partWeight (psumPart_isSymmetric R μ) hd,
    coeff_partWeight_psumPart R μ _ (card_parts_weightPartition_le d hd)]

/-- **The monomial expansion of a power-sum product**: `p_μ = ∑_ν mergeCount μ ν • m_ν`, where
`mergeCount μ ν` is the number of ways of merging the parts of `μ` into those of `ν`. The sum runs
over every partition of `n`: those with more parts than the alphabet has letters contribute
nothing, their monomial symmetric polynomial vanishing there. -/
theorem psumPart_eq_sum_mergeCount_smul_msymm [DecidableEq σ] (μ : n.Partition) :
    psumPart σ R μ = ∑ ν : n.Partition, (mergeCount μ ν : R) • msymm σ R ν := by
  ext d
  rw [coeff_sum]
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  by_cases hd : d.degree = n
  · rw [coeff_psumPart_eq_mergeCount R μ hd, sum_eq_single (weightPartition d hd)]
    · rw [coeff_msymm R _ hd, ite_eq_left rfl, mul_one]
    · exact fun ν _ hne => by rw [coeff_msymm R ν hd, ite_eq_right fun hw => hne hw.symm, mul_zero]
    · exact fun hmem => absurd (mem_univ _) hmem
  · rw [(isHomogeneous_psumPart R μ).coeff_eq_zero hd]
    exact (sum_eq_zero fun ν _ => by rw [coeff_msymm_eq_zero_of_degree_ne R ν hd, mul_zero]).symm

variable (σ) in
/-- **The monomial symmetric polynomial of the one-part partition `(n)` is the power sum** `p_n`,
for `n ≠ 0`: both are `∑ₖ xₖ ^ n`. -/
@[simp]
theorem msymm_indiscrete [DecidableEq σ] (hn : n ≠ 0) :
    msymm σ R (indiscrete n) = psum σ R n := by
  rw [← psumPart_indiscrete σ R hn, psumPart_eq_sum_mergeCount_smul_msymm,
    sum_eq_single_of_mem _ (mem_univ _) fun ν _ hν => ?_, mergeCount_self]
  · simp [indiscrete_parts hn]
  · rw [not_ne_iff.mp (mt dominates_of_mergeCount_ne_zero (mt dominates_indiscrete_iff.mp hν)),
      Nat.cast_zero, zero_smul]

end TauCeti
