/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.GaleRyser
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary

/-!
# The elementary symmetric polynomials in the monomial basis

For a partition `μ` of `n`, the product `e_μ = e_{μ₁} ⋯ e_{μ_k}` of elementary symmetric
polynomials expands in the monomial symmetric polynomials as

`e_μ = ∑_ν M_{μν} m_ν`,

where `M_{μν}` (`Nat.Partition.zeroOneMatrixCount`) is the number of `0`-`1` matrices whose row
sums are the parts of `μ` and whose column sums are the parts of `ν`. The factor `e_{μᵢ}` is the
sum of the squarefree monomials `∏_{k ∈ t} x_k` over the sets `t` of `μᵢ` letters; choosing one
such set `Aᵢ` in each factor, the product of the chosen monomials is `x^e` exactly when every
letter `k` lies in `e k` of the sets (`TauCeti.coeff_prod_esymm`). At the sorted monomial of `ν`,
the families of sets are the rows of the `0`-`1` matrices counted by `M_{μν}`
(`Nat.Partition.zeroOneMatrixCount_eq_card`). This is the expansion in every finite alphabet, over
every commutative semiring.

By the Gale–Ryser theorem (`Nat.Partition.zeroOneMatrixCount_ne_zero_iff`), the coefficient
`M_{μν}` is nonzero exactly when the conjugate `μᵗ` dominates `ν`, and `M_{μμᵗ} = 1`
(`Nat.Partition.zeroOneMatrixCount_conjugate`): with its rows indexed by `μᵗ`, the matrix
`(M_{μν})` is unitriangular for the dominance order.

## Main results

* `TauCeti.coeff_prod_esymm`: the coefficient of `x^e` in `e_{r₁} ⋯ e_{r_k}` counts the families of
  sets of letters, the `i`-th of size `rᵢ`, in which each letter `k` lies in `e k` of the sets.
* `TauCeti.coeff_partWeight_esymmPart`: the coefficient of `e_μ` at the sorted monomial of `ν` is
  `M_{μν}`.
* `TauCeti.esymmPart_eq_sum_zeroOneMatrixCount_smul_msymm`: **`e_μ = ∑_ν M_{μν} m_ν`**.
* `TauCeti.coeff_esymmPart_eq_zeroOneMatrixCount`: the coefficient of `e_μ` at any monomial `x^e`
  of degree `n` is `M_{μν}` for the partition `ν` of the exponents of `e`.
* `TauCeti.msymm_ones`: `m_{(1ⁿ)} = e_n`; in the Kostka expansion of the Schur polynomial
  `s_{(1ⁿ)} = e_n` only the term of `(1ⁿ)` survives, the bottom of the dominance order dominating
  no other partition.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 6: the transition matrix `M(e, m)` from the `e_μ` to the `m_ν` counts `0`-`1` matrices
  with prescribed margins.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Proposition 7.4.1.
-/

public section

open MvPolynomial Finset

namespace TauCeti

open YoungDiagram (ofPartition)

variable {σ : Type*} [Fintype σ] (R : Type*) [CommSemiring R] {n : ℕ}

/-- **The coefficients of a product of elementary symmetric polynomials count families of sets**:
the coefficient of `x^e` in `e_{r₁} ⋯ e_{r_k}` is the number of families of sets of letters whose
`i`-th set has `rᵢ` elements and in which each letter `k` lies in exactly `e k` of the sets. -/
theorem coeff_prod_esymm [DecidableEq σ] {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℕ)
    (e : σ →₀ ℕ) :
    (∏ i, esymm σ R (r i)).coeff e =
      #{A ∈ Fintype.piFinset fun i => powersetCard (r i) univ | ∀ k, #{i | k ∈ A i} = e k} := by
  simp_rw [esymm, prod_univ_sum, coeff_sum, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun A _ => ?_
  -- The monomial chosen by `A` has exponent at `k` the number of sets of `A` containing `k`.
  have hA : ∏ i, ∏ k ∈ A i, (X k : MvPolynomial σ R) = ∏ k, X k ^ #{i | k ∈ A i} := by
    rw [prod_comm' (t' := univ) (s' := fun k => {i | k ∈ A i}) (by simp)]
    simp_rw [prod_const]
  rw [hA, coeff_prod_X_pow, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine if_congr ?_ rfl rfl
  simp [Finsupp.ext_iff, eq_comm]

/-- **The coefficient of `e_μ` at the sorted monomial of `ν` is `M_{μν}`**, in an alphabet with at
least as many letters as `ν` has parts. -/
theorem coeff_partWeight_esymmPart (μ ν : n.Partition) (hν : ν.parts.card ≤ Fintype.card σ) :
    (esymmPart σ R μ).coeff (partWeight σ ν) = μ.zeroOneMatrixCount ν := by
  classical
  set e := Fintype.equivFin σ
  rw [esymmPart, ← YoungDiagram.prod_rowLen_ofPartition, coeff_prod_esymm,
    Nat.Partition.zeroOneMatrixCount_eq_card μ ν (g := e.symm ∘ Fin.castLE hν)
      (e.symm.injective.comp (Fin.castLE_injective hν)) (w := partWeight σ ν)
      (fun j => by simp [e]) fun _ => partWeight_eq_zero_of_notMem_range hν]

variable [DecidableEq σ]

/-- **The coefficients of `e_μ` are the numbers `M_{μν}`**: the coefficient of `e_μ` at a monomial
`x^e` of degree `n` is `M_{μν}` for the partition `ν` of the exponents of `e`. -/
theorem coeff_esymmPart_eq_zeroOneMatrixCount (μ : n.Partition) {e : σ →₀ ℕ}
    (he : e.degree = n) :
    (esymmPart σ R μ).coeff e = μ.zeroOneMatrixCount (weightPartition e he) := by
  -- `e_μ` is symmetric, so its coefficient at `x^e` is the one at the sorted monomial.
  obtain ⟨hs, -⟩ := mem_symmetricHomogeneousSubmodule.mp
    (esymmPart_mem_symmetricHomogeneousSubmodule (σ := σ) (R := R) μ)
  rw [coeff_eq_coeff_partWeight hs he,
    coeff_partWeight_esymmPart R μ _ (card_parts_weightPartition_le e he)]

variable (σ) in
/-- **The monomial expansion of `e_μ`**: `e_μ = ∑_ν M_{μν} m_ν`, the coefficients being the
numbers of `0`-`1` matrices with row sums the parts of `μ` and column sums the parts of `ν`. The
sum runs over every partition of `n`: those with more parts than the alphabet has letters
contribute nothing, their monomial symmetric polynomial vanishing there. -/
theorem esymmPart_eq_sum_zeroOneMatrixCount_smul_msymm (μ : n.Partition) :
    esymmPart σ R μ = ∑ ν : n.Partition, (μ.zeroOneMatrixCount ν : R) • msymm σ R ν :=
  eq_sum_smul_msymm_of_coeff (mem_symmetricHomogeneousSubmodule.mp
    (esymmPart_mem_symmetricHomogeneousSubmodule (σ := σ) (R := R) μ)).2 _
    fun _ hd => coeff_esymmPart_eq_zeroOneMatrixCount R μ hd

variable (σ) in
/-- **The monomial symmetric polynomial of `(1ⁿ)` is the `n`-th elementary symmetric
polynomial**, `m_{(1ⁿ)} = e_n`: both are the sum of the squarefree monomials of degree `n`. -/
@[simp]
theorem msymm_ones (n : ℕ) : msymm σ R (Nat.Partition.ones n) = esymm σ R n := by
  rw [← schurPoly_ones, schurPoly_eq_sum_kostkaNumber_smul_msymm,
    sum_eq_single_of_mem _ (mem_univ _) fun ν _ hν => ?_, kostkaNumber_self, Nat.cast_one, one_smul]
  rw [kostkaNumber_eq_zero_of_not_dominates (mt Nat.Partition.ones_dominates_iff.mp hν),
    Nat.cast_zero, zero_smul]

end TauCeti

/-- Over a nontrivial commutative semiring the elementary products that vanish are exactly
those having a part larger than the number of variables. -/
@[simp]
theorem MvPolynomial.esymmPart_eq_zero_iff {σ R : Type*} [Fintype σ] [CommSemiring R]
    [Nontrivial R] {n : ℕ} {μ : n.Partition} :
    esymmPart σ R μ = 0 ↔ ∃ i ∈ μ.parts, Fintype.card σ < i := by
  refine ⟨fun h => ?_, fun ⟨_, hi, hlt⟩ => esymmPart_eq_zero_of_card_lt hi hlt⟩
  by_contra! hμ
  -- The monomial of the conjugate partition occurs exactly once.
  have hcard : μ.conjugate.parts.card ≤ Fintype.card σ := by
    rwa [Nat.Partition.card_conjugate_parts, Multiset.sup_le]
  have hc := TauCeti.coeff_partWeight_esymmPart R μ μ.conjugate hcard
  simp [h] at hc
