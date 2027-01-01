/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.NatMatrixCount
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HsymmPart
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial
import TauCeti.Algebra.MvPolynomial.Coeff

/-!
# The complete homogeneous symmetric polynomials in the monomial basis

For a partition `μ` of `n`, the product `h_μ = h_{μ₁} ⋯ h_{μ_k}` of complete homogeneous symmetric
polynomials expands in the monomial symmetric polynomials as

`h_μ = ∑_ν N_{μν} m_ν`,

where `N_{μν}` (`Nat.Partition.natMatrixCount`) is the number of matrices of natural numbers whose
row sums are the parts of `μ` and whose column sums are the parts of `ν`. In each factor `h_{μᵢ}`
choose a monomial of degree `μᵢ`; recording its exponents as the `i`-th row of a matrix, the
product of the chosen monomials is `x^e` exactly when the column sums of the matrix are `e`
(`TauCeti.coeff_prod_hsymm`). This is the expansion in every finite alphabet, over every
commutative semiring.

Comparing with the expansion through the Schur polynomials, `h_μ = ∑_ξ K_{ξμ} s_ξ` and
`s_ξ = ∑_ν K_{ξν} m_ν`, gives `N_{μν} = ∑_ξ K_{ξμ} K_{ξν}`
(`Nat.Partition.natMatrixCount_eq_sum_kostkaNumber_mul`), the numerical shadow of the
Robinson–Schensted–Knuth correspondence between matrices of natural numbers and pairs of
semistandard tableaux of the same shape.

Evaluating `h_n` at the monomials of degree `m`, each once, gives the polynomial whose
coefficient of `x^e` counts the multisets of `n` multisets of `m` letters in which each letter `i`
occurs `eᵢ` times in total (`TauCeti.coeff_aeval_hsymm_prod_map_X`). This is the plethysm `hₙ[hₘ]`
in finitely many variables.

## Main results

* `TauCeti.coeff_prod_hsymm`: the coefficient of `x^e` in `h_{r₁} ⋯ h_{r_k}` is the number, cast
  to the coefficient semiring, of matrices of natural numbers with row sums `r` and column sums `e`.
* `Nat.Partition.natMatrixCount_eq_sum_kostkaNumber_mul`: `N_{μν} = ∑_ξ K_{ξμ} K_{ξν}`.
* `TauCeti.hsymmPart_eq_sum_natMatrixCount_smul_msymm`: **`h_μ = ∑_ν N_{μν} m_ν`**.
* `TauCeti.hsymm_eq_sum_msymm`: `h_n = ∑_ν m_ν`, the sum of all monomials of degree `n`.
* `TauCeti.coeff_hsymmPart_eq_natMatrixCount`: the coefficient of `h_μ` at any monomial `x^e` of
  degree `n` is `N_{μν}` for the partition `ν` of the exponents of `e`.
* `TauCeti.coeff_aeval_hsymm_prod_map_X`: the coefficients of `h_n` evaluated at the monomials of
  degree `m` count multisets of `n` multisets of `m` letters.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 6: the transition matrix from the `h_μ` to the `m_ν` and its factorization through the
  Kostka matrix.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Proposition 7.5.1.
-/

public section

open MvPolynomial Finset

namespace TauCeti

open YoungDiagram (ofPartition)

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R] {n : ℕ}

/-- **The coefficients of a product of complete homogeneous symmetric polynomials count matrices**:
the coefficient of `x^e` in `h_{r₁} ⋯ h_{r_k}` is the number, cast to the coefficient semiring `R`,
of matrices of natural numbers whose `i`-th row sums to `rᵢ` and whose column sums are the exponents
of `e`. -/
theorem coeff_prod_hsymm {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℕ) (e : σ →₀ ℕ) :
    (∏ i, hsymm σ R (r i)).coeff e = #(marginMatrices r e) := by
  have hA (A : ι → σ → ℕ) :
      ∏ i, ∏ k, (X k : MvPolynomial σ R) ^ A i k = ∏ k, X k ^ ∑ i, A i k := by
    rw [prod_comm]
    simp_rw [prod_pow_eq_pow_sum]
  simp_rw [marginMatrices_def, hsymm_eq_sum_piAntidiag R, prod_univ_sum, filter_map, card_map, hA]
  rw [coeff_sum_prod_X_pow_eq_card_filter _ (fun (A : ι → σ → ℕ) k => ∑ i, A i k)]
  refine congrArg (fun s => (#s : R)) (filter_congr fun _ _ => ?_)
  simp only [Function.comp_apply, Equiv.toEmbedding_apply, Matrix.of_apply, funext_iff]

/-- **`hₙ` at the monomials of degree `m` counts multisets of multisets**: evaluate `h_n` at the
monomials of degree `m` in the variables `σ`, each once, indexed by the multisets of `m` letters.
The coefficient of `x^e` in the result is the number of multisets of `n` multisets of `m` letters
in which each letter `i` occurs `eᵢ` times in total. -/
theorem coeff_aeval_hsymm_prod_map_X (m n : ℕ) (e : σ →₀ ℕ) :
    (aeval (fun s : Sym σ m => ((s : Multiset σ).map (X : σ → MvPolynomial σ R)).prod)
        (hsymm (Sym σ m) R n)).coeff e =
      Nat.card {t : Sym (Sym σ m) n //
        Multiset.toFinsupp ((t : Multiset (Sym σ m)).bind (↑)) = e} := by
  rw [hsymm, map_sum, coeff_sum]
  simp only [Sym.val_eq_coe]
  -- The term of `t` is the monomial of the letters of all the multisets in `t`.
  have hterm (t : Sym (Sym σ m) n) :
      aeval (fun s : Sym σ m => ((s : Multiset σ).map (X : σ → MvPolynomial σ R)).prod)
          (((t : Multiset (Sym σ m)).map X).prod : MvPolynomial (Sym σ m) R) =
        monomial (Multiset.toFinsupp ((t : Multiset (Sym σ m)).bind (↑))) 1 := by
    rw [map_multiset_prod, Multiset.map_map, ← prod_map_X_eq_monomial, Multiset.map_bind,
      Multiset.prod_bind]
    simp
  refine (sum_congr rfl fun t _ =>
    congrArg (fun p : MvPolynomial σ R => p.coeff e) (hterm t)).trans ?_
  simp only [coeff_monomial, @eq_comm _ e, sum_boole, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- The coefficient of `h_μ` at the monomial `x^ν` whose exponents are the parts of `ν`, in the
alphabet with one letter per part of `ν`, is `N_{μν}`. -/
private theorem coeff_hsymmPart_rowLenWeight (μ ν : n.Partition) :
    (hsymmPart (Fin ν.parts.card) R μ).coeff (rowLenWeight ν.parts.card (ofPartition ν)) =
      μ.natMatrixCount ν := by
  rw [hsymmPart_eq_prod_hsymm_rowLen, coeff_prod_hsymm, Nat.Partition.natMatrixCount_eq_card,
    funext (rowLenWeight_apply (N := ν.parts.card) (μ := ofPartition ν))]

/-- **`N_{μν} = ∑_ξ K_{ξμ} K_{ξν}`**: the number of matrices of natural numbers with margins `μ`
and `ν` is the number of pairs of semistandard tableaux of a common shape, with contents `μ` and
`ν`. -/
theorem _root_.Nat.Partition.natMatrixCount_eq_sum_kostkaNumber_mul (μ ν : n.Partition) :
    μ.natMatrixCount ν = ∑ ξ : n.Partition, kostkaNumber ξ μ * kostkaNumber ξ ν := by
  have hd := degree_rowLenWeight_ofPartition ν le_rfl
  have h := coeff_hsymmPart_rowLenWeight (R := ℕ) μ ν
  rw [Nat.cast_id] at h
  rw [← h, hsymmPart_eq_sum_kostkaNumber_smul_schurPoly, coeff_sum]
  refine sum_congr rfl fun ξ _ => ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, coeff_schurPoly_eq_kostkaNumber ℕ ξ hd,
    weightPartition_rowLenWeight ν le_rfl, Nat.cast_id, Nat.cast_id, smul_eq_mul]

variable (σ R) in
/-- **The monomial expansion of `h_μ`**: `h_μ = ∑_ν N_{μν} m_ν`, the coefficients being the
numbers of matrices of natural numbers with row sums the parts of `μ` and column sums the parts of
`ν`. The sum runs over every partition of `n`: those with more parts than the alphabet has letters
contribute nothing, their monomial symmetric polynomial vanishing there. -/
theorem hsymmPart_eq_sum_natMatrixCount_smul_msymm (μ : n.Partition) :
    hsymmPart σ R μ = ∑ ν : n.Partition, (μ.natMatrixCount ν : R) • msymm σ R ν := by
  simp_rw [hsymmPart_eq_sum_kostkaNumber_smul_schurPoly σ μ,
    schurPoly_eq_sum_kostkaNumber_smul_msymm R, smul_sum, smul_smul,
    Nat.Partition.natMatrixCount_eq_sum_kostkaNumber_mul, Nat.cast_sum, Nat.cast_mul, sum_smul]
  exact sum_comm

variable (σ R) in
/-- **The complete homogeneous symmetric polynomial is the sum of the monomial symmetric
polynomials**: `h_n = ∑_{ν ⊢ n} m_ν`, the monomials of degree `n` being grouped by the partition of
their exponents. -/
theorem hsymm_eq_sum_msymm (n : ℕ) : hsymm σ R n = ∑ ν : n.Partition, msymm σ R ν :=
  (Fintype.sum_fiberwise (fun s : Sym σ n => Nat.Partition.ofSym s)
    fun s => (s.val.map X).prod).symm

/-- **The coefficients of `h_μ` are the numbers `N_{μν}`**: the coefficient of `h_μ` at a monomial
`x^e` of degree `n` is `N_{μν}` for the partition `ν` of the exponents of `e`. -/
theorem coeff_hsymmPart_eq_natMatrixCount (μ : n.Partition) {e : σ →₀ ℕ} (he : e.degree = n) :
    (hsymmPart σ R μ).coeff e = μ.natMatrixCount (weightPartition e he) := by
  rw [hsymmPart_eq_sum_natMatrixCount_smul_msymm σ R μ, coeff_sum_smul_msymm R _ he]

end TauCeti
