/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HsymmPart
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# The Cauchy identities for Schur polynomials

For two finite alphabets `x = (xᵢ)_{i ∈ σ}` and `y = (yⱼ)_{j ∈ τ}`, the **Cauchy identity**

`∏_{i,j} (1 - xᵢ yⱼ t)⁻¹ = ∑_λ s_λ(x) s_λ(y) t^{|λ|}`

expands the product of the geometric series over all pairs of letters in the products of the
Schur polynomials of the two alphabets, the sum running over all partitions `λ`.  Its coefficient
of `tⁿ` says that the complete homogeneous symmetric polynomial `hₙ` in the products `xᵢ yⱼ` is
`∑_{λ ⊢ n} s_λ(x) s_λ(y)`.

Both forms are stated for the values of the Schur polynomials at arbitrary families `f : σ → S`
and `g : τ → S` in a commutative `R`-algebra `S`.  Taking for `S` the polynomial ring
`MvPolynomial (σ ⊕ τ) R`, with `f = X ∘ Sum.inl` and `g = X ∘ Sum.inr`, gives the identity of
polynomials in the two alphabets.

## The argument

Grouping the pairs `(i, j)` by their first letter, `hₙ(xy) = ∑_l ∏ᵢ xᵢ^{lᵢ} h_{lᵢ}(y)`, the sum
running over the exponent vectors `l` on `σ` of total degree `n`
(`TauCeti.aeval_hsymm_prod_eq_sum_finsuppAntidiag`).  The product `∏ᵢ h_{lᵢ}(y)` expands in the
Schur polynomials as `∑_λ K_{λ l} s_λ(y)`, and the Kostka number `K_{λ l}` is the coefficient of
`x^l` in `s_λ(x)` (`TauCeti.prod_hsymm_eq_sum_coeff_schurPoly_smul_schurPoly`).  Exchanging the two
sums leaves `∑_l K_{λ l} x^l` as the cofactor of `s_λ(y)`, and that is `s_λ(x)`, `s_λ` being
homogeneous of degree `n` (`MvPolynomial.IsHomogeneous.aeval_eq_sum_finsuppAntidiag`).
Bijectively, the identity is the Robinson--Schensted--Knuth correspondence between matrices of
natural numbers and pairs of semistandard tableaux of the same shape.

Expanding `h_μ = ∑_λ K_(λμ) s_λ` and `s_λ = ∑_μ K_(λμ) m_μ` turns the identity into its `h ⊗ m`
form `∑_{μ ⊢ n} h_μ(x) m_μ(y) = hₙ(xᵢ yⱼ)`, for the products `h_μ` of complete homogeneous
symmetric polynomials and the monomial symmetric polynomials `m_μ`.

The **dual Cauchy identity** `∏_{i,j} (1 + xᵢ yⱼ t) = ∑_λ e_λ(x) m_λ(y) t^{|λ|}` is proved here in
its `e ⊗ m` form, `∑_{μ ⊢ n} e_μ(x) m_μ(y) = eₙ(xᵢ yⱼ)`. Grouping the pairs `(i, j)` by their
second letter, `eₙ(xy) = ∑_l ∏ⱼ yⱼ^{lⱼ} e_{lⱼ}(x)` over the exponent vectors `l` on `τ` of total
degree `n` (`TauCeti.aeval_esymm_prod_eq_sum_finsuppAntidiag`). The product `∏ⱼ e_{lⱼ}` is the
elementary product `e_μ` of the partition `μ` of the exponents of `l`, and collecting the `l` of
each shape `μ` gives `m_μ(y)`.

## Main results

* `TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly`: **the Cauchy identity in degree `n`**,
  `∑_{λ ⊢ n} s_λ(x) s_λ(y) = hₙ(xᵢ yⱼ)`.
* `TauCeti.sum_aeval_hsymmPart_mul_aeval_msymm`: **the `h ⊗ m` form of the Cauchy identity**,
  `∑_{μ ⊢ n} h_μ(x) m_μ(y) = hₙ(xᵢ yⱼ)`.
* `TauCeti.sum_aeval_esymmPart_mul_aeval_msymm`: **the dual Cauchy identity in degree `n`**,
  `∑_{μ ⊢ n} e_μ(x) m_μ(y) = eₙ(xᵢ yⱼ)`.
* `TauCeti.mk_sum_aeval_schurPoly_mul_aeval_schurPoly`: **the Cauchy identity** as an identity of
  power series, `∑_λ s_λ(x) s_λ(y) t^{|λ|} = ∏_{i,j} ∑ₘ (xᵢ yⱼ)ᵐ tᵐ`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 4, (4.2), (4.2′) and (4.3).
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Theorem 7.12.1.
-/

public section

namespace TauCeti

open MvPolynomial Finset

variable {σ τ R S : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- **The Cauchy identity in degree `n`**: for families `f : σ → S` and `g : τ → S`,

`∑_{λ ⊢ n} s_λ(f) s_λ(g) = hₙ(fᵢ gⱼ)`,

the complete homogeneous symmetric polynomial `hₙ` in the alphabet `σ × τ` being evaluated at the
products `fᵢ gⱼ`.  This is the coefficient of `tⁿ` in `∏_{i,j} (1 - fᵢ gⱼ t)⁻¹`. -/
theorem sum_aeval_schurPoly_mul_aeval_schurPoly (f : σ → S) (g : τ → S) (n : ℕ) :
    ∑ μ : n.Partition, aeval f (schurPoly σ R μ) * aeval g (schurPoly τ R μ) =
      aeval (fun p : σ × τ => f p.1 * g p.2) (hsymm (σ × τ) R n) := by
  rw [aeval_hsymm_prod_eq_sum_finsuppAntidiag]
  have h (l : σ →₀ ℕ) (hl : l ∈ finsuppAntidiag univ n) :
      ∏ i, f i ^ l i * aeval g (hsymm τ R (l i)) = ∑ μ : n.Partition,
        algebraMap R S ((schurPoly σ R μ).coeff l) * (∏ i, f i ^ l i) *
          aeval g (schurPoly τ R μ) := by
    rw [prod_mul_distrib, ← map_prod, prod_hsymm_eq_sum_coeff_schurPoly_smul_schurPoly τ
      (by rw [Finsupp.degree_eq_sum, (mem_finsuppAntidiag.mp hl).1]),
      map_sum, mul_sum]
    refine sum_congr rfl fun μ _ => ?_
    rw [map_smul, Algebra.smul_def]
    ring
  simp only [sum_congr rfl h, (isHomogeneous_schurPoly _).aeval_eq_sum_finsuppAntidiag, sum_mul]
  exact sum_comm

/-- **The Cauchy identity in degree `n`, `h ⊗ m` form**: for families `f : σ → S` and `g : τ → S`,

`∑_{μ ⊢ n} h_μ(f) m_μ(g) = hₙ(fᵢ gⱼ)`,

where `h_μ = MvPolynomial.hsymmPart σ R μ` is the product of the complete homogeneous symmetric
polynomials of the parts of `μ` and `m_μ = MvPolynomial.msymm τ R μ` is the monomial symmetric
polynomial of `μ`. -/
theorem sum_aeval_hsymmPart_mul_aeval_msymm (f : σ → S) (g : τ → S) (n : ℕ) :
    ∑ μ : n.Partition, aeval f (hsymmPart σ R μ) * aeval g (msymm τ R μ) =
      aeval (fun p : σ × τ => f p.1 * g p.2) (hsymm (σ × τ) R n) := by
  -- Expand `h_μ = ∑_λ K_(λμ) s_λ` and `s_λ = ∑_μ K_(λμ) m_μ`, and compare with the Schur form.
  have h (μ : n.Partition) : aeval g (schurPoly τ R μ) =
      ∑ ν : n.Partition, (kostkaNumber μ ν : R) • aeval g (msymm τ R ν) := by
    rw [schurPoly_eq_sum_kostkaNumber_smul_msymm, map_sum]
    simp only [map_smul]
  simp only [← sum_aeval_schurPoly_mul_aeval_schurPoly, h,
    hsymmPart_eq_sum_kostkaNumber_smul_schurPoly, map_sum, map_smul, sum_mul, mul_sum,
    smul_mul_assoc, mul_smul_comm]
  exact sum_comm

omit [DecidableEq σ] in
/-- **The dual Cauchy identity in degree `n`, `e ⊗ m` form**: for families `f : σ → S` and
`g : τ → S`,

`∑_{μ ⊢ n} e_μ(f) m_μ(g) = eₙ(fᵢ gⱼ)`,

where `e_μ = MvPolynomial.esymmPart σ R μ` is the product of the elementary symmetric polynomials of
the parts of `μ` and `m_μ = MvPolynomial.msymm τ R μ` is the monomial symmetric polynomial of `μ`.
This is the coefficient of `tⁿ` in `∏_{i,j} (1 + fᵢ gⱼ t)`. -/
theorem sum_aeval_esymmPart_mul_aeval_msymm (f : σ → S) (g : τ → S) (n : ℕ) :
    ∑ μ : n.Partition, aeval f (esymmPart σ R μ) * aeval g (msymm τ R μ) =
      aeval (fun p : σ × τ => f p.1 * g p.2) (esymm (σ × τ) R n) := by
  -- Expand `m_μ(g) = ∑_l [l has shape μ] gˡ` and collect the terms of each exponent vector `l`.
  simp only [(isHomogeneous_msymm R _).aeval_eq_sum_finsuppAntidiag, mul_sum,
    aeval_esymm_prod_eq_sum_finsuppAntidiag]
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  have hd : l.degree = n := by rw [Finsupp.degree_eq_sum, (mem_finsuppAntidiag.mp hl).1]
  -- Only the shape `μ` of `l` contributes, and `e_μ` is the product of the `e_{lⱼ}`.
  have he : aeval f (esymmPart σ R (weightPartition l hd)) = ∏ j, aeval f (esymm σ R (l j)) := by
    rw [esymmPart, prod_map_weightPartition_parts (esymm_zero σ R) _ _ (subset_univ _),
      map_prod]
  rw [sum_eq_single (weightPartition l hd) (fun μ _ hμ => by
      rw [coeff_msymm R μ hd, ite_eq_right (Ne.symm hμ), map_zero, zero_mul, mul_zero])
    (by simp), coeff_msymm R _ hd, ite_eq_left rfl, map_one, one_mul]
  rw [he, prod_mul_distrib, mul_comm]

omit [DecidableEq σ] [DecidableEq τ] in
/-- **The Cauchy identity**: for families `f : σ → S` and `g : τ → S`,

`∑_λ s_λ(f) s_λ(g) t^{|λ|} = ∏_{i,j} (1 - fᵢ gⱼ t)⁻¹`,

as power series over `S`, the coefficient of `tⁿ` on the left summing over the partitions `λ` of
`n`, and the factor `(1 - fᵢ gⱼ t)⁻¹` on the right written as the geometric series
`∑ₘ (fᵢ gⱼ)ᵐ tᵐ`. -/
theorem mk_sum_aeval_schurPoly_mul_aeval_schurPoly (f : σ → S) (g : τ → S) :
    PowerSeries.mk (fun n => ∑ μ : n.Partition,
        aeval f (schurPoly σ R μ) * aeval g (schurPoly τ R μ)) =
      ∏ i, ∏ j, PowerSeries.mk fun m => (f i * g j) ^ m := by
  classical
  simp only [sum_aeval_schurPoly_mul_aeval_schurPoly, mk_aeval_hsymm_eq_prod_mk_pow,
    Fintype.prod_prod_type]

end TauCeti
