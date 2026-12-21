/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Defs
public import TauCeti.RingTheory.MvPolynomial.Quotient.Basic
import Mathlib.Data.Matrix.Mul
import TauCeti.Algebra.MvPolynomial.Coeff
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# The monomial basis of a truncated polynomial algebra

For a finite set of variables `σ`, a commutative ring `R` and `q : ℕ`, the *truncated polynomial
algebra* `R[X_i : i ∈ σ] ⧸ (X_i ^ q : i ∈ σ)` is a free `R`-module: the classes of the monomials
`∏ i, X i ^ e i` with every exponent `e i < q` form a basis
(`TauCeti.MvPolynomial.truncatedBasis`). Indexing the exponents by `σ → Fin q` makes the rank
`q ^ card σ` (`TauCeti.MvPolynomial.finrank_truncated`).

The ideal `(X_i ^ q)` is spanned by monomials, so a polynomial lies in it exactly when each
monomial of its support is divisible by some `X_i ^ q`. Hence the monomials with all exponents
below `q` stay independent in the quotient, and every other monomial vanishes there.

Truncated polynomial algebras are the coordinate rings of the Frobenius kernels of the additive
group and of the Witt vector groups, so this basis computes the orders of those finite group
schemes and shows that the maps between them are faithfully flat.

A linear operator on `R[X_i : i ∈ σ]` has a matrix of coefficients at the monomials with all
exponents below `q`. For operators that preserve the ideal `(X_i ^ q)` it is the matrix of the
induced operator on the truncated algebra, so it is multiplicative.

## Main declarations

* `TauCeti.MvPolynomial.truncatedBasis`: the monomial basis of `R[X_i : i ∈ σ] ⧸ (X_i ^ q)`,
  indexed by the exponent functions `σ → Fin q`, with
  `TauCeti.MvPolynomial.truncatedBasis_apply`.
* `TauCeti.MvPolynomial.finrank_truncated`: the truncated polynomial algebra has rank
  `q ^ card σ`.
* `TauCeti.MvPolynomial.truncatedExponent`: the exponent vector of an exponent function `σ → Fin q`.
* `TauCeti.MvPolynomial.truncatedMatrix`: the matrix of a linear operator at the monomials with
  exponents below `q`, with `TauCeti.MvPolynomial.sum_truncatedMatrix_mul_coeff` for its action on
  coefficients and `TauCeti.MvPolynomial.truncatedMatrix_mul` for composites.
-/

public section

open Function

namespace TauCeti.MvPolynomial

open _root_.MvPolynomial

section Exponent

variable (σ : Type*) [Finite σ] (q : ℕ)

/-- The exponent vectors with all exponents less than `q`, indexed by the functions `σ → Fin q`. -/
noncomputable def truncatedExponent : (σ → Fin q) ↪ (σ →₀ ℕ) :=
  Fin.valEmbedding.arrowCongrRight.trans Finsupp.equivFunOnFinite.symm.toEmbedding

variable {σ}

/-- The exponent of `X i` in the exponent vector of `e` is `e i`. -/
@[simp]
theorem truncatedExponent_apply (e : σ → Fin q) (i : σ) : truncatedExponent σ q e i = e i :=
  (rfl)

end Exponent

section Matrix

variable {σ R : Type*} [Finite σ] {q : ℕ}

section Semiring

variable [CommSemiring R]

/-- The matrix of a linear operator on polynomials at the monomials with all exponents less than
`q`, linear in the operator. -/
noncomputable def truncatedMatrix :
    (MvPolynomial σ R →ₗ[R] MvPolynomial σ R) →ₗ[R] Matrix (σ → Fin q) (σ → Fin q) R :=
  (Matrix.ofLinearEquiv R).toLinearMap ∘ₗ LinearMap.pi fun i ↦ LinearMap.pi fun j ↦
    lcoeff R (truncatedExponent σ q i) ∘ₗ
      LinearMap.applyₗ (monomial (truncatedExponent σ q j) 1)

/-- The entries of `truncatedMatrix L` are the coefficients of the values of `L` at the monomials
with all exponents less than `q`. -/
@[simp]
theorem truncatedMatrix_apply (L : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) (i j : σ → Fin q) :
    truncatedMatrix L i j =
      (L (monomial (truncatedExponent σ q j) 1)).coeff (truncatedExponent σ q i) :=
  (rfl)

end Semiring

variable [CommRing R] [Fintype σ] [DecidableEq σ]

/-- For an operator `L` that preserves the ideal of `q`-th powers, `truncatedMatrix L` computes the
coefficients of `L P` with all exponents less than `q` from those of `P`. -/
theorem sum_truncatedMatrix_mul_coeff {L : MvPolynomial σ R →ₗ[R] MvPolynomial σ R}
    (hL : ∀ P ∈ Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ R) ^ q),
      L P ∈ Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ R) ^ q))
    (a : σ → Fin q) (P : MvPolynomial σ R) :
    ∑ b, truncatedMatrix L a b * P.coeff (truncatedExponent σ q b) =
      (L P).coeff (truncatedExponent σ q a) := by
  have hP : P - ∑ b : σ → Fin q,
      P.coeff (truncatedExponent σ q b) • monomial (truncatedExponent σ q b) (1 : R) ∈
      Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ R) ^ q) := by
    refine (mem_ideal_span_range_X_pow_iff_coeff_eq_zero (n := fun _ ↦ _)).mpr fun d hd ↦ ?_
    obtain ⟨c, rfl⟩ : ∃ c : σ → Fin q, truncatedExponent σ q c = d :=
      ⟨fun i ↦ ⟨d i, hd i⟩, Finsupp.ext fun _ ↦ truncatedExponent_apply ..⟩
    simp only [smul_monomial, smul_eq_mul, mul_one]
    rw [AddMonoidAlgebra.coeff_sub, sub_apply,
      coeff_sum_monomial_of_injOn (truncatedExponent σ q).injective.injOn (Finset.mem_univ c),
      sub_self]
  have h := (mem_ideal_span_range_X_pow_iff_coeff_eq_zero (n := fun _ ↦ _)).mp (hL _ hP)
    (truncatedExponent σ q a) fun i ↦ (truncatedExponent_apply q a i).trans_lt (a i).isLt
  rw [map_sub, AddMonoidAlgebra.coeff_sub, sub_apply, sub_eq_zero] at h
  rw [h, map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [truncatedMatrix_apply, map_smul, smul_eq_C_mul, coeff_C_mul, mul_comm]


/-- On operators `L` that preserve the ideal of `q`-th powers, `truncatedMatrix` takes the composite
`L ∘ₗ M` to the product of the matrices. -/
theorem truncatedMatrix_mul {L M : MvPolynomial σ R →ₗ[R] MvPolynomial σ R}
    (hL : ∀ P ∈ Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ R) ^ q),
      L P ∈ Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ R) ^ q)) :
    truncatedMatrix (q := q) L * truncatedMatrix M = truncatedMatrix (L ∘ₗ M) := by
  ext a b
  simp only [Matrix.mul_apply, truncatedMatrix_apply M, truncatedMatrix_apply (L ∘ₗ M),
    LinearMap.comp_apply]
  exact sum_truncatedMatrix_mul_coeff hL a _

end Matrix

variable (σ R : Type*) [CommRing R] [Fintype σ] (q : ℕ)

variable {σ R}

private theorem prod_X_pow_eq_monomial_truncatedExponent (e : σ → Fin q) :
    ∏ i, X i ^ (e i : ℕ) = monomial (truncatedExponent σ q e) (1 : R) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  rfl

/-- The classes of the monomials whose exponents are all below `q` are linearly independent
modulo `(X_i ^ q)`. -/
private theorem linearIndependent_mk_prod_X_pow :
    LinearIndependent R fun e : σ → Fin q ↦
      Ideal.Quotient.mk (Ideal.span (Set.range fun i : σ ↦ (X i ^ q : MvPolynomial σ R)))
        (∏ i, X i ^ (e i : ℕ)) := by
  rw [linearIndependent_iff']
  intro s g hg e he
  -- The combination is the class of a polynomial `f` whose coefficient at the exponent of `e`
  -- is `g e`; it is zero because `f` is in the ideal `(X_i ^ q)`.
  set f : MvPolynomial σ R := ∑ e ∈ s, monomial (truncatedExponent σ q e) (g e)
  have hf : f ∈ Ideal.span (Set.range fun i : σ ↦ (X i ^ q : MvPolynomial σ R)) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hg, map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [prod_X_pow_eq_monomial_truncatedExponent, ← Ideal.Quotient.mkₐ_eq_mk R, ← map_smul,
      smul_monomial, smul_eq_mul, mul_one]
  have hcoeff : f.coeff (truncatedExponent σ q e) = g e := by
    classical
    simp only [f, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single_of_mem e he fun e' _ he' ↦
      ite_eq_right ((truncatedExponent σ q).injective.ne he'.symm), ite_eq_left rfl]
  exact hcoeff.symm.trans (mem_ideal_span_range_X_pow_iff_coeff_eq_zero.mp hf _ fun i ↦
    (truncatedExponent_apply q e i).trans_lt (e i).isLt)

/-- The classes of the monomials whose exponents are all below `q` span the truncated
polynomial algebra. -/
private theorem top_le_span_mk_prod_X_pow :
    ⊤ ≤ Submodule.span R (Set.range fun e : σ → Fin q ↦
      Ideal.Quotient.mk (Ideal.span (Set.range fun i : σ ↦ (X i ^ q : MvPolynomial σ R)))
        (∏ i, X i ^ (e i : ℕ))) := by
  rw [← Ideal.span_range_mk_monomial_eq_top, Submodule.span_le]
  rintro _ ⟨d, rfl⟩
  by_cases h : ∀ i, d i < q
  · refine Submodule.subset_span ⟨fun i ↦ ⟨d i, h i⟩, ?_⟩
    beta_reduce
    rw [prod_X_pow_eq_monomial_truncatedExponent]
    rw [show truncatedExponent σ q (fun i ↦ ⟨d i, h i⟩) = d from Finsupp.ext fun _ ↦ rfl]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    beta_reduce
    rw [SetLike.mem_coe, Ideal.Quotient.eq_zero_iff_mem.mpr (
      monomial_mem_ideal_span_range_X_pow (n := fun _ ↦ q) hi 1)]
    exact zero_mem _

variable (σ R)

/-- **The monomial basis of a truncated polynomial algebra.** The classes of the monomials
`∏ i, X i ^ e i` with exponents `e : σ → Fin q` form a basis of `R[X_i : i ∈ σ] ⧸ (X_i ^ q)` over
`R`. -/
noncomputable def truncatedBasis :
    Module.Basis (σ → Fin q) R
      (MvPolynomial σ R ⧸ Ideal.span (Set.range fun i : σ ↦ (X i ^ q : MvPolynomial σ R))) :=
  .mk (linearIndependent_mk_prod_X_pow q) (top_le_span_mk_prod_X_pow q)

/-- The basis vector of `TauCeti.MvPolynomial.truncatedBasis` at the exponent `e` is the class of
the monomial `∏ i, X i ^ e i`. -/
@[simp]
theorem truncatedBasis_apply (e : σ → Fin q) :
    truncatedBasis σ R q e =
      Ideal.Quotient.mk (Ideal.span (Set.range fun i : σ ↦ (X i ^ q : MvPolynomial σ R)))
        (∏ i, X i ^ (e i : ℕ)) :=
  Module.Basis.mk_apply _ _ _

omit [Fintype σ] in
/-- The truncated polynomial algebra `R[X_i : i ∈ σ] ⧸ (X_i ^ q)` is a free `R`-module. -/
instance free_truncated [Finite σ] :
    Module.Free R
      (MvPolynomial σ R ⧸ Ideal.span (Set.range fun i : σ ↦ (X i ^ q : MvPolynomial σ R))) :=
  have := Fintype.ofFinite σ
  .of_basis (truncatedBasis σ R q)

omit [Fintype σ] in
/-- The truncated polynomial algebra `R[X_i : i ∈ σ] ⧸ (X_i ^ q)` is a finite `R`-module. -/
instance finite_truncated [Finite σ] :
    Module.Finite R
      (MvPolynomial σ R ⧸ Ideal.span (Set.range fun i : σ ↦ (X i ^ q : MvPolynomial σ R))) :=
  have := Fintype.ofFinite σ
  .of_basis (truncatedBasis σ R q)

/-- **The rank of a truncated polynomial algebra.** `R[X_i : i ∈ σ] ⧸ (X_i ^ q)` has rank
`q ^ card σ` over `R`. -/
theorem finrank_truncated [StrongRankCondition R] :
    Module.finrank R
        (MvPolynomial σ R ⧸ Ideal.span (Set.range fun i : σ ↦ (X i ^ q : MvPolynomial σ R))) =
      q ^ Fintype.card σ := by
  classical
  rw [Module.finrank_eq_card_basis (truncatedBasis σ R q), Fintype.card_fun, Fintype.card_fin]

end TauCeti.MvPolynomial
