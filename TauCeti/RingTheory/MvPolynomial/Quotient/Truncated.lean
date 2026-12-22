/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.RingTheory.MvPolynomial.Quotient.Basic
import TauCeti.Algebra.MvPolynomial.Coeff
import TauCeti.Data.Finsupp.Interval
import TauCeti.RingTheory.MvPolynomial.Basic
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

A linear map `R[X_i : i ∈ σ] → R[Y_j : j ∈ τ]` has a matrix of coefficients at the monomials with
all exponents below `q`. For maps that take the ideal `(X_i ^ q)` into `(Y_j ^ q)` it is the matrix
of the induced map of the truncated algebras, so it is multiplicative.

## Main declarations

* `TauCeti.MvPolynomial.truncatedBasis`: the monomial basis of `R[X_i : i ∈ σ] ⧸ (X_i ^ q)`,
  indexed by the exponent functions `σ → Fin q`, with
  `TauCeti.MvPolynomial.truncatedBasis_apply` and the coordinates
  `TauCeti.MvPolynomial.truncatedBasis_repr_mk`.
* `TauCeti.MvPolynomial.finrank_truncated`: the truncated polynomial algebra has rank
  `q ^ card σ`.
* `TauCeti.MvPolynomial.truncatedExponent`: the exponent vector of an exponent function
  `σ → Fin q`, with its range `TauCeti.MvPolynomial.exists_truncatedExponent_eq_iff` and its
  monomial `TauCeti.MvPolynomial.prod_X_pow_eq_monomial_truncatedExponent`.
* `TauCeti.MvPolynomial.sum_coeff_smul_map_monomial_truncatedExponent`: a linear map that is zero on
  `(X_i ^ q)` is determined by its values at the monomials with exponents below `q`.
* `TauCeti.MvPolynomial.truncatedMatrix`: the matrix of a linear map at the monomials with
  exponents below `q`, with its entries `TauCeti.MvPolynomial.truncatedMatrix_apply`,
  `TauCeti.MvPolynomial.sum_truncatedMatrix_mul_coeff` for its action on coefficients,
  `TauCeti.MvPolynomial.truncatedMatrix_id` for the identity and
  `TauCeti.MvPolynomial.truncatedMatrix_comp` for composites.
* `TauCeti.MvPolynomial.toMatrix_truncatedBasis_eq_truncatedMatrix`: `truncatedMatrix L` is the
  matrix of the map that `L` induces on the truncated algebras.
-/

public section

open Function

namespace TauCeti.MvPolynomial

open _root_.MvPolynomial

section Exponent

variable (σ : Type*) [Finite σ] (q : ℕ)

/-- The exponent vectors with all exponents less than `q`, indexed by the functions `σ → Fin q`. -/
noncomputable def truncatedExponent : (σ → Fin q) ↪ (σ →₀ ℕ) :=
  (Finsupp.boundedEquivPiFin fun _ : σ ↦ q).symm.asEmbedding

variable {σ}

/-- The exponent of `X i` in the exponent vector of `e` is `e i`. -/
@[simp]
theorem truncatedExponent_apply (e : σ → Fin q) (i : σ) : truncatedExponent σ q e i = e i :=
  Finsupp.boundedEquivPiFin_symm_apply_coe (fun _ : σ ↦ q) e i

/-- An exponent vector comes from a function `σ → Fin q` if and only if all its exponents are less
than `q`. This is the range of `truncatedExponent`, in the normal form of `Set.mem_range`. -/
@[simp]
theorem exists_truncatedExponent_eq_iff {d : σ →₀ ℕ} :
    (∃ e, truncatedExponent σ q e = d) ↔ ∀ i, d i < q := by
  rw [← Set.mem_range, truncatedExponent, Equiv.asEmbedding_range]
  exact Iff.rfl

/-- The product of the powers of the variables with the exponents `e` is the monomial with the
exponent vector of `e`. -/
theorem prod_X_pow_eq_monomial_truncatedExponent {σ R : Type*} [Fintype σ] [CommSemiring R] {q : ℕ}
    (e : σ → Fin q) :
    ∏ i, X i ^ (e i : ℕ) = monomial (truncatedExponent σ q e) (1 : R) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  simp only [truncatedExponent_apply]

end Exponent

section Expansion

variable {σ R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {q : ℕ} [Fintype σ]
  [DecidableEq σ]

/-- A linear map on polynomials that is zero on the ideal of the `q`-th powers depends only on the
coefficients at the monomials with all exponents less than `q`: its value is the sum of its values
at these monomials, multiplied by the coefficients. -/
theorem sum_coeff_smul_map_monomial_truncatedExponent {f : MvPolynomial σ R →ₗ[R] M}
    (hf : ∀ P ∈ Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ R) ^ q), f P = 0)
    (P : MvPolynomial σ R) :
    ∑ b, P.coeff (truncatedExponent σ q b) • f (monomial (truncatedExponent σ q b) 1) = f P := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    by_cases hd : d ∈ Set.range (truncatedExponent σ q)
    · -- The monomial `d` is one of the monomials in the sum.
      obtain ⟨e, rfl⟩ := hd
      simp only [coeff_monomial, (truncatedExponent σ q).injective.eq_iff, ite_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← map_smul, smul_monomial_one]
    · -- The monomial `d` is in the ideal, so both sides are zero.
      obtain ⟨i, hi⟩ : ∃ i, q ≤ d i := by
        simpa only [Set.mem_range, exists_truncatedExponent_eq_iff, not_forall, not_lt] using hd
      rw [hf _ (monomial_mem_ideal_span_range_X_pow (n := fun _ ↦ q) hi c)]
      exact Finset.sum_eq_zero fun b _ ↦ by
        rw [coeff_monomial, ite_eq_right fun h ↦ hd ⟨b, h⟩, zero_smul]
  | add P Q hP hQ =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, add_smul, Finset.sum_add_distrib, hP,
      hQ]

end Expansion

section Matrix

variable {ρ σ τ R : Type*} [CommSemiring R] {q : ℕ}

section Finite

variable [Finite σ] [Finite τ]

/-- The matrix of a linear map between polynomial algebras at the monomials with all exponents less
than `q`, linear in the map. -/
noncomputable def truncatedMatrix :
    (MvPolynomial σ R →ₗ[R] MvPolynomial τ R) →ₗ[R] Matrix (τ → Fin q) (σ → Fin q) R :=
  (Matrix.ofLinearEquiv R).toLinearMap ∘ₗ LinearMap.pi fun i ↦ LinearMap.pi fun j ↦
    lcoeff R (truncatedExponent τ q i) ∘ₗ
      LinearMap.applyₗ (monomial (truncatedExponent σ q j) 1)

variable (q) in
/-- The entries of `truncatedMatrix L` are the coefficients of the values of `L` at the monomials
with all exponents less than `q`. -/
@[simp]
theorem truncatedMatrix_apply (L : MvPolynomial σ R →ₗ[R] MvPolynomial τ R) (i : τ → Fin q)
    (j : σ → Fin q) :
    truncatedMatrix L i j =
      (L (monomial (truncatedExponent σ q j) 1)).coeff (truncatedExponent τ q i) :=
  (rfl)

end Finite

variable [Fintype σ]

/-- The matrix of the identity operator is the identity matrix. -/
@[simp]
theorem truncatedMatrix_id :
    truncatedMatrix (q := q) (LinearMap.id : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) = 1 := by
  classical
  ext a b
  simp only [truncatedMatrix_apply, LinearMap.id_apply, coeff_monomial, Matrix.one_apply]
  exact if_congr (truncatedExponent σ q).injective.eq_iff rfl rfl

-- The sums and matrix products over `σ → Fin q` in the statements below need the instance
-- `Fintype (σ → Fin q)`, which uses `DecidableEq σ`.
variable [DecidableEq σ] [Finite τ]

/-- For a linear map `L` that maps the ideal of `q`-th powers into the corresponding ideal,
`truncatedMatrix L` computes the coefficients of `L P` with all exponents less than `q` from those
of `P`. -/
theorem sum_truncatedMatrix_mul_coeff {L : MvPolynomial σ R →ₗ[R] MvPolynomial τ R}
    (hL : ∀ P ∈ Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ R) ^ q),
      L P ∈ Ideal.span (Set.range fun i ↦ (X i : MvPolynomial τ R) ^ q))
    (a : τ → Fin q) (P : MvPolynomial σ R) :
    ∑ b, truncatedMatrix L a b * P.coeff (truncatedExponent σ q b) =
      (L P).coeff (truncatedExponent τ q a) := by
  have h := sum_coeff_smul_map_monomial_truncatedExponent (q := q)
    (f := lcoeff R (truncatedExponent τ q a) ∘ₗ L) (fun P hP ↦
      (mem_ideal_span_range_X_pow_iff_coeff_eq_zero (n := fun _ ↦ q)).mp (hL P hP) _
        ((exists_truncatedExponent_eq_iff q).mp ⟨a, rfl⟩)) P
  simpa only [truncatedMatrix_apply, LinearMap.comp_apply, lcoeff_apply, smul_eq_mul, mul_comm]
    using h

/-- If the linear map `L` maps the ideal of `q`-th powers into the corresponding ideal,
`truncatedMatrix` takes the composite `L ∘ₗ M` to the product of the matrices. -/
theorem truncatedMatrix_comp [Finite ρ] {L : MvPolynomial σ R →ₗ[R] MvPolynomial τ R}
    {M : MvPolynomial ρ R →ₗ[R] MvPolynomial σ R}
    (hL : ∀ P ∈ Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ R) ^ q),
      L P ∈ Ideal.span (Set.range fun i ↦ (X i : MvPolynomial τ R) ^ q)) :
    truncatedMatrix (q := q) (L ∘ₗ M) = truncatedMatrix L * truncatedMatrix M := by
  ext a b
  simp only [Matrix.mul_apply, truncatedMatrix_apply q M, truncatedMatrix_apply q (L ∘ₗ M),
    LinearMap.comp_apply]
  exact (sum_truncatedMatrix_mul_coeff hL a _).symm

end Matrix

variable (σ R : Type*) [CommRing R] [Fintype σ] (q : ℕ)

variable {σ R}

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
      smul_monomial_one]
  have hcoeff : f.coeff (truncatedExponent σ q e) = g e :=
    coeff_sum_monomial_of_injOn (w := g) (truncatedExponent σ q).injective.injOn he
  exact hcoeff.symm.trans (mem_ideal_span_range_X_pow_iff_coeff_eq_zero.mp hf _
    ((exists_truncatedExponent_eq_iff q).mp ⟨e, rfl⟩))

/-- The classes of the monomials whose exponents are all below `q` span the truncated
polynomial algebra. -/
private theorem top_le_span_mk_prod_X_pow :
    ⊤ ≤ Submodule.span R (Set.range fun e : σ → Fin q ↦
      Ideal.Quotient.mk (Ideal.span (Set.range fun i : σ ↦ (X i ^ q : MvPolynomial σ R)))
        (∏ i, X i ^ (e i : ℕ))) := by
  rw [← Ideal.span_range_mk_monomial_eq_top, Submodule.span_le]
  rintro _ ⟨d, rfl⟩
  by_cases h : ∀ i, d i < q
  · obtain ⟨e, rfl⟩ := (exists_truncatedExponent_eq_iff q).mpr h
    exact Submodule.subset_span ⟨e, congrArg _ (prod_X_pow_eq_monomial_truncatedExponent e)⟩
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

variable {σ R} in
/-- The coordinates of the class of a polynomial in the basis `TauCeti.MvPolynomial.truncatedBasis`
are its coefficients at the monomials with all exponents less than `q`. -/
@[simp]
theorem truncatedBasis_repr_mk (P : MvPolynomial σ R) (e : σ → Fin q) :
    (truncatedBasis σ R q).repr (Ideal.Quotient.mk _ P) e = P.coeff (truncatedExponent σ q e) := by
  classical
  let f : MvPolynomial σ R →ₗ[R] R :=
    (truncatedBasis σ R q).coord e ∘ₗ (Ideal.Quotient.mkₐ R _).toLinearMap
  have hf (P) : f P = (truncatedBasis σ R q).repr (Ideal.Quotient.mk _ P) e :=
    Module.Basis.coord_apply ..
  have hb (b) : f (monomial (truncatedExponent σ q b) 1) = if e = b then 1 else 0 := by
    rw [hf, ← prod_X_pow_eq_monomial_truncatedExponent, ← truncatedBasis_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
  rw [← hf, ← sum_coeff_smul_map_monomial_truncatedExponent (q := q) (f := f) fun P hP ↦ by
    rw [hf, Ideal.Quotient.eq_zero_iff_mem.mpr hP, map_zero, zero_apply]]
  simp only [hb, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

variable {σ R q} in
/-- If a linear map `L` between polynomial algebras induces the linear map `T` between the truncated
polynomial algebras, then `truncatedMatrix L` is the matrix of `T` in the bases
`TauCeti.MvPolynomial.truncatedBasis`. -/
theorem toMatrix_truncatedBasis_eq_truncatedMatrix [DecidableEq σ] {τ : Type*} [Fintype τ]
    {L : MvPolynomial σ R →ₗ[R] MvPolynomial τ R}
    {T : (MvPolynomial σ R ⧸ Ideal.span (Set.range fun i : σ ↦ (X i ^ q : MvPolynomial σ R))) →ₗ[R]
      (MvPolynomial τ R ⧸ Ideal.span (Set.range fun i : τ ↦ (X i ^ q : MvPolynomial τ R)))}
    (h : ∀ P, T (Ideal.Quotient.mk _ P) = Ideal.Quotient.mk _ (L P)) :
    LinearMap.toMatrix (truncatedBasis σ R q) (truncatedBasis τ R q) T = truncatedMatrix L := by
  ext a b
  rw [LinearMap.toMatrix_apply, truncatedBasis_apply, h, truncatedBasis_repr_mk,
    prod_X_pow_eq_monomial_truncatedExponent, truncatedMatrix_apply]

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
