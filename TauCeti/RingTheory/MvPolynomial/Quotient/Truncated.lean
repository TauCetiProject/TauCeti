/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TauCeti.RingTheory.MvPolynomial.Quotient.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal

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

## Main declarations

* `TauCeti.MvPolynomial.truncatedBasis`: the monomial basis of `R[X_i : i ∈ σ] ⧸ (X_i ^ q)`,
  indexed by the exponent functions `σ → Fin q`, with
  `TauCeti.MvPolynomial.truncatedBasis_apply`.
* `TauCeti.MvPolynomial.finrank_truncated`: the truncated polynomial algebra has rank
  `q ^ card σ`.
-/

public section

open Function

namespace TauCeti.MvPolynomial

open _root_.MvPolynomial

variable (σ R : Type*) [CommRing R] [Fintype σ] (q : ℕ)

/-- The exponent vector of the monomial `∏ i, X i ^ e i`. -/
private noncomputable def truncatedExponent (e : σ → Fin q) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ e i

variable {σ R}

private theorem truncatedExponent_apply (e : σ → Fin q) (i : σ) :
    truncatedExponent σ q e i = e i :=
  (rfl)

private theorem truncatedExponent_injective : Injective (truncatedExponent σ q) := by
  intro e e' h
  funext i
  exact Fin.ext <| by simpa [truncatedExponent_apply] using DFunLike.congr_fun h i

private theorem prod_X_pow_eq_monomial_truncatedExponent (e : σ → Fin q) :
    ∏ i, X i ^ (e i : ℕ) = monomial (truncatedExponent σ q e) (1 : R) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  rfl

omit [Fintype σ] in
/-- The ideal `(X_i ^ q)` is spanned by the monomials `X_i ^ q`. -/
private theorem span_X_pow_eq_span_monomial :
    Ideal.span (Set.range fun i : σ ↦ (X i ^ q : MvPolynomial σ R)) =
      Ideal.span ((fun s ↦ monomial s (1 : R)) '' Set.range fun i : σ ↦ Finsupp.single i q) := by
  rw [← Set.range_comp]
  simp_rw [comp_def, X_pow_eq_monomial]

omit [Fintype σ] in
/-- A monomial with some exponent at least `q` lies in the ideal `(X_i ^ q)`. -/
private theorem monomial_mem_span_X_pow {d : σ →₀ ℕ} {i : σ} (hi : q ≤ d i) :
    monomial d (1 : R) ∈ Ideal.span (Set.range fun i : σ ↦ (X i ^ q : MvPolynomial σ R)) := by
  rw [span_X_pow_eq_span_monomial, mem_ideal_span_monomial_image]
  intro d' hd'
  obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hd')
  exact ⟨_, ⟨i, rfl⟩, Finsupp.single_le_iff.mpr hi⟩

/-- The classes of the monomials whose exponents are all below `q` are linearly independent
modulo `(X_i ^ q)`. -/
private theorem linearIndependent_mk_prod_X_pow :
    LinearIndependent R fun e : σ → Fin q ↦
      Ideal.Quotient.mk (Ideal.span (Set.range fun i : σ ↦ (X i ^ q : MvPolynomial σ R)))
        (∏ i, X i ^ (e i : ℕ)) := by
  rw [linearIndependent_iff']
  intro s g hg e he
  -- The combination is the class of a polynomial `f` whose coefficient at the exponent of `e`
  -- is `g e`; a nonzero coefficient there contradicts membership of `f` in the monomial ideal.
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
      ite_eq_right ((truncatedExponent_injective q).ne he'.symm), ite_eq_left rfl]
  by_contra hne
  rw [span_X_pow_eq_span_monomial, mem_ideal_span_monomial_image] at hf
  obtain ⟨_, ⟨i, rfl⟩, hle⟩ :=
    hf _ (mem_support_iff.mpr (hcoeff ▸ hne))
  have := Finsupp.single_le_iff.mp hle
  rw [truncatedExponent_apply] at this
  exact (e i).isLt.not_ge this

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
    rw [SetLike.mem_coe, Ideal.Quotient.eq_zero_iff_mem.mpr (monomial_mem_span_X_pow q hi)]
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
