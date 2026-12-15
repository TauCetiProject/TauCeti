/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import TauCeti.LinearAlgebra.Dimension.BaseChange

/-!
# Module-finiteness, monomial coordinates, and linear maps on multivariate polynomials

`MvPolynomial.map f` is a finite ring map whenever `f` is: a family generating `S` over `R`
generates `MvPolynomial σ S` over `MvPolynomial σ R` once its members are read as constants.
Moreover, module-finiteness of `MvPolynomial.aeval x` is preserved under precomposition with any
surjective reindexing of the variables (`AlgHom.Finite.aeval_comp_of_surjective`).

The `MvPolynomial.map` lemma is the coefficient-extension half of the finiteness that Stacks
10.161.13 (tag 032O) records as "`R'[x^{1/q}]` is finite over `R[x]`"; the `expand` half lives in
`TauCeti/RingTheory/MvPolynomial/Expand.lean`. Nothing here mentions `expand`, which is why it
sits in this file rather than that one.

The coordinates of a polynomial in the monomial basis `MvPolynomial.basisMonomials` are its
coefficients (`MvPolynomial.basisMonomials_repr_apply`). Correspondingly, any `R`-linear map on
`MvPolynomial σ R` expands over the support of a polynomial in terms of its values on monomials
(`MvPolynomial.linearMap_apply_eq_sum_coeff_smul`), yielding a monomial divisibility criterion for
linear forms (`MvPolynomial.dvd_dual_apply_of_forall_monomial`), and over `ℤ` the monomials
generate the polynomial ring as an additive group
(`MvPolynomial.addSubgroupClosure_range_monomial_one`). On product variable types `ι × σ`
with `ι` finite, every monomial factors as the product of the renamed monomials of its curried
slices (`MvPolynomial.monomial_eq_prod_rename_curry`). For polynomials `p` and `q` in two
disjoint sets of variables, the coefficients of `p * q` are products of coefficients of `p` and `q`
(`MvPolynomial.coeff_sumElim_rename_inl_mul_rename_inr`).

## Main results

* `TauCeti.MvPolynomial.finite_map`: `MvPolynomial.map f` is finite when `f` is.
* `AlgHom.Finite.aeval_comp_of_surjective`: `(MvPolynomial.aeval x).Finite` implies
  `(MvPolynomial.aeval (x ∘ e)).Finite` when `e` is surjective.
* `MvPolynomial.basisMonomials_repr_apply`: coordinates in the monomial basis are coefficients.
* `MvPolynomial.addSubgroupClosure_range_monomial_one`: the monomials generate `ℤ[σ]` as an
  additive group.
* `MvPolynomial.linearMap_apply_eq_sum_coeff_smul`: any `R`-linear map on `MvPolynomial σ R`
  expands as a sum over `ψ.support` of `ψ.coeff α • m (monomial α 1)`.
* `MvPolynomial.dvd_dual_apply_of_forall_monomial`: divisibility criterion for a linear form on
  `MvPolynomial σ R` via monomials.
* `MvPolynomial.monomial_eq_prod_rename_curry`: every monomial in `MvPolynomial (ι × σ) R` factors
  as the product over `j : ι` of the renamed monomials of its curried slices `ν.curry j`.
* `MvPolynomial.coeff_sumElim_rename_inl_mul_rename_inr`: the coefficient of `x^a y^b` in
  `p(x) q(y)`, for polynomials `p` and `q` in the disjoint sets of variables `x` and `y`, is the
  coefficient of `x^a` in `p` times the coefficient of `y^b` in `q`.
* `MvPolynomial.mem_span_rename_mul_rename`: polynomials in two disjoint sets of variables are
  linear combinations of products of polynomials in each set.

## Provenance

The argument for `finite_map` is Stacks 10.161.13 (tag 032O), which is univariate and whose proof
records it as "Since `R` is N-2 we see that `R′` is finite over `R` and hence `R′[x^{1/q}]` is
finite over `R[x]`"; the multivariate form is not claimed as source material.
-/

public section

namespace MvPolynomial

/-- The coordinates of a polynomial in the monomial basis are its coefficients. -/
@[simp]
theorem basisMonomials_repr_apply {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R)
    (s : σ →₀ ℕ) : (basisMonomials σ R).repr p s = p.coeff s :=
  (rfl)

/-- Scaling `monomial ν 1` by `c` yields `monomial ν c`. -/
theorem smul_monomial_one {σ R : Type*} [CommSemiring R] (ν : σ →₀ ℕ) (c : R) :
    c • monomial ν (1 : R) = monomial ν c := by
  simp [smul_monomial]

/-- The monomials `xˢ` generate the integral polynomial ring `ℤ[σ]` as an additive group. -/
theorem addSubgroupClosure_range_monomial_one {σ : Type*} :
    AddSubgroup.closure (Set.range fun s : σ →₀ ℕ => (monomial s 1 : MvPolynomial σ ℤ)) = ⊤ := by
  rw [← Submodule.span_int_eq_addSubgroupClosure, ← coe_basisMonomials, Module.Basis.span_eq,
    Submodule.top_toAddSubgroup]

/-- An `R`-linear map on `MvPolynomial σ R` is determined by its values on monomials:
`m ψ = ∑ α ∈ ψ.support, ψ.coeff α • m (monomial α 1)`. -/
theorem linearMap_apply_eq_sum_coeff_smul {σ R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (ψ : MvPolynomial σ R) (m : MvPolynomial σ R →ₗ[R] M) :
    m ψ = ∑ α ∈ ψ.support, ψ.coeff α • m (monomial α 1) := by
  conv_lhs => rw [ψ.as_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← map_smul, smul_monomial_one]

/-- If for each exponent `α` either `z` divides the coefficient of `α` in `ψ` or the linear form `m`
vanishes on `monomial α 1`, then `z` divides `m ψ`. -/
theorem dvd_dual_apply_of_forall_monomial {σ R : Type*} [CommSemiring R] (ψ : MvPolynomial σ R)
    {m : Module.Dual R (MvPolynomial σ R)} {z : R}
    (h_all : ∀ α : σ →₀ ℕ, ¬z ∣ ψ.coeff α → m (monomial α 1) = 0) : z ∣ m ψ := by
  rw [ψ.linearMap_apply_eq_sum_coeff_smul]
  refine Finset.dvd_sum fun α _ ↦ ?_
  rw [smul_eq_mul]
  by_cases h_dvd : z ∣ ψ.coeff α
  · exact dvd_mul_of_dvd_left h_dvd _
  · simp [h_all α h_dvd]

/-- Every monomial in `MvPolynomial (ι × σ) R` factors as the product over `j : ι` of the renamed
monomials of its curried slices `ν.curry j`. -/
theorem monomial_eq_prod_rename_curry {ι σ R : Type*} [Fintype ι] [CommSemiring R]
    (ν : ι × σ →₀ ℕ) :
    monomial ν (1 : R) = ∏ j : ι, rename (fun v : σ ↦ (j, v)) (monomial (ν.curry j) 1) := by
  classical
  simp_rw [rename_monomial]
  rw [← monomial_sum_one]
  refine congrArg (monomial · 1) ?_
  ext ⟨j, v⟩
  conv_rhs => rw [← Finsupp.applyAddHom_apply, map_sum]
  rw [Finset.sum_eq_single j]
  · rw [Finsupp.applyAddHom_apply, Finsupp.mapDomain_apply_of_injective (Prod.mk_right_injective j),
      Finsupp.curry_apply]
  · intro i _ hij
    rw [Finsupp.applyAddHom_apply, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨u, hu⟩
    exact hij (Prod.mk.inj hu).1
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **The coefficients of a product of polynomials in two disjoint sets of variables**: writing `p`
in the variables `X (Sum.inl i)` and `q` in the variables `X (Sum.inr j)`, the coefficient of the
monomial with exponents `a` on the first set and `b` on the second is the coefficient of `x^a` in
`p` times the coefficient of `y^b` in `q`. -/
theorem coeff_sumElim_rename_inl_mul_rename_inr {σ τ R : Type*} [CommSemiring R]
    (p : MvPolynomial σ R) (q : MvPolynomial τ R) (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    (rename Sum.inl p * rename Sum.inr q).coeff (a.sumElim b) = p.coeff a * q.coeff b := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p p' hp hp' =>
    simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hp']
  | monomial s c =>
  induction q using MvPolynomial.induction_on' with
  | add q q' hq hq' =>
    simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hq, hq']
  | monomial t c' =>
  rw [rename_monomial, rename_monomial, monomial_mul_monomial, ← Finsupp.sumElim_eq_add,
    coeff_monomial, coeff_monomial, coeff_monomial]
  have hinj : s.sumElim t = a.sumElim b ↔ s = a ∧ t = b :=
    Finsupp.sumFinsuppEquivProdFinsupp.symm.injective.eq_iff.trans Prod.mk_inj
  simp only [hinj, ite_and]
  split_ifs <;> simp

/-- **Polynomials in a disjoint union of two sets of variables** are linear combinations of
products `p(x) q(y)` of polynomials in each set. The two sets are the images of `Sum.inl` and
`Sum.inr` under a bijection `e : σ ⊕ τ ≃ υ`. -/
theorem mem_span_rename_mul_rename {σ τ υ R : Type*} [CommSemiring R] (e : σ ⊕ τ ≃ υ)
    (f : MvPolynomial υ R) :
    f ∈ Submodule.span R (Set.range fun pq : MvPolynomial σ R × MvPolynomial τ R ↦
      rename (e ∘ Sum.inl) pq.1 * rename (e ∘ Sum.inr) pq.2) := by
  induction f using MvPolynomial.induction_on with
  | C c => exact Submodule.subset_span ⟨(C c, 1), by simp⟩
  | add f g hf hg => exact Submodule.add_mem _ hf hg
  | mul_X f u hf =>
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨p, q⟩, rfl⟩ := hx
      obtain ⟨i | j, rfl⟩ := e.surjective u
      · exact Submodule.subset_span ⟨(p * X i, q), by simp [mul_right_comm]⟩
      · exact Submodule.subset_span ⟨(p, q * X j), by simp [mul_assoc]⟩
    | zero => simp
    | add x y _ _ hx hy => simpa only [add_mul] using Submodule.add_mem _ hx hy
    | smul c x _ hx => simpa only [smul_mul_assoc] using Submodule.smul_mem _ c hx

end MvPolynomial

/-- Module-finiteness of `MvPolynomial.aeval x` is preserved under precomposition with a surjective
reindexing of the variables. -/
theorem AlgHom.Finite.aeval_comp_of_surjective {σ τ R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {x : τ → A} {e : σ → τ} (hx : (MvPolynomial.aeval (R := R) x).Finite)
    (he : Function.Surjective e) :
    (MvPolynomial.aeval (R := R) (x ∘ e)).Finite := by
  rw [← MvPolynomial.aeval_comp_rename]
  exact hx.comp (.of_surjective _ (MvPolynomial.rename_surjective e he))

namespace TauCeti

-- `MvPolynomial.algebraMvPolynomial` is deliberately not a global instance: it diamonds for
-- `Algebra (MvPolynomial σ R) (MvPolynomial σ (MvPolynomial σ S))`. Mathlib installs it locally
-- wherever the `MvPolynomial σ R`-algebra structure on `MvPolynomial σ S` is wanted, and the
-- pushout and scalar-tower instances used below are stated under it.
attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Polynomial rings preserve module-finiteness of the coefficient map: `MvPolynomial.map f` is
a finite ring map whenever `f` is. -/
theorem MvPolynomial.finite_map {σ R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.Finite) : (MvPolynomial.map (σ := σ) f).Finite := by
  let _ : Algebra R S := f.toAlgebra
  have _ : Module.Finite R S := hf
  -- `MvPolynomial σ S` is the base change of `S` along `R → MvPolynomial σ R`. Stating that as a
  -- `have` is load-bearing: unifying `IsBaseChange.finite` against the goal directly forces the
  -- `MvPolynomial σ R`-algebra structure to be `(MvPolynomial.map f).toAlgebra`, for which the
  -- scalar tower is not an instance, whereas Mathlib's pushout is stated for `algebraMvPolynomial`.
  have h : Module.Finite (MvPolynomial σ R) (MvPolynomial σ S) :=
    IsBaseChange.finite
      (Algebra.IsPushout.out (R := R) (S := MvPolynomial σ R) (R' := S) (S' := MvPolynomial σ S))
  exact h

end TauCeti
