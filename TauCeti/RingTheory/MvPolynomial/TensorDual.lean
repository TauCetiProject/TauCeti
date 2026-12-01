/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.PiTensorProduct.Dual
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.PiTensorProduct

/-!
# Tensor products and partial contractions of linear forms on multivariate polynomials

For a finite index type `ι`, an arbitrary variable type `σ`, and a commutative semiring `R`, a
family of `R`-linear forms `l : ι → Module.Dual R (MvPolynomial σ R)` induces a tensor-product
linear form `MvPolynomial.tensorDual l : Module.Dual R (MvPolynomial (ι × σ) R)` on polynomials in
`ι`-indexed blocks of `σ`-variables, constructed by pulling back `PiTensorProduct.dualDistrib` along
the algebra homomorphism `R[X_{ι × σ}] → ⨂_ι R[X_σ]`.

For a chosen block `j : ι`, the partial contraction
`MvPolynomial.tensorDualExcept l j : MvPolynomial (ι × σ) R →ₗ[R] MvPolynomial σ R` applies `l i`
in every block `i ≠ j` and leaves a polynomial in block `j`. Composing with a further linear form
`m` in block `j` recovers `tensorDual (Function.update l j m)`
(`MvPolynomial.dual_apply_tensorDualExcept`), non-divisibility of a coefficient lifts to a
contributing monomial in `f` (`MvPolynomial.exists_of_not_dvd_coeff_tensorDualExcept`), and
total-degree bounds in block `j` are preserved
(`MvPolynomial.tensorDualExcept_mem_restrictTotalDegree`).

## Main definitions and results

* `MvPolynomial.linearMap_apply_eq_sum_coeff_smul`: any `R`-linear map on `MvPolynomial σ R`
  expands as a sum over `ψ.support` of `ψ.coeff α • m (monomial α 1)`.
* `MvPolynomial.dvd_dual_apply_of_forall_monomial`: divisibility criterion for a linear form on
  `MvPolynomial σ R` via monomials.
* `MvPolynomial.monomial_eq_prod_rename_curry`: every monomial in `MvPolynomial (ι × σ) R` factors
  as the product over `j : ι` of the renamed monomials of its curried slices `ν.curry j`.
* `MvPolynomial.tensorDual`: tensor product of linear forms
  `l : ι → Module.Dual R (MvPolynomial σ R)` acting on `MvPolynomial (ι × σ) R`.
* `MvPolynomial.tensorDual_prod_rename`, `MvPolynomial.tensorDual_monomial`,
  `MvPolynomial.tensorDual_eq_sum`, `MvPolynomial.tensorDual_smul_aeval`: evaluation of
  `tensorDual` on block products, monomials, arbitrary polynomials, and scaled point evaluations.
* `MvPolynomial.tensorDualExcept`: the `R`-linear partial contraction applying `l i` for all
  `i ≠ j`, with `MvPolynomial.tensorDualExcept_apply`, `MvPolynomial.tensorDualExcept_monomial`,
  `MvPolynomial.tensorDualExcept_prod_rename`, `MvPolynomial.dual_apply_tensorDualExcept`,
  `MvPolynomial.exists_of_not_dvd_coeff_tensorDualExcept`, and
  `MvPolynomial.tensorDualExcept_mem_restrictTotalDegree`.

## References

* Adapted from `section TensorDual` in `grh/src/New/UpperBound/ElementaryDivisors/AveragingMap.lean`
  of `grh-lean` (`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026 Anthropic PBC),
  generalized here from `[CommRing R]`, `[Fintype ι]`, `[DecidableEq ι]`, and `[Fintype σ]` to
  `[CommSemiring R]`, `[Finite ι]`, and arbitrary `σ`, upgrading `tensorDualExcept` to an
  `R`-linear map and generalizing `tensorDual_evalAtOne` to arbitrary blockwise scaled evaluations
  `MvPolynomial.tensorDual_smul_aeval`.
-/

public section

noncomputable section

open Finset Function Module PiTensorProduct

namespace MvPolynomial

/-! ### Linear maps on multivariate polynomials -/

section LinearMap

variable {σ R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- An `R`-linear map on `MvPolynomial σ R` is determined by its values on monomials:
`m ψ = ∑ α ∈ ψ.support, ψ.coeff α • m (monomial α 1)`. -/
theorem linearMap_apply_eq_sum_coeff_smul (ψ : MvPolynomial σ R) (m : MvPolynomial σ R →ₗ[R] M) :
    m ψ = ∑ α ∈ ψ.support, ψ.coeff α • m (monomial α 1) := by
  conv_lhs => rw [ψ.as_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

/-- If for each exponent `α` either `z` divides the coefficient of `α` in `ψ` or the linear form `m`
vanishes on `monomial α 1`, then `z` divides `m ψ`. -/
theorem dvd_dual_apply_of_forall_monomial (ψ : MvPolynomial σ R) {m : Dual R (MvPolynomial σ R)}
    {z : R} (h_all : ∀ α : σ →₀ ℕ, ¬z ∣ ψ.coeff α → m (monomial α 1) = 0) : z ∣ m ψ := by
  rw [ψ.linearMap_apply_eq_sum_coeff_smul]
  refine Finset.dvd_sum fun α _ ↦ ?_
  rw [smul_eq_mul]
  by_cases h_dvd : z ∣ ψ.coeff α
  · exact dvd_mul_of_dvd_left h_dvd _
  · simp [h_all α h_dvd]

end LinearMap

/-! ### Blockwise monomial factorization -/

section MonomialProd

variable {ι σ R : Type*} [Fintype ι] [CommSemiring R]

/-- Every monomial in `MvPolynomial (ι × σ) R` factors as the product over `j : ι` of the renamed
monomials of its curried slices `ν.curry j`. -/
theorem monomial_eq_prod_rename_curry (ν : ι × σ →₀ ℕ) :
    monomial ν (1 : R) = ∏ j : ι, rename (fun v : σ ↦ (j, v)) (monomial (ν.curry j) 1) := by
  classical
  have hprod (s : Finset ι) (g : ι → (ι × σ →₀ ℕ)) :
      ∏ j ∈ s, monomial (g j) (1 : R) = monomial (∑ j ∈ s, g j) 1 := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.prod_cons, ih, monomial_mul_monomial, one_mul, Finset.sum_cons]
  simp_rw [rename_monomial]
  rw [hprod]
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

end MonomialProd

/-! ### Tensor products of linear forms -/

section TensorDual

variable {ι σ R : Type*} [CommSemiring R]

/-- The tensor product of linear forms `l : ι → Dual R (MvPolynomial σ R)` on polynomials in
`ι`-indexed blocks of `σ`-variables, obtained by pulling back `PiTensorProduct.dualDistrib` along
the algebra homomorphism `MvPolynomial (ι × σ) R →ₐ[R] ⨂[R] _ : ι, MvPolynomial σ R`. -/
def tensorDual [Finite ι] (l : ι → Dual R (MvPolynomial σ R)) :
    Dual R (MvPolynomial (ι × σ) R) :=
  open scoped Classical in
  dualDistrib (tprod R l) ∘ₗ
    (aeval fun v : ι × σ ↦ singleAlgHom v.1 (X v.2) :
      MvPolynomial (ι × σ) R →ₐ[R] PiTensorProduct R fun _ : ι ↦ MvPolynomial σ R).toLinearMap

/-- On a product of polynomials `f j`, one in each block `j : ι`, the tensor product of the forms
`l j` is the product of the values `l j (f j)`. -/
theorem tensorDual_prod_rename [Fintype ι] (l : ι → Dual R (MvPolynomial σ R))
    (f : ι → MvPolynomial σ R) :
    tensorDual l (∏ j : ι, rename (fun v : σ ↦ (j, v)) (f j)) = ∏ j : ι, l j (f j) := by
  classical
  let Ψ : MvPolynomial (ι × σ) R →ₐ[R] PiTensorProduct R fun _ : ι ↦ MvPolynomial σ R :=
    aeval fun v : ι × σ ↦ singleAlgHom v.1 (X v.2)
  have h_block (j : ι) : Ψ.comp (rename fun v : σ ↦ (j, v)) =
      singleAlgHom (A := fun _ : ι ↦ MvPolynomial σ R) j := algHom_ext fun v ↦ by simp [Ψ]
  have hΨ : Ψ (∏ j : ι, rename (fun v : σ ↦ (j, v)) (f j)) = tprod R f := by
    simp [← Ψ.comp_apply, h_block, ← tprod_prod, univ_prod_mulSingle]
  rw [tensorDual, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hΨ, dualDistrib_apply]

/-- On the monomial of exponent `ν`, `tensorDual l` evaluates to the product over `j : ι` of
`l j (monomial (ν.curry j) 1)`. -/
@[simp]
theorem tensorDual_monomial [Fintype ι] (l : ι → Dual R (MvPolynomial σ R)) (ν : ι × σ →₀ ℕ) :
    tensorDual l (monomial ν 1) = ∏ j : ι, l j (monomial (ν.curry j) 1) := by
  rw [monomial_eq_prod_rename_curry, tensorDual_prod_rename]

/-- Expansion of `tensorDual l f` as a sum over `f.support`. -/
theorem tensorDual_eq_sum [Fintype ι] (l : ι → Dual R (MvPolynomial σ R))
    (f : MvPolynomial (ι × σ) R) :
    tensorDual l f = ∑ ν ∈ f.support, f.coeff ν * ∏ j : ι, l j (monomial (ν.curry j) 1) := by
  simp only [f.linearMap_apply_eq_sum_coeff_smul (tensorDual l), smul_eq_mul, tensorDual_monomial]

/-- On blockwise scaled evaluations `j ↦ z j • (aeval (x j)).toLinearMap`, `tensorDual` evaluates
to `(∏ j, z j) * eval (fun v ↦ x v.1 v.2) f`. -/
theorem tensorDual_smul_aeval [Fintype ι] (z : ι → R) (x : ι → σ → R)
    (f : MvPolynomial (ι × σ) R) :
    tensorDual (fun j : ι ↦ z j • (aeval (x j)).toLinearMap) f =
      (∏ j : ι, z j) * eval (fun v : ι × σ ↦ x v.1 v.2) f := by
  have hmon (ν : ι × σ →₀ ℕ) :
      ∏ j : ι, z j * eval (x j) (monomial (ν.curry j) 1) =
        (∏ j : ι, z j) * eval (fun v : ι × σ ↦ x v.1 v.2) (monomial ν 1) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [monomial_eq_prod_rename_curry ν, map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [eval_rename, Function.comp_def]
  have heval_eq : eval (fun v : ι × σ ↦ x v.1 v.2) f =
      (aeval (fun v : ι × σ ↦ x v.1 v.2)).toLinearMap f :=
    (DFunLike.congr_fun (coe_aeval_eq_eval (fun v : ι × σ ↦ x v.1 v.2)) f).symm
  rw [tensorDual_eq_sum, heval_eq, f.linearMap_apply_eq_sum_coeff_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have hstep :
      ∏ j : ι, (z j • (aeval (x j)).toLinearMap : Dual R (MvPolynomial σ R))
          (monomial (ν.curry j) 1) =
        (∏ j : ι, z j) * eval (fun v : ι × σ ↦ x v.1 v.2) (monomial ν 1) := by
    rw [← hmon ν]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul, ← AlgHom.coe_toRingHom,
        coe_aeval_eq_eval]
  rw [hstep, AlgHom.toLinearMap_apply, smul_eq_mul, ← AlgHom.coe_toRingHom, coe_aeval_eq_eval]
  ring

/-! ### Partial contraction in all blocks except one -/

/-- The `R`-linear map applying the forms `l i` in all blocks `i ≠ j` of variables and leaving a
polynomial in block `j`. -/
def tensorDualExcept [Finite ι] (l : ι → Dual R (MvPolynomial σ R)) (j : ι) :
    MvPolynomial (ι × σ) R →ₗ[R] MvPolynomial σ R :=
  open scoped Classical in
  haveI := Fintype.ofFinite ι
  (basisMonomials (ι × σ) R).constr R fun ν : ι × σ →₀ ℕ ↦
    (∏ i ∈ Finset.univ.erase j, l i (monomial (ν.curry i) 1)) • monomial (ν.curry j) 1

/-- Value of `tensorDualExcept l j` on a monomial `monomial ν 1`. -/
@[simp]
theorem tensorDualExcept_monomial [Fintype ι] [DecidableEq ι]
    (l : ι → Dual R (MvPolynomial σ R)) (j : ι) (ν : ι × σ →₀ ℕ) :
    tensorDualExcept l j (monomial ν 1) =
      (∏ i ∈ Finset.univ.erase j, l i (monomial (ν.curry i) 1)) • monomial (ν.curry j) 1 := by
  rw [tensorDualExcept, ← congrFun (coe_basisMonomials (ι × σ) R) ν, Module.Basis.constr_basis]
  congr 1
  exact Finset.prod_congr (by ext i; simp) fun _ _ ↦ rfl

/-- Explicit sum formula for `tensorDualExcept l j f`. -/
theorem tensorDualExcept_apply [Fintype ι] [DecidableEq ι] (l : ι → Dual R (MvPolynomial σ R))
    (j : ι) (f : MvPolynomial (ι × σ) R) :
    tensorDualExcept l j f = ∑ ν ∈ f.support,
      (f.coeff ν * ∏ i ∈ Finset.univ.erase j, l i (monomial (ν.curry i) 1)) •
        monomial (ν.curry j) 1 := by
  rw [linearMap_apply_eq_sum_coeff_smul]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [tensorDualExcept_monomial, smul_smul]

/-- Applying a form `m` to `tensorDualExcept l j f` recovers `tensorDual (Function.update l j m) f`.
-/
theorem dual_apply_tensorDualExcept [Finite ι] [DecidableEq ι] (l : ι → Dual R (MvPolynomial σ R))
    (j : ι) (m : Dual R (MvPolynomial σ R)) (f : MvPolynomial (ι × σ) R) :
    m (tensorDualExcept l j f) = tensorDual (Function.update l j m) f := by
  have := Fintype.ofFinite ι
  rw [tensorDualExcept_apply, tensorDual_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have h_rest : ∀ i ∈ Finset.univ.erase j, Function.update l j m i = l i :=
    fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) m l
  rw [map_smul, smul_eq_mul, mul_assoc]
  congr 1
  conv_rhs =>
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Function.update_self,
      Finset.prod_congr rfl fun i hi ↦ by rw [h_rest i hi]]

/-- On a product of block polynomials `∏ i, rename (i, ·) (f i)`, `tensorDualExcept l j` evaluates
all blocks `i ≠ j` by `l i` and leaves `f j`. -/
theorem tensorDualExcept_prod_rename [Fintype ι] [DecidableEq ι]
    (l : ι → Dual R (MvPolynomial σ R)) (j : ι) (f : ι → MvPolynomial σ R) :
    tensorDualExcept l j (∏ i : ι, rename (fun v : σ ↦ (i, v)) (f i)) =
      (∏ i ∈ Finset.univ.erase j, l i (f i)) • f j := by
  ext α
  have h :=
    dual_apply_tensorDualExcept l j (lcoeff R α) (∏ i : ι, rename (fun v : σ ↦ (i, v)) (f i))
  rw [tensorDual_prod_rename] at h
  have h_rest : ∀ i ∈ Finset.univ.erase j, Function.update l j (lcoeff R α) i = l i :=
    fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ l
  conv_rhs at h =>
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Function.update_self,
      Finset.prod_congr rfl fun i hi ↦ by rw [h_rest i hi]]
  rw [smul_eq_C_mul, coeff_C_mul]
  simpa [lcoeff_apply] using h

/-- If `z` does not divide the `α`-coefficient of `tensorDualExcept l j f`, then `α` is the `j`-th
block slice `ν.curry j` of some exponent `ν` whose coefficient in `f` is not divisible by `z` and
whose remaining block slices are not killed by `l i` (`i ≠ j`). -/
theorem exists_of_not_dvd_coeff_tensorDualExcept [Finite ι] (f : MvPolynomial (ι × σ) R)
    {l : ι → Dual R (MvPolynomial σ R)} {j : ι} {z : R} {α : σ →₀ ℕ}
    (h_coeff : ¬z ∣ (tensorDualExcept l j f).coeff α) :
    ∃ ν : ι × σ →₀ ℕ, ν.curry j = α ∧ ¬z ∣ f.coeff ν ∧
      ∀ i ≠ j, l i (monomial (ν.curry i) 1) ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  contrapose! h_coeff with h_all
  rw [tensorDualExcept_apply, coeff_sum]
  refine Finset.dvd_sum fun ν _ ↦ ?_
  rw [smul_monomial, coeff_monomial, smul_eq_mul, mul_one]
  by_cases h_part : ν.curry j = α
  · rw [ite_eq_left h_part]
    by_cases h_dvd : z ∣ f.coeff ν
    · exact dvd_mul_of_dvd_left h_dvd _
    · obtain ⟨i, hi, h_zero⟩ := h_all ν h_part h_dvd
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩) h_zero, mul_zero]
      exact dvd_zero z
  · rw [ite_eq_right h_part]
    exact dvd_zero z

/-- `tensorDualExcept l j f` has total degree at most `D` whenever every exponent `ν` in the
support of `f` has `j`-th block slice of degree at most `D`. -/
theorem tensorDualExcept_mem_restrictTotalDegree [Finite ι] (l : ι → Dual R (MvPolynomial σ R))
    (j : ι) {f : MvPolynomial (ι × σ) R} {D : ℕ}
    (h_degree : ∀ ν : ι × σ →₀ ℕ, f.coeff ν ≠ 0 → (ν.curry j).degree ≤ D) :
    tensorDualExcept l j f ∈ restrictTotalDegree σ R D := by
  classical
  have := Fintype.ofFinite ι
  rw [tensorDualExcept_apply]
  refine Submodule.sum_mem _ fun ν hν ↦ Submodule.smul_mem _ _ ?_
  rw [mem_restrictTotalDegree]
  exact (totalDegree_monomial_le _ _).trans (h_degree ν (mem_support_iff.1 hν))

end TensorDual

end MvPolynomial
