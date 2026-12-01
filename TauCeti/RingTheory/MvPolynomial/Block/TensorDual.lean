/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Dual
public import Mathlib.RingTheory.PiTensorProduct
public import TauCeti.RingTheory.MvPolynomial.Basic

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

* `MvPolynomial.tensorDual`: tensor product of linear forms
  `l : ι → Module.Dual R (MvPolynomial σ R)` acting on `MvPolynomial (ι × σ) R`.
* `MvPolynomial.tensorDual_prod_rename`, `MvPolynomial.tensorDual_monomial`,
  `MvPolynomial.tensorDual_eq_sum`, `MvPolynomial.tensorDual_smul_aeval`: evaluation of
  `tensorDual` on block products, monomials, arbitrary polynomials, and scaled point evaluations.
* `MvPolynomial.tensorDualExcept`: the `R`-linear partial contraction applying `l i` for all
  `i ≠ j`, with `MvPolynomial.tensorDualExcept_eq_sum`, `MvPolynomial.tensorDualExcept_monomial`,
  `MvPolynomial.tensorDualExcept_prod_rename`, `MvPolynomial.dual_apply_tensorDualExcept`,
  `MvPolynomial.exists_of_not_dvd_coeff_tensorDualExcept`, and
  `MvPolynomial.tensorDualExcept_mem_restrictTotalDegree`.

## References

* Adapted from `section TensorDual` in `grh/src/New/UpperBound/ElementaryDivisors/AveragingMap.lean`
  of `grh-lean` (`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

noncomputable section

open Finset Function Module PiTensorProduct

namespace MvPolynomial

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

/-- On a monomial `monomial ν c`, `tensorDual l` evaluates to `c` times the product over `j : ι` of
`l j (monomial (ν.curry j) 1)`. -/
@[simp]
theorem tensorDual_monomial [Fintype ι] (l : ι → Dual R (MvPolynomial σ R))
    (ν : ι × σ →₀ ℕ) (c : R) :
    tensorDual l (monomial ν c) = c * ∏ j : ι, l j (monomial (ν.curry j) 1) := by
  conv_lhs => rw [← mul_one c, ← smul_eq_mul, ← smul_monomial]
  rw [map_smul, smul_eq_mul, monomial_eq_prod_rename_curry, tensorDual_prod_rename]

/-- Expansion of `tensorDual l f` as a sum over `f.support`. -/
theorem tensorDual_eq_sum [Fintype ι] (l : ι → Dual R (MvPolynomial σ R))
    (f : MvPolynomial (ι × σ) R) :
    tensorDual l f = ∑ ν ∈ f.support, f.coeff ν * ∏ j : ι, l j (monomial (ν.curry j) 1) := by
  simp only [f.linearMap_apply_eq_sum_coeff_smul (tensorDual l), smul_eq_mul, tensorDual_monomial,
    one_mul]

/-- On blockwise scaled evaluations `j ↦ z j • (aeval (x j)).toLinearMap`, `tensorDual` evaluates
to `(∏ j, z j) * eval (fun v ↦ x v.1 v.2) f`. -/
theorem tensorDual_smul_aeval [Fintype ι] (z : ι → R) (x : ι → σ → R)
    (f : MvPolynomial (ι × σ) R) :
    tensorDual (fun j : ι ↦ z j • (aeval (x j)).toLinearMap) f =
      (∏ j : ι, z j) * eval (fun v : ι × σ ↦ x v.1 v.2) f := by
  have haeval (j : ι) (p : MvPolynomial σ R) : aeval (x j) p = eval (x j) p := by
    rw [aeval_def, eval₂_eq, eval_eq]
    simp
  rw [tensorDual_eq_sum]
  conv_rhs => rw [f.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have heval_mon : eval (fun v : ι × σ ↦ x v.1 v.2) (monomial ν (f.coeff ν)) =
      f.coeff ν * ∏ j : ι, eval (x j) (monomial (ν.curry j) 1) := by
    conv_lhs => rw [← mul_one (f.coeff ν), ← smul_eq_mul, ← smul_monomial]
    rw [smul_eq_C_mul, map_mul, eval_C, monomial_eq_prod_rename_curry ν, map_prod]
    simp [eval_rename, Function.comp_def]
  simp only [LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul, haeval,
    Finset.prod_mul_distrib, heval_mon]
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

/-- Value of `tensorDualExcept l j` on a monomial `monomial ν c`. -/
@[simp]
theorem tensorDualExcept_monomial [Fintype ι] [DecidableEq ι]
    (l : ι → Dual R (MvPolynomial σ R)) (j : ι) (ν : ι × σ →₀ ℕ) (c : R) :
    tensorDualExcept l j (monomial ν c) =
      (c * ∏ i ∈ Finset.univ.erase j, l i (monomial (ν.curry i) 1)) •
        monomial (ν.curry j) 1 := by
  conv_lhs => rw [← mul_one c, ← smul_eq_mul, ← smul_monomial]
  rw [map_smul, tensorDualExcept, ← congrFun (coe_basisMonomials (ι × σ) R) ν,
    Module.Basis.constr_basis, smul_smul]
  congr 2
  exact Finset.prod_congr (by ext i; simp) fun _ _ ↦ rfl

/-- Explicit sum formula for `tensorDualExcept l j f`. -/
theorem tensorDualExcept_eq_sum [Fintype ι] [DecidableEq ι] (l : ι → Dual R (MvPolynomial σ R))
    (j : ι) (f : MvPolynomial (ι × σ) R) :
    tensorDualExcept l j f = ∑ ν ∈ f.support,
      (f.coeff ν * ∏ i ∈ Finset.univ.erase j, l i (monomial (ν.curry i) 1)) •
        monomial (ν.curry j) 1 := by
  rw [linearMap_apply_eq_sum_coeff_smul]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [tensorDualExcept_monomial, one_mul, smul_smul]

/-- Applying a form `m` to `tensorDualExcept l j f` recovers `tensorDual (Function.update l j m) f`.
-/
theorem dual_apply_tensorDualExcept [Finite ι] [DecidableEq ι] (l : ι → Dual R (MvPolynomial σ R))
    (j : ι) (m : Dual R (MvPolynomial σ R)) (f : MvPolynomial (ι × σ) R) :
    m (tensorDualExcept l j f) = tensorDual (Function.update l j m) f := by
  have := Fintype.ofFinite ι
  rw [tensorDualExcept_eq_sum, tensorDual_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have hupd : (fun i ↦ Function.update l j m i (monomial (ν.curry i) 1)) =
      Function.update (fun i ↦ l i (monomial (ν.curry i) 1)) j (m (monomial (ν.curry j) 1)) := by
    ext i; by_cases hi : i = j <;> simp [hi]
  rw [map_smul, smul_eq_mul, mul_assoc, hupd, Finset.prod_update_of_mem (Finset.mem_univ j),
    Finset.sdiff_singleton_eq_erase, mul_comm (m _)]

/-- On a product of block polynomials `∏ i, rename (i, ·) (f i)`, `tensorDualExcept l j` evaluates
all blocks `i ≠ j` by `l i` and leaves `f j`. -/
theorem tensorDualExcept_prod_rename [Fintype ι] [DecidableEq ι]
    (l : ι → Dual R (MvPolynomial σ R)) (j : ι) (f : ι → MvPolynomial σ R) :
    tensorDualExcept l j (∏ i : ι, rename (fun v : σ ↦ (i, v)) (f i)) =
      (∏ i ∈ Finset.univ.erase j, l i (f i)) • f j := by
  ext α
  have h :=
    dual_apply_tensorDualExcept l j (lcoeff R α) (∏ i : ι, rename (fun v : σ ↦ (i, v)) (f i))
  have hupd : (fun i ↦ Function.update l j (lcoeff R α) i (f i)) =
      Function.update (fun i ↦ l i (f i)) j (lcoeff R α (f j)) := by
    ext i; by_cases hi : i = j <;> simp [hi]
  rw [tensorDual_prod_rename, hupd, Finset.prod_update_of_mem (Finset.mem_univ j),
    Finset.sdiff_singleton_eq_erase] at h
  rw [smul_eq_C_mul, coeff_C_mul, ← lcoeff_apply R α, h, lcoeff_apply, mul_comm]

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
  rw [tensorDualExcept_eq_sum, coeff_sum]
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
  rw [tensorDualExcept_eq_sum]
  refine Submodule.sum_mem _ fun ν hν ↦ Submodule.smul_mem _ _ ?_
  rw [mem_restrictTotalDegree]
  exact (totalDegree_monomial_le _ _).trans (h_degree ν (mem_support_iff.1 hν))

end TensorDual

end MvPolynomial
