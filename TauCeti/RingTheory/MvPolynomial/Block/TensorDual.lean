/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.PiTensorProduct.Dual
public import Mathlib.RingTheory.PiTensorProduct
public import TauCeti.RingTheory.MvPolynomial.Basic

/-!
# Tensor products and partial contractions of linear forms on multivariate polynomials

For a finite index type `ι`, an arbitrary variable type `σ`, and a commutative semiring `R`, a
family of `R`-linear forms `l : ι → Module.Dual R (MvPolynomial σ R)` induces a tensor-product
linear form `MvPolynomial.blockTensorDual l : Module.Dual R (MvPolynomial (ι × σ) R)` on
polynomials in `ι`-indexed blocks of `σ`-variables, constructed by pulling back
`PiTensorProduct.dualDistrib` along the algebra homomorphism `R[X_{ι × σ}] → ⨂_ι R[X_σ]`.

For a chosen block `j : ι`, the partial contraction
`MvPolynomial.blockTensorDualExcept l j : MvPolynomial (ι × σ) R →ₗ[R] MvPolynomial σ R` applies
`l i` in every block `i ≠ j` and leaves a polynomial in block `j`. Composing with a further linear
form `m` in block `j` recovers `blockTensorDual (Function.update l j m)`
(`MvPolynomial.dual_apply_blockTensorDualExcept`), non-divisibility of a coefficient lifts to a
contributing monomial in `f` (`MvPolynomial.exists_of_not_dvd_coeff_blockTensorDualExcept`), and
total-degree bounds in block `j` are preserved
(`MvPolynomial.blockTensorDualExcept_mem_restrictTotalDegree`).

## Main definitions and results

* `MvPolynomial.blockTensorDual`: tensor product of linear forms
  `l : ι → Module.Dual R (MvPolynomial σ R)` acting on `MvPolynomial (ι × σ) R`.
* `MvPolynomial.blockTensorDual_prod_rename`, `MvPolynomial.blockTensorDual_monomial`,
  `MvPolynomial.blockTensorDual_eq_sum`, `MvPolynomial.blockTensorDual_smul_aeval`: evaluation of
  `blockTensorDual` on block products, monomials, arbitrary polynomials, and scaled point
  evaluations.
* `MvPolynomial.blockTensorDualExcept`: the `R`-linear partial contraction applying `l i` for all
  `i ≠ j`, with `MvPolynomial.blockTensorDualExcept_eq_sum`,
  `MvPolynomial.blockTensorDualExcept_monomial`, `MvPolynomial.blockTensorDualExcept_prod_rename`,
  `MvPolynomial.dual_apply_blockTensorDualExcept`,
  `MvPolynomial.exists_of_not_dvd_coeff_blockTensorDualExcept`, and
  `MvPolynomial.blockTensorDualExcept_mem_restrictTotalDegree`.

## References

* Adapted from `section TensorDual` in `grh/src/New/UpperBound/ElementaryDivisors/AveragingMap.lean`
  of `grh-lean` (`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

noncomputable section

open Finset Function Module PiTensorProduct

namespace MvPolynomial

/-! ### Tensor products of linear forms -/

section BlockTensorDual

variable {ι σ R : Type*} [CommSemiring R]

/-- The tensor product of linear forms `l : ι → Dual R (MvPolynomial σ R)` on polynomials in
`ι`-indexed blocks of `σ`-variables, obtained by pulling back `PiTensorProduct.dualDistrib` along
the algebra homomorphism `MvPolynomial (ι × σ) R →ₐ[R] ⨂[R] _ : ι, MvPolynomial σ R`. -/
def blockTensorDual [Finite ι] (l : ι → Dual R (MvPolynomial σ R)) :
    Dual R (MvPolynomial (ι × σ) R) :=
  open scoped Classical in
  dualDistrib (tprod R l) ∘ₗ
    (aeval fun v : ι × σ ↦ singleAlgHom v.1 (X v.2) :
      MvPolynomial (ι × σ) R →ₐ[R] PiTensorProduct R fun _ : ι ↦ MvPolynomial σ R).toLinearMap

/-- On a product of polynomials `f j`, one in each block `j : ι`, the tensor product of the forms
`l j` is the product of the values `l j (f j)`. -/
theorem blockTensorDual_prod_rename [Fintype ι] (l : ι → Dual R (MvPolynomial σ R))
    (f : ι → MvPolynomial σ R) :
    blockTensorDual l (∏ j : ι, rename (fun v : σ ↦ (j, v)) (f j)) = ∏ j : ι, l j (f j) := by
  classical
  let Ψ : MvPolynomial (ι × σ) R →ₐ[R] PiTensorProduct R fun _ : ι ↦ MvPolynomial σ R :=
    aeval fun v : ι × σ ↦ singleAlgHom v.1 (X v.2)
  have h_block (j : ι) : Ψ.comp (rename fun v : σ ↦ (j, v)) =
      singleAlgHom (A := fun _ : ι ↦ MvPolynomial σ R) j := algHom_ext fun v ↦ by simp [Ψ]
  have hΨ : Ψ (∏ j : ι, rename (fun v : σ ↦ (j, v)) (f j)) = tprod R f := by
    simp [← Ψ.comp_apply, h_block, ← tprod_prod, univ_prod_mulSingle]
  rw [blockTensorDual, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hΨ, dualDistrib_apply]

/-- On a monomial `monomial ν c`, `blockTensorDual l` evaluates to `c` times the product over
`j : ι` of `l j (monomial (ν.curry j) 1)`. -/
@[simp]
theorem blockTensorDual_monomial [Fintype ι] (l : ι → Dual R (MvPolynomial σ R))
    (ν : ι × σ →₀ ℕ) (c : R) :
    blockTensorDual l (monomial ν c) = c * ∏ j : ι, l j (monomial (ν.curry j) 1) := by
  conv_lhs => rw [← mul_one c, ← smul_eq_mul, ← smul_monomial]
  rw [map_smul, smul_eq_mul, monomial_eq_prod_rename_curry, blockTensorDual_prod_rename]

/-- Expansion of `blockTensorDual l f` as a sum over `f.support`. -/
theorem blockTensorDual_eq_sum [Fintype ι] (l : ι → Dual R (MvPolynomial σ R))
    (f : MvPolynomial (ι × σ) R) :
    blockTensorDual l f = ∑ ν ∈ f.support, f.coeff ν * ∏ j : ι, l j (monomial (ν.curry j) 1) := by
  simp only [f.linearMap_apply_eq_sum_coeff_smul (blockTensorDual l), smul_eq_mul,
    blockTensorDual_monomial, one_mul]

/-- On blockwise scaled evaluations `j ↦ z j • (aeval (x j)).toLinearMap`, `blockTensorDual`
evaluates to `(∏ j, z j) * eval (fun v ↦ x v.1 v.2) f`. -/
theorem blockTensorDual_smul_aeval [Fintype ι] (z : ι → R) (x : ι → σ → R)
    (f : MvPolynomial (ι × σ) R) :
    blockTensorDual (fun j : ι ↦ z j • (aeval (x j)).toLinearMap) f =
      (∏ j : ι, z j) * eval (fun v : ι × σ ↦ x v.1 v.2) f := by
  rw [blockTensorDual_eq_sum]
  conv_rhs => rw [f.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have heval_mon : eval (fun v : ι × σ ↦ x v.1 v.2) (monomial ν (f.coeff ν)) =
      f.coeff ν * ∏ j : ι, eval (x j) (monomial (ν.curry j) 1) := by
    conv_lhs => rw [← mul_one (f.coeff ν), ← smul_eq_mul, ← smul_monomial]
    rw [smul_eq_C_mul, map_mul, eval_C, monomial_eq_prod_rename_curry ν, map_prod]
    simp [eval_rename, Function.comp_def]
  simp only [LinearMap.smul_apply, AlgHom.toLinearMap_apply, ← AlgHom.coe_toRingHom,
    coe_aeval_eq_eval, smul_eq_mul, Finset.prod_mul_distrib, heval_mon]
  ring

/-! ### Partial contraction in all blocks except one -/

/-- The `R`-linear map applying the forms `l i` in all blocks `i ≠ j` of variables and leaving a
polynomial in block `j`. -/
def blockTensorDualExcept [Finite ι] (l : ι → Dual R (MvPolynomial σ R)) (j : ι) :
    MvPolynomial (ι × σ) R →ₗ[R] MvPolynomial σ R :=
  open scoped Classical in
  haveI := Fintype.ofFinite ι
  (basisMonomials (ι × σ) R).constr R fun ν : ι × σ →₀ ℕ ↦
    (∏ i ∈ Finset.univ.erase j, l i (monomial (ν.curry i) 1)) • monomial (ν.curry j) 1

/-- Value of `blockTensorDualExcept l j` on a monomial `monomial ν c`. -/
@[simp]
theorem blockTensorDualExcept_monomial [Fintype ι] [DecidableEq ι]
    (l : ι → Dual R (MvPolynomial σ R)) (j : ι) (ν : ι × σ →₀ ℕ) (c : R) :
    blockTensorDualExcept l j (monomial ν c) =
      (c * ∏ i ∈ Finset.univ.erase j, l i (monomial (ν.curry i) 1)) •
        monomial (ν.curry j) 1 := by
  conv_lhs => rw [← mul_one c, ← smul_eq_mul, ← smul_monomial]
  rw [map_smul, blockTensorDualExcept, ← congrFun (coe_basisMonomials (ι × σ) R) ν,
    Module.Basis.constr_basis, smul_smul]
  -- Reconcile the `Classical` / `Fintype.ofFinite` instances in `blockTensorDualExcept` with the
  -- caller's `Fintype` / `DecidableEq` instances on `Finset.univ.erase j`.
  congr 2
  exact Finset.prod_congr (by ext i; simp) fun _ _ ↦ rfl

/-- Explicit sum formula for `blockTensorDualExcept l j f`. -/
theorem blockTensorDualExcept_eq_sum [Fintype ι] [DecidableEq ι]
    (l : ι → Dual R (MvPolynomial σ R)) (j : ι) (f : MvPolynomial (ι × σ) R) :
    blockTensorDualExcept l j f = ∑ ν ∈ f.support,
      (f.coeff ν * ∏ i ∈ Finset.univ.erase j, l i (monomial (ν.curry i) 1)) •
        monomial (ν.curry j) 1 := by
  rw [linearMap_apply_eq_sum_coeff_smul]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [blockTensorDualExcept_monomial, one_mul, smul_smul]

private theorem prod_update_apply [Fintype ι] [DecidableEq ι]
    (l : ι → Dual R (MvPolynomial σ R)) (j : ι) (m : Dual R (MvPolynomial σ R))
    (g : ι → MvPolynomial σ R) :
    ∏ i : ι, Function.update l j m i (g i) = m (g j) * ∏ i ∈ Finset.univ.erase j, l i (g i) := by
  have hupd : (fun i ↦ Function.update l j m i (g i)) =
      Function.update (fun i ↦ l i (g i)) j (m (g j)) :=
    funext fun i ↦ Function.apply_update (fun k φ ↦ φ (g k)) l j m i
  rw [hupd, Finset.prod_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]

/-- Applying a form `m` to `blockTensorDualExcept l j f` recovers
`blockTensorDual (Function.update l j m) f`. -/
theorem dual_apply_blockTensorDualExcept [Finite ι] [DecidableEq ι]
    (l : ι → Dual R (MvPolynomial σ R)) (j : ι) (m : Dual R (MvPolynomial σ R))
    (f : MvPolynomial (ι × σ) R) :
    m (blockTensorDualExcept l j f) = blockTensorDual (Function.update l j m) f := by
  have := Fintype.ofFinite ι
  rw [blockTensorDualExcept_eq_sum, blockTensorDual_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_assoc, prod_update_apply, mul_comm (m _)]

/-- On a product of block polynomials `∏ i, rename (i, ·) (f i)`, `blockTensorDualExcept l j`
evaluates all blocks `i ≠ j` by `l i` and leaves `f j`. -/
theorem blockTensorDualExcept_prod_rename [Fintype ι] [DecidableEq ι]
    (l : ι → Dual R (MvPolynomial σ R)) (j : ι) (f : ι → MvPolynomial σ R) :
    blockTensorDualExcept l j (∏ i : ι, rename (fun v : σ ↦ (i, v)) (f i)) =
      (∏ i ∈ Finset.univ.erase j, l i (f i)) • f j := by
  ext α
  have h :=
    dual_apply_blockTensorDualExcept l j (lcoeff R α)
      (∏ i : ι, rename (fun v : σ ↦ (i, v)) (f i))
  rw [blockTensorDual_prod_rename, prod_update_apply] at h
  rw [smul_eq_C_mul, coeff_C_mul, ← lcoeff_apply R α, h, lcoeff_apply, mul_comm]

/-- If `z` does not divide the `α`-coefficient of `blockTensorDualExcept l j f`, then `α` is the
`j`-th block slice `ν.curry j` of some exponent `ν` whose coefficient in `f` is not divisible by `z`
and whose remaining block slices are not killed by `l i` (`i ≠ j`). -/
theorem exists_of_not_dvd_coeff_blockTensorDualExcept [Finite ι] (f : MvPolynomial (ι × σ) R)
    {l : ι → Dual R (MvPolynomial σ R)} {j : ι} {z : R} {α : σ →₀ ℕ}
    (h_coeff : ¬z ∣ (blockTensorDualExcept l j f).coeff α) :
    ∃ ν : ι × σ →₀ ℕ, ν.curry j = α ∧ ¬z ∣ f.coeff ν ∧
      ∀ i ≠ j, l i (monomial (ν.curry i) 1) ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  contrapose! h_coeff with h_all
  rw [blockTensorDualExcept_eq_sum, coeff_sum]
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

/-- `blockTensorDualExcept l j f` has total degree at most `D` whenever every exponent `ν` in the
support of `f` has `j`-th block slice of degree at most `D`. -/
theorem blockTensorDualExcept_mem_restrictTotalDegree [Finite ι]
    (l : ι → Dual R (MvPolynomial σ R)) (j : ι) {f : MvPolynomial (ι × σ) R} {D : ℕ}
    (h_degree : ∀ ν : ι × σ →₀ ℕ, f.coeff ν ≠ 0 → (ν.curry j).degree ≤ D) :
    blockTensorDualExcept l j f ∈ restrictTotalDegree σ R D := by
  classical
  have := Fintype.ofFinite ι
  rw [blockTensorDualExcept_eq_sum]
  refine Submodule.sum_mem _ fun ν hν ↦ Submodule.smul_mem _ _ ?_
  rw [mem_restrictTotalDegree]
  exact (totalDegree_monomial_le _ _).trans (h_degree ν (mem_support_iff.1 hν))

end BlockTensorDual

end MvPolynomial
