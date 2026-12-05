/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import Mathlib.Algebra.MvPolynomial.CommRing
import TauCeti.RingTheory.MvPolynomial.GaussFiltration

/-!
# Lowest-weight coefficients under linear substitution

If each off-diagonal term of a linear substitution strictly raises weight, the substitution acts
on the lowest-weight terms by its diagonal. The weights may be negative, as in a polynomial
representation with both standard and contragredient factors.
-/

public section

open Finsupp

namespace MvPolynomial

/-- Suppose that every nonzero off-diagonal entry `M i j` sends the variable `i` to a variable `j`
of weight at least `ε` higher, for a common `ε > 0`. At an exponent of minimum weight in `f`,
the coefficient after linear substitution equals the coefficient after diagonal rescaling. -/
theorem coeff_linearSubst_eq_coeff_rescale_of_least_weight {σ R : Type*} [Fintype σ] [CommRing R]
    (f : MvPolynomial σ R) (M : Matrix σ σ R) (w : σ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hM : ∀ i j, i ≠ j → M i j ≠ 0 → w i + ε ≤ w j) (α : σ →₀ ℕ)
    (hα : ∀ β ∈ f.support, weight w α ≤ weight w β) :
    (linearSubst M f).coeff α = (rescale (fun i ↦ M i i) f).coeff α := by
  classical
  let G := TauCeti.gaussFiltration (TauCeti.adicFiltration (0 : R)) w
  have hterm (r : R) (i : σ) {t : ℝ} (h : r ≠ 0 → t ≤ w i) : C r * X i ∈ G t := by
    rw [C_mul_X_eq_monomial]
    exact TauCeti.monomial_mem_gaussFiltration
      (TauCeti.mem_adicFiltration_of_nonpos fun hr ↦ by
        simpa only [weight_single, one_nsmul, sub_nonpos] using h hr)
  have hf : f ∈ G (weight w α) :=
    TauCeti.mem_gaussFiltration_iff.mpr fun β ↦
      TauCeti.mem_adicFiltration_of_nonpos fun hb ↦ sub_nonpos.mpr (hα β (mem_support_iff.mpr hb))
  have hdiag (i : σ) : rescale (fun i ↦ M i i) (X i) ∈ G (w i) := by
    rw [rescale_X]
    exact hterm _ _ fun _ ↦ le_rfl
  have hraise (i : σ) : linearSubst M (X i) - rescale (fun i ↦ M i i) (X i) ∈ G (w i + ε) := by
    rw [linearSubst_X, rescale_X, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      add_sub_cancel_right]
    exact sum_mem fun j hj ↦ hterm _ _ (hM i j (Finset.ne_of_mem_erase hj).symm)
  have hd := (TauCeti.algHom_sub_mem_of_mem_gaussFiltration _ G
    (TauCeti.antitone_gaussFiltration (TauCeti.antitone_adicFiltration _)) hf hdiag _ hε.le hraise
    (fun hx ↦ by simpa only [algebraMap_eq] using TauCeti.C_mem_gaussFiltration (c := w) hx)).2
  have hcoeff := TauCeti.mem_gaussFiltration_iff.mp hd α
  rw [TauCeti.mem_adicFiltration_iff, add_sub_cancel_left,
    zero_pow (Nat.ceil_pos.mpr hε).ne', zero_dvd_iff] at hcoeff
  exact sub_eq_zero.mp (by simpa only [AddMonoidAlgebra.coeff_sub_apply] using hcoeff)

end MvPolynomial
