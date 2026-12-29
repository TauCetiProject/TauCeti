/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Line.Restriction
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.RingTheory.MvPolynomial.GenericShear

/-!
# Shears as linear changes of variables

The shear `X₀ ↦ X₀`, `Xⱼ₊₁ ↦ Xⱼ₊₁ + aⱼ X₀` is the linear change of variables by an invertible
matrix. Reading its result as a polynomial in `X₀` gives `MvPolynomial.shearToPolynomial 0 a`.

Over an infinite integral domain, a generic shear makes the leading coefficient in `X₀` of a nonzero
polynomial `p` a nonzero constant and its degree in `X₀` equal to the total degree of `p`. Since
invertible linear changes of variables preserve the total degree, over an infinite field every
nonzero polynomial is, up to a scalar and such a change of variables, monic in `X₀`.

## Main results

* `MvPolynomial.exists_finSuccEquiv_linearSubst_eq_shearToPolynomial`: a shear is a linear change of
  variables.
* `MvPolynomial.exists_leadingCoeff_finSuccEquiv_linearSubst_eq_C`: the generic linear change of
  variables making a polynomial monic up to a constant in the first variable.
* `MvPolynomial.exists_monic_finSuccEquiv_C_mul_linearSubst`: its normalized form over a field.
-/

public section

open Matrix

namespace MvPolynomial

variable {n : ℕ}

/-- The shear adding `a j` times the first variable to the variable `j + 1` is the linear change of
variables by an invertible matrix. -/
theorem exists_finSuccEquiv_linearSubst_eq_shearToPolynomial {R : Type*} [CommRing R]
    (a : Fin n → R) :
    ∃ M : GL (Fin (n + 1)) R, ∀ p,
      finSuccEquiv R n (linearSubst M.val p) = shearToPolynomial 0 a p := by
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    1 + replicateCol Unit (Fin.cons 0 a : Fin (n + 1) → R) *
      replicateRow Unit (Pi.single 0 1 : Fin (n + 1) → R)
  have hN : IsUnit N.det := by
    rw [det_one_add_replicateCol_mul_replicateRow]
    simp
  refine ⟨GeneralLinearGroup.mk'' N hN, fun p ↦ ?_⟩
  suffices h : (finSuccEquiv R n : _ →ₐ[R] _).comp (linearSubst N) = shearToPolynomial 0 a from
    DFunLike.congr_fun h p
  refine algHom_ext fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
  · simp [N, Matrix.one_apply, Matrix.mul_apply, finSuccEquiv_X_zero]
  · rw [← Fin.succAbove_zero, shearToPolynomial_X_succAbove]
    have hC : finSuccEquiv R n (C (a j)) = Polynomial.C (C (a j)) := by simp [finSuccEquiv_apply]
    simp [N, Fin.sum_univ_succ, Matrix.one_apply, Matrix.mul_apply, finSuccEquiv_X_zero,
      finSuccEquiv_X_succ, hC, add_comm]

/-- Over an infinite integral domain, for every nonzero polynomial `p` some invertible linear change
of variables makes the leading coefficient of `p` in the first variable a nonzero constant, and the
degree of `p` in the first variable equal to its total degree. -/
theorem exists_leadingCoeff_finSuccEquiv_linearSubst_eq_C {R : Type*} [CommRing R] [IsDomain R]
    [Infinite R] {p : MvPolynomial (Fin (n + 1)) R} (hp : p ≠ 0) :
    ∃ (M : GL (Fin (n + 1)) R) (c : R), c ≠ 0 ∧
      (finSuccEquiv R n (linearSubst M.val p)).leadingCoeff = C c ∧
      (finSuccEquiv R n (linearSubst M.val p)).natDegree = p.totalDegree := by
  obtain ⟨a, ha⟩ := TauCeti.exists_eval_insertNth_homogeneousComponent_ne_zero hp 0
  obtain ⟨M, hM⟩ := exists_finSuccEquiv_linearSubst_eq_shearToPolynomial a
  refine ⟨M, _, ha, ?_, ?_⟩
  · rw [hM, leadingCoeff_shearToPolynomial_of_eval_ne_zero p 0 a ha]
  · rw [hM, natDegree_shearToPolynomial_eq_of_eval_ne_zero p 0 a ha]

/-- Over an infinite field, every nonzero polynomial `p` is, up to a nonzero scalar and an
invertible linear change of variables, monic in the first variable of degree equal to its total
degree. -/
theorem exists_monic_finSuccEquiv_C_mul_linearSubst {F : Type*} [Field F] [Infinite F]
    {p : MvPolynomial (Fin (n + 1)) F} (hp : p ≠ 0) :
    ∃ (M : GL (Fin (n + 1)) F) (a : F), a ≠ 0 ∧
      (finSuccEquiv F n (C a * linearSubst M.val p)).Monic ∧
      (finSuccEquiv F n (C a * linearSubst M.val p)).natDegree = p.totalDegree := by
  obtain ⟨M, c, hc, hlead, hdeg⟩ := exists_leadingCoeff_finSuccEquiv_linearSubst_eq_C hp
  have hC : finSuccEquiv F n (C c⁻¹) = Polynomial.C (C c⁻¹) := by simp [finSuccEquiv_apply]
  have hmul : C c⁻¹ * (finSuccEquiv F n (linearSubst M.val p)).leadingCoeff = 1 := by
    rw [hlead, ← C_mul, inv_mul_cancel₀ hc, C_1]
  refine ⟨M, c⁻¹, inv_ne_zero hc, ?_, ?_⟩
  · rw [map_mul, hC]
    exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one hmul
  · rw [map_mul, hC, Polynomial.natDegree_C_mul_of_mul_ne_zero (hmul ▸ one_ne_zero), hdeg]

end MvPolynomial
