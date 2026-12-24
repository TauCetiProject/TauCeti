/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.DifferentialRing
public import TauCeti.RingTheory.Robba.Amice.Field
public import TauCeti.RingTheory.Robba.Derivative

/-!
# The Amice field as a differential field

Let `K` be a complete discretely valued field. This file equips the Amice field over `K` with its
Gauss norm, `TauCeti.AmiceField K`, with the derivation `d/dt` of the Amice ring
(`TauCeti.AmiceRing.derivative`), and computes the coefficients of the iterated derivatives. The
derivation shifts the coefficients and multiplies them by integers, so it does not increase the
Gauss norm. The iterated derivatives of the element `t⁻¹` and their norms are computed explicitly.

## Main definitions

* The instance `Differential (TauCeti.AmiceField K)`: the derivation `d/dt`.
* `TauCeti.AmiceField.invT K`: the element `t⁻¹`.

## Main results

* `TauCeti.AmiceField.ofAbs_iterate_deriv_apply`: the coefficient of `tᵐ` in `(d/dt)ⁿ f` is
  `(m + 1) ⋯ (m + n) aₘ₊ₙ`.
* `TauCeti.AmiceField.norm_deriv_le`: the derivation `d/dt` does not increase the Gauss norm.
* `TauCeti.AmiceField.norm_iterate_deriv_invT`: the Gauss norm of `(d/dt)ⁿ t⁻¹` is `‖n!‖`.
-/

public section

open scoped Differential Nat NormedField Valued

namespace TauCeti

namespace AmiceField

open IsConvolutionRing WithAbs

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing 𝒪[K]]

/-- The derivation `d/dt` of the Amice field. -/
noncomputable instance : Differential (AmiceField K) where
  deriv := Derivation.mk'
    ((WithAbs.equiv (AmiceRing.gaussAbsoluteValue K)).symm.toAddMonoidHom.comp
      (((AmiceRing.derivative K : AmiceRing K →ₗ[K] AmiceRing K).toAddMonoidHom).comp
        (WithAbs.equiv (AmiceRing.gaussAbsoluteValue K)).toAddMonoidHom)).toIntLinearMap
    fun f g ↦ (WithAbs.equiv _).injective <| by simp

@[simp]
theorem ofAbs_deriv (f : AmiceField K) : ofAbs f′ = AmiceRing.derivative K (ofAbs f) :=
  (rfl)

/-- The coefficients of `(d/dt)ⁿ f` are `(m + 1) ⋯ (m + n) aₘ₊ₙ`. -/
theorem ofAbs_iterate_deriv_apply (f : AmiceField K) (n : ℕ) (m : ℤ) :
    ((ofAbs ((⇑(Differential.deriv : Derivation ℤ (AmiceField K) (AmiceField K)))^[n] f) :
      AmiceRing K) : ℤ → K) m =
      (∏ i ∈ Finset.range n, (m + 1 + i)) • ((ofAbs f : AmiceRing K) : ℤ → K) (m + n) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have hprod : ∏ i ∈ Finset.range (n + 1), (m + 1 + i) =
        (m + 1) * ∏ i ∈ Finset.range n, (m + 1 + 1 + i) := by
      rw [Finset.prod_range_succ', mul_comm]
      congr 1
      · simp
      · exact Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
    rw [Function.iterate_succ_apply', ofAbs_deriv, coe_derivative, laurentDerivative_apply, ih,
      smul_smul, hprod, Nat.cast_succ, add_assoc m 1 n, add_comm (1 : ℤ) n]

/-- The derivation `d/dt` does not increase the Gauss norm. -/
theorem norm_deriv_le (f : AmiceField K) : ‖f′‖ ≤ ‖f‖ := by
  rw [norm_eq_laurentGaussNorm, norm_eq_laurentGaussNorm, ofAbs_deriv, coe_derivative]
  simpa using laurentGaussNorm_laurentDerivative_le (S := K) one_pos
    (bddAbove_of_mem_amiceCoeff (ofAbs f).property)

/-- The derivation `d/dt` of the Amice field is bounded. -/
theorem exists_norm_deriv_le : ∃ C, ∀ f : AmiceField K, ‖f′‖ ≤ C * ‖f‖ :=
  ⟨1, fun f ↦ (one_mul ‖f‖).symm ▸ norm_deriv_le f⟩

/-! ### The iterated derivatives of `t⁻¹` -/

variable (K) in
/-- The element `t⁻¹` of the Amice field. -/
noncomputable def invT : AmiceField K :=
  toAbs _ (monomial (-1) 1)

@[simp]
theorem ofAbs_invT : ofAbs (invT K) = monomial (-1) 1 :=
  (rfl)

/-- `(d/dt)ⁿ t⁻¹ = (-1)ⁿ n! t⁻ⁿ⁻¹`. -/
theorem ofAbs_iterate_deriv_invT (n : ℕ) :
    ofAbs ((⇑(Differential.deriv : Derivation ℤ (AmiceField K) (AmiceField K)))^[n] (invT K)) =
      (monomial (-1 - n) ((-1) ^ n * (n ! : K)) : AmiceRing K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ofAbs_deriv, ih, derivative_monomial, Nat.factorial_succ,
      zsmul_eq_mul]
    congr 1
    · push_cast; ring
    · push_cast; ring

/-- The norm of `(d/dt)ⁿ t⁻¹` is `‖n!‖`. -/
theorem norm_iterate_deriv_invT (n : ℕ) :
    ‖(⇑(Differential.deriv : Derivation ℤ (AmiceField K) (AmiceField K)))^[n] (invT K)‖ =
      ‖(n ! : K)‖ := by
  rw [norm_eq_laurentGaussNorm, ofAbs_iterate_deriv_invT, coe_monomial,
    laurentGaussNorm_single zero_le_one]
  simp

end AmiceField

end TauCeti
