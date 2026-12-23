/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Reverse.Monic
public import TauCeti.RingTheory.AdjoinRoot.Basic
import Mathlib.Algebra.Field.Equiv

/-!
# Inverting cyclic polynomial parameters

For a polynomial with nonzero constant coefficient, substitution of the
inverse root identifies the quotients by corresponding powers of the polynomial
and its monic reciprocal. The isomorphism conjugates the inverse of one root
action to the other. In particular it preserves the exponent even for repeated
factors. For a single irreducible factor this realizes the parameter change
for reversal of a band over an arbitrary field.
-/

public section

open Polynomial

namespace AdjoinRoot

variable {K : Type*} [Field K] {f g : K[X]}

private noncomputable def reciprocalHom (h : f.coeff 0 ≠ 0)
    (hg : f.reverse ∣ g) : AdjoinRoot g →ₐ[K] AdjoinRoot f := by
  letI := (isUnit_root_of_isUnit_coeff_zero (isUnit_iff_ne_zero.mpr h)).invertible
  refine liftAlgHom _ (Algebra.ofId K _) (⅟(root f)) ?_
  obtain ⟨p, hp⟩ := hg
  rw [Algebra.toRingHom_ofId, hp, ← aeval_def, map_mul]
  refine mul_eq_zero_of_left ?_ _
  rw [aeval_def, eval₂_reverse_eq_zero_iff, ← aeval_def, aeval_eq, mk_self]

private theorem reciprocalHom_root_mul (h : f.coeff 0 ≠ 0) (hg : f.reverse ∣ g) :
    reciprocalHom h hg (root g) * root f = 1 := by
  let := (isUnit_root_of_isUnit_coeff_zero (isUnit_iff_ne_zero.mpr h)).invertible
  rw [reciprocalHom, liftAlgHom_root, invOf_mul_self]

private theorem reciprocalHom_comp (h : f.coeff 0 ≠ 0) (k : g.coeff 0 ≠ 0)
    (hg : f.reverse ∣ g) (hf : g.reverse ∣ f) :
    (reciprocalHom h hg).comp (reciprocalHom k hf) = AlgHom.id K _ := by
  apply algHom_ext
  rw [AlgHom.comp_apply, AlgHom.id_apply]
  have he := congrArg (reciprocalHom h hg) (reciprocalHom_root_mul k hf)
  rw [map_mul, map_one] at he
  exact left_inv_eq_right_inv he (reciprocalHom_root_mul h hg)

private theorem reverse_monicReciprocal_dvd (h : f.coeff 0 ≠ 0) :
    f.monicReciprocal.reverse ∣ f := by
  refine ⟨C (f.coeff 0), ?_⟩
  rw [reverse_monicReciprocal h, mul_comm _ (C _), ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ h, map_one, one_mul]

private theorem reverse_dvd_monicReciprocal (f : K[X]) : f.reverse ∣ f.monicReciprocal := by
  rw [monicReciprocal_def]
  exact dvd_mul_left _ _

/-- Substitution of the inverse root in both directions. -/
noncomputable def monicReciprocalEquiv (h : f.coeff 0 ≠ 0) :
    AdjoinRoot f ≃ₐ[K] AdjoinRoot f.monicReciprocal :=
  let k := coeff_zero_monicReciprocal_ne_zero h
  let e := reverse_monicReciprocal_dvd h
  let d := reverse_dvd_monicReciprocal f
  AlgEquiv.ofAlgHom (reciprocalHom k e) (reciprocalHom h d)
    (reciprocalHom_comp k h e d) (reciprocalHom_comp h k d e)

@[simp]
theorem monicReciprocalEquiv_root_mul (h : f.coeff 0 ≠ 0) :
    monicReciprocalEquiv h (root f) * root f.monicReciprocal = 1 :=
  reciprocalHom_root_mul (coeff_zero_monicReciprocal_ne_zero h) (reverse_monicReciprocal_dvd h)

@[simp]
theorem monicReciprocalEquiv_symm_root_mul (h : f.coeff 0 ≠ 0) :
    (monicReciprocalEquiv h).symm (root f.monicReciprocal) * root f = 1 :=
  reciprocalHom_root_mul h (reverse_dvd_monicReciprocal f)

/-- Inverse multiplication by the original root becomes multiplication by the new root. -/
theorem monicReciprocalEquiv_mulLeftLinearEquiv_symm (h : f.coeff 0 ≠ 0)
    (x : AdjoinRoot f) :
    monicReciprocalEquiv h
        (((isUnit_root_of_isUnit_coeff_zero (isUnit_iff_ne_zero.mpr h)).unit.mulLeftLinearEquiv
          K (AdjoinRoot f)).symm x) =
      root f.monicReciprocal * monicReciprocalEquiv h x := by
  obtain ⟨y, rfl⟩ :=
    ((isUnit_root_of_isUnit_coeff_zero (isUnit_iff_ne_zero.mpr h)).unit.mulLeftLinearEquiv
      K (AdjoinRoot f)).surjective x
  rw [LinearEquiv.symm_apply_apply, Units.mulLeftLinearEquiv_apply, IsUnit.unit_spec, map_mul,
    ← mul_assoc, mul_comm (root _), monicReciprocalEquiv_root_mul, one_mul]

/-- The comparison at a power, keeping the exponent on both sides. -/
noncomputable def monicReciprocalPowEquiv (h : f.coeff 0 ≠ 0) (r : ℕ) :
    AdjoinRoot (f ^ r) ≃ₐ[K] AdjoinRoot (f.monicReciprocal ^ r) :=
  have hr : (f ^ r).coeff 0 ≠ 0 := by
    rw [← constantCoeff_apply, map_pow, constantCoeff_apply]
    exact pow_ne_zero r h
  (monicReciprocalEquiv hr).trans (algEquivOfEq K _ _ (monicReciprocal_pow f r))

@[simp]
theorem monicReciprocalPowEquiv_root_mul (h : f.coeff 0 ≠ 0) (r : ℕ) :
    monicReciprocalPowEquiv h r (root (f ^ r)) * root (f.monicReciprocal ^ r) = 1 := by
  rw [monicReciprocalPowEquiv, AlgEquiv.trans_apply,
    ← algEquivOfEq_root (R := K) _ _ (monicReciprocal_pow f r), ← map_mul,
    monicReciprocalEquiv_root_mul, map_one]

@[simp]
theorem monicReciprocalPowEquiv_symm_root_mul (h : f.coeff 0 ≠ 0) (r : ℕ) :
    (monicReciprocalPowEquiv h r).symm (root (f.monicReciprocal ^ r)) * root (f ^ r) = 1 := by
  rw [monicReciprocalPowEquiv, AlgEquiv.symm_trans_apply, algEquivOfEq_symm,
    algEquivOfEq_root, monicReciprocalEquiv_symm_root_mul]

end AdjoinRoot

/-- A polynomial with nonzero constant term is irreducible exactly when its
normalized reciprocal is irreducible. -/
theorem Polynomial.irreducible_monicReciprocal_iff {K : Type*} [Field K] {f : K[X]}
    (h : f.coeff 0 ≠ 0) :
    Irreducible f.monicReciprocal ↔ Irreducible f := by
  simpa only [AdjoinRoot.isField_iff_irreducible] using
    (AdjoinRoot.monicReciprocalEquiv h).toMulEquiv.isField_congr.symm
