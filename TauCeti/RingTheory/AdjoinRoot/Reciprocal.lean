/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Reverse.Monic
public import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.Algebra.Polynomial.Reverse.Involution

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
    (hg : f.reverse ∣ g) : AdjoinRoot g →ₐ[K] AdjoinRoot f :=
  liftAlgHom _ (Algebra.ofId K _) ↑(rootUnit (isUnit_iff_ne_zero.mpr h))⁻¹ (by
    rw [Algebra.toRingHom_ofId]
    apply eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hg
    rw [← invOf_units, eval₂_reverse_eq_zero_iff, coe_rootUnit, ← aeval_def, aeval_eq, mk_self])

private theorem reciprocalHom_root (h : f.coeff 0 ≠ 0) (hg : f.reverse ∣ g) :
    reciprocalHom h hg (root g) = ↑(rootUnit (isUnit_iff_ne_zero.mpr h))⁻¹ :=
  liftAlgHom_root _ _ _ _

private theorem reciprocalHom_root_mul (h : f.coeff 0 ≠ 0) (hg : f.reverse ∣ g) :
    reciprocalHom h hg (root g) * root f = 1 := by
  rw [reciprocalHom_root]
  simpa only [coe_rootUnit] using (rootUnit (isUnit_iff_ne_zero.mpr h)).inv_mul

private theorem reciprocalHom_comp (h : f.coeff 0 ≠ 0) (k : g.coeff 0 ≠ 0)
    (hg : f.reverse ∣ g) (hf : g.reverse ∣ f) :
    (reciprocalHom h hg).comp (reciprocalHom k hf) = AlgHom.id K _ := by
  apply algHom_ext
  rw [AlgHom.comp_apply, AlgHom.id_apply]
  have he := congrArg (reciprocalHom h hg) (reciprocalHom_root_mul k hf)
  rw [map_mul, map_one] at he
  exact left_inv_eq_right_inv he (reciprocalHom_root_mul h hg)

/-- Substitution of the inverse root in both directions. -/
noncomputable def monicReciprocalEquiv (h : f.coeff 0 ≠ 0) :
    AdjoinRoot f ≃ₐ[K] AdjoinRoot f.monicReciprocal :=
  let k := coeff_zero_monicReciprocal_ne_zero h
  let e := reverse_monicReciprocal_dvd h
  let d := reverse_dvd_monicReciprocal f
  AlgEquiv.ofAlgHom (reciprocalHom k e) (reciprocalHom h d)
    (reciprocalHom_comp k h e d) (reciprocalHom_comp h k d e)

/-- The root maps to the inverse root in the reciprocal quotient. -/
@[simp]
theorem monicReciprocalEquiv_root (h : f.coeff 0 ≠ 0) :
    monicReciprocalEquiv h (root f) =
      ↑(rootUnit (isUnit_iff_ne_zero.mpr (coeff_zero_monicReciprocal_ne_zero h)))⁻¹ :=
  reciprocalHom_root (coeff_zero_monicReciprocal_ne_zero h) (reverse_monicReciprocal_dvd h)

/-- The inverse equivalence sends the reciprocal root to the inverse original root. -/
@[simp]
theorem monicReciprocalEquiv_symm_root (h : f.coeff 0 ≠ 0) :
    (monicReciprocalEquiv h).symm (root f.monicReciprocal) =
      ↑(rootUnit (isUnit_iff_ne_zero.mpr h))⁻¹ :=
  reciprocalHom_root h (reverse_dvd_monicReciprocal f)

theorem monicReciprocalEquiv_root_mul (h : f.coeff 0 ≠ 0) :
    monicReciprocalEquiv h (root f) * root f.monicReciprocal = 1 :=
  reciprocalHom_root_mul (coeff_zero_monicReciprocal_ne_zero h) (reverse_monicReciprocal_dvd h)

theorem monicReciprocalEquiv_symm_root_mul (h : f.coeff 0 ≠ 0) :
    (monicReciprocalEquiv h).symm (root f.monicReciprocal) * root f = 1 :=
  reciprocalHom_root_mul h (reverse_dvd_monicReciprocal f)

/-- Inverse multiplication by the original root becomes multiplication by the new root. -/
theorem monicReciprocalEquiv_mulLeftLinearEquiv_symm (h : f.coeff 0 ≠ 0)
    (x : AdjoinRoot f) :
    monicReciprocalEquiv h
        (((rootUnit (isUnit_iff_ne_zero.mpr h)).mulLeftLinearEquiv K (AdjoinRoot f)).symm x) =
      root f.monicReciprocal * monicReciprocalEquiv h x := by
  obtain ⟨y, rfl⟩ :=
    ((rootUnit (isUnit_iff_ne_zero.mpr h)).mulLeftLinearEquiv K (AdjoinRoot f)).surjective x
  rw [LinearEquiv.symm_apply_apply, Units.mulLeftLinearEquiv_apply, coe_rootUnit, map_mul,
    ← mul_assoc, mul_comm (root _), monicReciprocalEquiv_root_mul, one_mul]

/-- The comparison at a power, keeping the exponent on both sides. -/
noncomputable def monicReciprocalPowEquiv (h : f.coeff 0 ≠ 0) (r : ℕ) :
    AdjoinRoot (f ^ r) ≃ₐ[K] AdjoinRoot (f.monicReciprocal ^ r) :=
  have hr : (f ^ r).coeff 0 ≠ 0 := by
    rw [← constantCoeff_apply, map_pow, constantCoeff_apply]
    exact pow_ne_zero r h
  (monicReciprocalEquiv hr).trans (algEquivOfEq K _ _ (monicReciprocal_pow f r))

theorem monicReciprocalPowEquiv_root_mul (h : f.coeff 0 ≠ 0) (r : ℕ) :
    monicReciprocalPowEquiv h r (root (f ^ r)) * root (f.monicReciprocal ^ r) = 1 := by
  rw [monicReciprocalPowEquiv, AlgEquiv.trans_apply,
    ← algEquivOfEq_root (R := K) _ _ (monicReciprocal_pow f r), ← map_mul,
    monicReciprocalEquiv_root_mul, map_one]

theorem monicReciprocalPowEquiv_symm_root_mul (h : f.coeff 0 ≠ 0) (r : ℕ) :
    (monicReciprocalPowEquiv h r).symm (root (f.monicReciprocal ^ r)) * root (f ^ r) = 1 := by
  rw [monicReciprocalPowEquiv, AlgEquiv.symm_trans_apply, algEquivOfEq_symm,
    algEquivOfEq_root, monicReciprocalEquiv_symm_root_mul]

/-- At every exponent, the root maps to the inverse root in the reciprocal quotient. -/
@[simp]
theorem monicReciprocalPowEquiv_root (h : f.coeff 0 ≠ 0) (r : ℕ) :
    monicReciprocalPowEquiv h r (root (f ^ r)) =
      ↑(rootUnit (f := f.monicReciprocal ^ r) (by
        rw [← constantCoeff_apply, map_pow, constantCoeff_apply]
        exact (isUnit_iff_ne_zero.mpr (coeff_zero_monicReciprocal_ne_zero h)).pow r))⁻¹ := by
  apply Units.eq_inv_of_mul_eq_one_right
  rw [coe_rootUnit, monicReciprocalPowEquiv_root_mul]

/-- At every exponent, the inverse equivalence sends the root to the inverse original root. -/
@[simp]
theorem monicReciprocalPowEquiv_symm_root (h : f.coeff 0 ≠ 0) (r : ℕ) :
    (monicReciprocalPowEquiv h r).symm (root (f.monicReciprocal ^ r)) =
      ↑(rootUnit (f := f ^ r) (by
        rw [← constantCoeff_apply, map_pow, constantCoeff_apply]
        exact (isUnit_iff_ne_zero.mpr h).pow r))⁻¹ := by
  apply Units.eq_inv_of_mul_eq_one_right
  rw [coe_rootUnit, monicReciprocalPowEquiv_symm_root_mul]

/-- On primary blocks the same conjugacy holds at every exponent. -/
theorem monicReciprocalPowEquiv_mulLeftLinearEquiv_symm (h : f.coeff 0 ≠ 0) (r : ℕ)
    (x : AdjoinRoot (f ^ r)) :
    monicReciprocalPowEquiv h r
        (((rootUnit (f := f ^ r) (by
          rw [← constantCoeff_apply, map_pow, constantCoeff_apply]
          exact (isUnit_iff_ne_zero.mpr h).pow r)).mulLeftLinearEquiv
            K (AdjoinRoot (f ^ r))).symm x) =
      root (f.monicReciprocal ^ r) * monicReciprocalPowEquiv h r x := by
  rw [monicReciprocalPowEquiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    monicReciprocalEquiv_mulLeftLinearEquiv_symm, map_mul, algEquivOfEq_root]

end AdjoinRoot

/-- A polynomial with nonzero constant term is irreducible exactly when its
normalized reciprocal is irreducible. -/
theorem Polynomial.irreducible_monicReciprocal_iff {K : Type*} [Field K] {f : K[X]}
    (h : f.coeff 0 ≠ 0) :
    Irreducible f.monicReciprocal ↔ Irreducible f := by
  rw [monicReciprocal_def, irreducible_isUnit_mul (isUnit_C.2 (inv_ne_zero h).isUnit),
    irreducible_reverse_iff_of_coeff_zero_ne_zero h]
