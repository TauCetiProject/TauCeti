/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Reverse.Monic
public import TauCeti.RingTheory.AdjoinRoot.Intertwining
import Mathlib.Algebra.Field.Equiv
import TauCeti.RingTheory.AdjoinRoot.Basic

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
    (hg : f.reverse ∣ g) (r : ℕ) :
    AdjoinRoot (g ^ r) →ₐ[K] AdjoinRoot (f ^ r) := by
  letI := (isUnit_root_of_isUnit_coeff_zero
    (isUnit_coeff_zero_pow (isUnit_iff_ne_zero.mpr h) r)).invertible
  refine liftAlgHom _ (Algebra.ofId K _) (⅟(root (f ^ r))) ?_
  obtain ⟨p, hp⟩ := hg
  rw [Algebra.toRingHom_ofId, hp, mul_pow, ← aeval_def, map_mul]
  refine mul_eq_zero_of_left ?_ _
  rw [aeval_def]
  have hr : (f ^ r).reverse = f.reverse ^ r := by
    induction r with
    | zero => simp [reverse]
    | succ r ih => rw [pow_succ, reverse_mul_of_domain, ih, pow_succ]
  rw [← hr, eval₂_reverse_eq_zero_iff, ← aeval_def, aeval_eq, mk_self]

private theorem reciprocalHom_root_mul (h : f.coeff 0 ≠ 0)
    (hg : f.reverse ∣ g) (r : ℕ) :
    reciprocalHom h hg r (root (g ^ r)) * root (f ^ r) = 1 := by
  let := (isUnit_root_of_isUnit_coeff_zero
    (isUnit_coeff_zero_pow (isUnit_iff_ne_zero.mpr h) r)).invertible
  rw [reciprocalHom, liftAlgHom_root, invOf_mul_self]

private theorem reciprocalHom_comp (h : f.coeff 0 ≠ 0) (k : g.coeff 0 ≠ 0)
    (hg : f.reverse ∣ g) (hf : g.reverse ∣ f) (r : ℕ) :
    (reciprocalHom h hg r).comp (reciprocalHom k hf r) = AlgHom.id K _ := by
  apply algHom_ext
  rw [AlgHom.comp_apply, AlgHom.id_apply]
  have he := congrArg (reciprocalHom h hg r) (reciprocalHom_root_mul k hf r)
  rw [map_mul, map_one] at he
  exact left_inv_eq_right_inv he (reciprocalHom_root_mul h hg r)

/-- Substitution of the inverse root on both sides, for quotients by any power. -/
noncomputable def monicReciprocalEquiv (h : f.coeff 0 ≠ 0) (r : ℕ) :
    AdjoinRoot (f ^ r) ≃ₐ[K] AdjoinRoot (f.monicReciprocal ^ r) :=
  let k := coeff_zero_monicReciprocal_ne_zero h
  let e := reverse_monicReciprocal_dvd h
  have d : f.reverse ∣ f.monicReciprocal := by rw [monicReciprocal_eq]; exact dvd_mul_left _ _
  AlgEquiv.ofAlgHom (reciprocalHom k e r) (reciprocalHom h d r)
    (reciprocalHom_comp k h e d r) (reciprocalHom_comp h k d e r)

/-- The image of the distinguished root is inverse to the new root. -/
theorem monicReciprocalEquiv_root_mul (h : f.coeff 0 ≠ 0) (r : ℕ) :
    monicReciprocalEquiv h r (root (f ^ r)) * root (f.monicReciprocal ^ r) = 1 :=
  reciprocalHom_root_mul (coeff_zero_monicReciprocal_ne_zero h)
    (reverse_monicReciprocal_dvd h) r

/-- The parameter comparison conjugates inverse multiplication to forward multiplication. -/
theorem monicReciprocalEquiv_symm_rootMulEquiv (h : f.coeff 0 ≠ 0)
    (r : ℕ) (x : AdjoinRoot (f ^ r)) :
    monicReciprocalEquiv h r
        ((rootMulEquiv (isUnit_coeff_zero_pow (isUnit_iff_ne_zero.mpr h) r)).symm x) =
      rootMulEquiv
        (isUnit_coeff_zero_pow (isUnit_iff_ne_zero.mpr (coeff_zero_monicReciprocal_ne_zero h)) r)
        (monicReciprocalEquiv h r x) := by
  obtain ⟨y, rfl⟩ :=
    (rootMulEquiv (isUnit_coeff_zero_pow (isUnit_iff_ne_zero.mpr h) r)).surjective x
  rw [LinearEquiv.symm_apply_apply, rootMulEquiv_apply, rootMulEquiv_apply, map_mul,
    ← mul_assoc, mul_comm (root _), monicReciprocalEquiv_root_mul, one_mul]

end AdjoinRoot

/-- A polynomial with nonzero constant term is irreducible exactly when its
normalized reciprocal is irreducible. -/
theorem Polynomial.irreducible_monicReciprocal_iff {K : Type*} [Field K] {f : K[X]}
    (h : f.coeff 0 ≠ 0) :
    Irreducible f.monicReciprocal ↔ Irreducible f := by
  simpa only [pow_one, AdjoinRoot.isField_iff_irreducible] using
    (AdjoinRoot.monicReciprocalEquiv h 1).toMulEquiv.isField_congr.symm
