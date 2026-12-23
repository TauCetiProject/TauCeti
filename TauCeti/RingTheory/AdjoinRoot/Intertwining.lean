/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Multiplication by the adjoined root

The operator on the cyclic parameter space of a band is multiplication by the class
of the indeterminate. An intertwiner respects multiplication by every polynomial in
that class. Thus an intertwining equivalence recovers the monic defining polynomial,
including its exponent in the primary case.
-/

public section

open Polynomial

namespace AdjoinRoot

section CommRing

variable {R : Type*} [CommRing R] {f g : R[X]}

/-- The automorphism given by multiplication by the adjoined root. -/
noncomputable def rootMulEquiv (hf : IsUnit (f.coeff 0)) :
    AdjoinRoot f ≃ₗ[R] AdjoinRoot f :=
  (LinearEquiv.smulOfUnit (M := AdjoinRoot f)
    (isUnit_root_of_isUnit_coeff_zero hf).unit).restrictScalars R

@[simp] theorem rootMulEquiv_apply (hf : IsUnit (f.coeff 0)) (x : AdjoinRoot f) :
    rootMulEquiv hf x = root f * x := by rfl

/-- Intertwining the two root actions suffices to intertwine every polynomial action. -/
theorem map_mk_mul_of_intertwines (e : AdjoinRoot f →ₗ[R] AdjoinRoot g)
    (he : ∀ x, e (root f * x) = root g * e x) (p : R[X]) (x : AdjoinRoot f) :
    e (mk f p * x) = mk g p * e x := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [mk_C, mk_C, ← algebraMap_eq, ← algebraMap_eq, ← Algebra.smul_def,
      ← Algebra.smul_def, map_smul]
  | add p q hp hq => rw [map_add, map_add, add_mul, add_mul, map_add, hp, hq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ X, map_mul (mk f), map_mul (mk g), mk_X, mk_X,
      mul_assoc, mul_assoc, he, ih]

/-- A surjective intertwiner makes the target relation divide the source relation. -/
theorem dvd_of_surjective_intertwiner (e : AdjoinRoot f →ₗ[R] AdjoinRoot g)
    (hs : Function.Surjective e) (he : ∀ x, e (root f * x) = root g * e x) : g ∣ f := by
  obtain ⟨x, hx⟩ := hs 1
  have h := map_mk_mul_of_intertwines e he f x
  rw [mk_self, zero_mul, map_zero, hx, mul_one] at h
  exact mk_eq_zero.mp h.symm

/-- A linear conjugacy of root multiplications determines a monic defining polynomial. -/
theorem eq_of_intertwines_root_mul (hf : f.Monic) (hg : g.Monic)
    (e : AdjoinRoot f ≃ₗ[R] AdjoinRoot g)
    (he : ∀ x, e (root f * x) = root g * e x) : f = g := by
  rcases le_total f.natDegree g.natDegree with h | h
  · exact eq_of_monic_of_dvd_of_natDegree_le hg hf
      (dvd_of_surjective_intertwiner e.toLinearMap e.surjective he) h
  · symm
    apply eq_of_monic_of_dvd_of_natDegree_le hf hg _ h
    apply dvd_of_surjective_intertwiner e.symm.toLinearMap e.symm.surjective
    intro x
    apply e.injective
    simp [he]

end CommRing

variable {K : Type*} [Field K] {f g : K[X]} {r s : ℕ}

/-- Dimension of a cyclic block with defining relation a power of a polynomial. -/
theorem finrank_pow (f : K[X]) (r : ℕ) :
    Module.finrank K (AdjoinRoot (f ^ r)) = r * f.natDegree := by
  exact finrank_quotient_span_eq_natDegree.trans (natDegree_pow f r)

/-- A conjugacy of primary blocks recovers both the irreducible and the block length.
Only the source exponent needs to be positive. -/
theorem eq_and_eq_of_intertwines_root_mul_pow (hf : f.Monic) (hg : g.Monic)
    (hfi : Irreducible f) (hgi : Irreducible g) (hr : 0 < r)
    (e : AdjoinRoot (f ^ r) ≃ₗ[K] AdjoinRoot (g ^ s))
    (he : ∀ x, e (root (f ^ r) * x) = root (g ^ s) * e x) :
    f = g ∧ r = s := by
  have h := eq_of_intertwines_root_mul (hf.pow r) (hg.pow s) e he
  have hd : f ∣ g ^ s := (dvd_pow_self f hr.ne').trans h.dvd
  have hfg := eq_of_monic_of_associated hf hg
    (hfi.associated_of_dvd hgi (hfi.prime.dvd_of_dvd_pow hd))
  subst g
  refine ⟨rfl, Nat.eq_of_mul_eq_mul_right hfi.natDegree_pos ?_⟩
  simpa only [natDegree_pow] using congrArg natDegree h

end AdjoinRoot
