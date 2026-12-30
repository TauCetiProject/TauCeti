/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.Basic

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

variable {R : Type*} [CommRing R] {f g : R[X]}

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

variable [DecompositionMonoid R[X]] {r s : ℕ}

/-- A conjugacy of primary blocks recovers both the irreducible and the block length.
Only the source exponent needs to be positive. The decomposition hypothesis on the
polynomial ring ensures that its irreducibles are prime. -/
theorem eq_and_eq_of_intertwines_root_mul_pow (hf : f.Monic) (hg : g.Monic)
    (hfi : Irreducible f) (hgi : Irreducible g) (hr : 0 < r)
    (e : AdjoinRoot (f ^ r) ≃ₗ[R] AdjoinRoot (g ^ s))
    (he : ∀ x, e (root (f ^ r) * x) = root (g ^ s) * e x) :
    f = g ∧ r = s := by
  have h := eq_of_intertwines_root_mul (hf.pow r) (hg.pow s) e he
  have hd : f ∣ g ^ s := (dvd_pow_self f hr.ne').trans h.dvd
  have hfg := eq_of_monic_of_associated hf hg
    (hfi.associated_of_dvd hgi (hfi.prime.dvd_of_dvd_pow hd))
  subst g
  refine ⟨rfl, Nat.eq_of_mul_eq_mul_right (hf.natDegree_pos_of_not_isUnit hfi.not_isUnit) ?_⟩
  simpa only [hf.natDegree_pow] using congrArg natDegree h

end AdjoinRoot
