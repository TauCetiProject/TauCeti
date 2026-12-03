/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.Polynomial.Resultant.FreeMonic

/-!
# Discriminants of monic polynomials with prescribed coefficients

The discriminant of a monic polynomial commutes with base change
(`Polynomial.Monic.discr_map`). Two consequences for the monic polynomial
`TauCeti.Polynomial.monicOfCoeff c` with lower coefficients `c` are recorded here.

* `monicOfCoeff c` is the specialization at `c` of Mathlib's free monic polynomial
  `Polynomial.freeMonic`, whose lower coefficients are the variables, so its discriminant is the
  value at `c` of the discriminant of `Polynomial.freeMonic`: a polynomial function of `c`, and
  over a normed field an analytic one.
* Reducing modulo `m`, the discriminant of the monic integer polynomial `monicOfCoeff c` depends
  only on the residues of the coefficients `c` modulo `m`.

## Main results

* `TauCeti.Polynomial.map_eval_freeMonic`: the free monic polynomial specializes to
  `monicOfCoeff c` at `c`.
* `TauCeti.Polynomial.eval_discr_freeMonic`: the discriminant of `monicOfCoeff c` is the value at
  `c` of the discriminant of the free monic polynomial.

* `TauCeti.Polynomial.discr_monicOfCoeff_modEq`: integral coefficient tuples that are congruent
  modulo `m` give monic polynomials with congruent discriminants.
* `TauCeti.Polynomial.dvd_discr_monicOfCoeff_val_iff`: divisibility of the discriminant by a
  divisor of `m` can be tested on any integral lift of a residue tuple modulo `m`, in particular
  on the canonical lifts `(a i).val`.
-/

public section

open Polynomial

namespace TauCeti.Polynomial

variable {n : ℕ}

/-- The free monic polynomial `Polynomial.freeMonic R n` specializes, at a coefficient tuple `c`,
to the monic polynomial `monicOfCoeff c` whose lower coefficients are `c`. -/
@[simp]
theorem map_eval_freeMonic {R : Type*} [CommRing R] (c : Fin n → R) :
    (freeMonic R n).map (MvPolynomial.eval c) = monicOfCoeff c := by
  nontriviality R
  have h := map_aeval_coeff_freeMonic (R := R) (monic_monicOfCoeff c) (natDegree_monicOfCoeff c)
  simp only [coeff_monicOfCoeff, AlgHom.toRingHom_eq_coe] at h
  rwa [MvPolynomial.coe_aeval_eq_eval] at h

/-- **The discriminant is a polynomial function of the coefficients.** The discriminant of the
monic polynomial `monicOfCoeff c` with lower coefficients `c` is the value at `c` of the
discriminant of the free monic polynomial `Polynomial.freeMonic R n`. -/
theorem eval_discr_freeMonic {R : Type*} [CommRing R] (c : Fin n → R) :
    MvPolynomial.eval c (freeMonic R n).discr = (monicOfCoeff c).discr := by
  rw [← (monic_freeMonic R n).discr_map, map_eval_freeMonic]

/-- Integral coefficient tuples that are congruent modulo `m` give monic polynomials whose
discriminants are congruent modulo `m`. -/
theorem discr_monicOfCoeff_modEq {m : ℕ} {c d : Fin n → ℤ} (h : ∀ i, c i ≡ d i [ZMOD m]) :
    (monicOfCoeff c).discr ≡ (monicOfCoeff d).discr [ZMOD m] := by
  have hcd : (fun i ↦ Int.castRingHom (ZMod m) (c i)) = fun i ↦ Int.castRingHom (ZMod m) (d i) :=
    funext fun i ↦ (ZMod.intCast_eq_intCast_iff _ _ _).mpr (h i)
  have := congrArg (fun c ↦ (monicOfCoeff c).discr) hcd
  rw [← map_monicOfCoeff, ← map_monicOfCoeff, (monic_monicOfCoeff c).discr_map,
    (monic_monicOfCoeff d).discr_map, eq_intCast, eq_intCast] at this
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp this

/-- Divisibility of the discriminant by a divisor `k` of the modulus `m` can be tested on any
integral lift of a residue tuple, in particular on the canonical lifts `(a i).val`. -/
theorem dvd_discr_monicOfCoeff_val_iff {m k : ℕ} [NeZero m] (hk : k ∣ m) (a : Fin n → ZMod m)
    {c : Fin n → ℤ} (hc : ∀ i, (c i : ZMod m) = a i) :
    (k : ℤ) ∣ (monicOfCoeff fun i ↦ ((a i).val : ℤ)).discr ↔ (k : ℤ) ∣ (monicOfCoeff c).discr := by
  have h := discr_monicOfCoeff_modEq (m := m) (c := fun i ↦ ((a i).val : ℤ)) (d := c) fun i ↦ by
    rw [← ZMod.intCast_eq_intCast_iff, hc, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero,
    h.of_dvd (Int.natCast_dvd_natCast.mpr hk)]

end TauCeti.Polynomial
