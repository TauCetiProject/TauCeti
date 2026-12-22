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
(`Polynomial.Monic.discr_map`). This file records consequences of that for the monic polynomial
`TauCeti.Polynomial.monicOfCoeff c` with lower coefficients `c`, and computes the discriminant in
degree two.

* `monicOfCoeff c` is the specialization at `c` of Mathlib's free monic polynomial
  `Polynomial.freeMonic`, whose lower coefficients are the variables, so its discriminant is the
  value at `c` of the discriminant of `Polynomial.freeMonic`: a polynomial function of `c`, and
  over a normed field an analytic one.
* Reducing modulo `m`, the discriminant of the monic integer polynomial `monicOfCoeff c` depends
  only on the residues of the coefficients `c` modulo `m`; it is the discriminant over `ZMod m`
  of the reduced polynomial.

For a monic quadratic the discriminant is `c₁ ^ 2 - 4 c₀`. When `4` is a unit it is, for each
fixed `c₁`, a bijective function of `c₀`, so its values are equidistributed.

## Main results

* `TauCeti.Polynomial.map_eval_freeMonic`: the free monic polynomial specializes to
  `monicOfCoeff c` at `c`.
* `TauCeti.Polynomial.eval_discr_freeMonic`: the discriminant of `monicOfCoeff c` is the value at
  `c` of the discriminant of the free monic polynomial.

* `TauCeti.Polynomial.discr_monicOfCoeff_modEq`: integral coefficient tuples that are congruent
  modulo `m` give monic polynomials with congruent discriminants.
* `TauCeti.Polynomial.intCast_discr_monicOfCoeff_val`: reducing modulo `m` the discriminant of
  the canonical integral lift `(c i).val` of a residue tuple `c` gives the discriminant of
  `monicOfCoeff c` over `ZMod m`.
* `TauCeti.Polynomial.dvd_discr_monicOfCoeff_val_iff`: divisibility of the discriminant by a
  divisor of `m` can be tested on any integral lift of a residue tuple modulo `m`, in particular
  on the canonical lifts `(a i).val`.
* `TauCeti.Polynomial.discr_monicOfCoeff_two`: the monic quadratic `x ^ 2 + c₁ x + c₀` has
  discriminant `c₁ ^ 2 - 4 c₀`.
* `TauCeti.Polynomial.natCard_subtype_discr_monicOfCoeff_two`: when `4` is a unit, the
  discriminant of a monic quadratic is equidistributed: each value is taken by `Nat.card R`
  coefficient tuples.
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

/-- Reducing modulo `m` the discriminant of the canonical integral lift `(c i).val` of a residue
tuple `c` gives the discriminant of `monicOfCoeff c` over `ZMod m`. -/
theorem intCast_discr_monicOfCoeff_val {m : ℕ} [NeZero m] (c : Fin n → ZMod m) :
    ((monicOfCoeff fun i ↦ ((c i).val : ℤ)).discr : ZMod m) = (monicOfCoeff c).discr := by
  rw [← eq_intCast (Int.castRingHom (ZMod m)), ← (monic_monicOfCoeff _).discr_map,
    map_monicOfCoeff]
  simp only [eq_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Divisibility of the discriminant by a divisor `k` of the modulus `m` can be tested on any
integral lift of a residue tuple, in particular on the canonical lifts `(a i).val`. -/
theorem dvd_discr_monicOfCoeff_val_iff {m k : ℕ} [NeZero m] (hk : k ∣ m) (a : Fin n → ZMod m)
    {c : Fin n → ℤ} (hc : ∀ i, (c i : ZMod m) = a i) :
    (k : ℤ) ∣ (monicOfCoeff fun i ↦ ((a i).val : ℤ)).discr ↔ (k : ℤ) ∣ (monicOfCoeff c).discr := by
  have h := discr_monicOfCoeff_modEq (m := m) (c := fun i ↦ ((a i).val : ℤ)) (d := c) fun i ↦ by
    rw [← ZMod.intCast_eq_intCast_iff, hc, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero,
    h.of_dvd (Int.natCast_dvd_natCast.mpr hk)]

/-- The monic quadratic `x ^ 2 + c₁ x + c₀` has discriminant `c₁ ^ 2 - 4 c₀`. -/
@[simp]
theorem discr_monicOfCoeff_two {R : Type*} [CommRing R] (c : Fin 2 → R) :
    (monicOfCoeff c).discr = c 1 ^ 2 - 4 * c 0 := by
  nontriviality R
  rw [(monic_monicOfCoeff c).discr_eq_discrim_of_natDegree_eq_two (natDegree_monicOfCoeff c),
    discrim]
  have h1 := coeff_monicOfCoeff c 1
  have h0 := coeff_monicOfCoeff c 0
  simp only [Fin.val_one, Fin.val_zero] at h1 h0
  rw [h1, h0, mul_one]

/-- **Monic quadratic discriminants are equidistributed.** When `4` is a unit in `R`, for each
linear coefficient `b` the discriminant `b ^ 2 - 4c` of `x ^ 2 + b x + c` is a bijective function
of the constant coefficient `c`. So the coefficient tuples whose discriminant satisfies `Q` number
`Nat.card R` times the elements of `R` satisfying `Q`. -/
theorem natCard_subtype_discr_monicOfCoeff_two {R : Type*} [CommRing R] (h4 : IsUnit (4 : R))
    (Q : R → Prop) :
    Nat.card {c : Fin 2 → R // Q (monicOfCoeff c).discr} =
      Nat.card R * Nat.card {d : R // Q d} := by
  obtain ⟨u, hu⟩ := h4
  have h4u : (4 : R) * ↑u⁻¹ = 1 := by rw [← hu, Units.mul_inv]
  have hinv (b d : R) : b ^ 2 - 4 * ((b ^ 2 - d) * ↑u⁻¹) = d := by
    linear_combination -(b ^ 2 - d) * h4u
  rw [← Nat.card_prod]
  -- Send the tuple `(c₀, c₁)` to the linear coefficient `c₁` and the discriminant.
  exact Nat.card_congr
    { toFun c := (c.val 1, ⟨c.val 1 ^ 2 - 4 * c.val 0, by simpa using c.property⟩)
      invFun x := ⟨![(x.fst ^ 2 - x.snd.val) * ↑u⁻¹, x.fst], by simpa [hinv] using x.snd.property⟩
      left_inv c := by
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero]
          linear_combination c.val 0 * h4u
        · simp
      right_inv x := by ext <;> simp [hinv] }

end TauCeti.Polynomial
