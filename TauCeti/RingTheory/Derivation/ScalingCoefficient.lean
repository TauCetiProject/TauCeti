/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.PPow
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Derivation.Localization
import TauCeti.RingTheory.Derivation.MapCoeffs

/-!
# Deligne's scaling coefficient in prime characteristic

Let `p` be a prime, let `A` be a commutative `R`-algebra of characteristic `p`, and let
`D : Derivation R A A`. For every `g : A`, Hochschild's formula `Derivation.pPow_smul` expresses the
`p`-th power of `g • D` through the coefficient `(g • D)^[p - 1] g`. This file proves Deligne's
formula for this coefficient ([Kat70, Proposition 5.3], with the sign corrected in [Kat70Err]),
`(g • D)^[p - 1] g = -g * D^[p - 1] (g ^ (p - 1))`,
which rewrites `Derivation.pPow_smul` as
`(g • D).pPow p = g ^ p • D.pPow p - (g * D^[p - 1] (g ^ (p - 1))) • D`.

## Main results

* `Derivation.smul_iterate_pred_self`: Deligne's formula
  `(g • D)^[p - 1] g = -g * D^[p - 1] (g ^ (p - 1))`.
* `Derivation.pPow_smul_eq_add_neg_smul`:
  `(g • D).pPow p = g ^ p • D.pPow p + (-(g * D^[p - 1] (g ^ (p - 1)))) • D`.

## Implementation notes

The formula is first proved when `g` is a unit. There `g⁻¹ • (g • D) = D`, and applying
`Derivation.pPow_smul` twice, to the extension of `D` to `A[X]` with `D X = 1`, compares the two
coefficients. The general case follows from `Derivation.eq_zero_of_semiconj_of_forall_unit`.

## References

* [Kat70] N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS **39**
  (1970), Proposition 5.3. The displayed formula has the wrong sign in front of the coefficient of
  `D`; see [Kat70Err].
* [Kat70Err] N. M. Katz, *Erratum to "Nilpotent connections and the monodromy theorem:
  applications of a result of Turrittin"*,
  <https://web.math.princeton.edu/~nmk/nilpconnErratum.pdf>.
-/

public section

open Polynomial

namespace Derivation

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

private theorem smul_iterate_pred_self_of_unit (p : ℕ) [Fact p.Prime] [CharP A p]
    (D : Derivation R A A) (u : Aˣ) :
    ((u : A) • D)^[p - 1] u = -(u : A) * D^[p - 1] ((u : A) ^ (p - 1)) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  let E : Derivation R A[X] A[X] := D.implicitDeriv 1
  have hEC : Function.Semiconj Polynomial.C D E := fun a ↦ (D.implicitDeriv_C 1 a).symm
  have hEX : E Polynomial.X = 1 := D.implicitDeriv_X 1
  let cu : A[X] := Polynomial.C (u : A)
  let cu_inv : A[X] := Polynomial.C (↑u⁻¹ : A)
  have hcu_mul : cu_inv * cu = 1 := by simp [cu, cu_inv, ← map_mul]
  have hcancel : cu_inv • (cu • E) = E := by
    rw [smul_smul, hcu_mul, one_smul]
  have hp1 := congrArg (fun δ : Derivation R A[X] A[X] ↦ δ.pPow p Polynomial.X) hcancel
  rw [pPow_smul, pPow_smul] at hp1
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hcancel, hEX, mul_one] at hp1
  have hcu_pow_mul : cu_inv ^ p * cu ^ p = 1 := by rw [← mul_pow, hcu_mul, one_pow]
  have hcoeff : cu_inv ^ p * ((cu • E)^[p - 1] cu) + cu * E^[p - 1] cu_inv = 0 := by
    linear_combination hp1 - E.pPow p Polynomial.X * hcu_pow_mul
  have hmul : (cu • E)^[p - 1] cu = -cu * (cu ^ p * E^[p - 1] cu_inv) := by
    have hcu_pow_mul' : cu ^ p * cu_inv ^ p = 1 := by
      rw [mul_comm, hcu_pow_mul]
    linear_combination cu ^ p * hcoeff - ((cu • E)^[p - 1] cu) * hcu_pow_mul'
  have hiter_mul : cu ^ p * E^[p - 1] cu_inv = E^[p - 1] (cu ^ (p - 1)) := by
    rw [← E.iterate_apply_mul_of_apply_eq_zero
      (E.map_pow_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero A[X] p) cu) (p - 1) cu_inv]
    congr 1
    nth_rw 1 [← Nat.sub_add_cancel hp]
    rw [pow_succ, mul_assoc, mul_comm cu cu_inv, hcu_mul, mul_one]
  rw [hiter_mul] at hmul
  have hEcu : Function.Semiconj Polynomial.C ⇑((u : A) • D) ⇑(cu • E) := fun a ↦ by
    simp only [_root_.smul_apply, smul_eq_mul, map_mul, hEC a, cu]
  have hC : Polynomial.C (((u : A) • D)^[p - 1] u) =
      Polynomial.C (-(u : A) * D^[p - 1] ((u : A) ^ (p - 1))) := by
    rw [hEcu.iterate_right (p - 1) (u : A), map_mul, map_neg,
      hEC.iterate_right (p - 1) ((u : A) ^ (p - 1)), map_pow]
    exact hmul
  exact Polynomial.C_injective hC

/-- A ring homomorphism intertwining two maps carries the difference of the two sides of Deligne's
formula for the first map at `b` to that for the second at the image of `b`. -/
private theorem map_deligne {B C : Type*} [CommRing B] [CommRing C] (φ : B →+* C) {f : B → B}
    {g : C → C} (h : Function.Semiconj φ f g) (p : ℕ) (b : B) :
    φ ((fun a ↦ b * f a)^[p - 1] b - -b * f^[p - 1] (b ^ (p - 1))) =
      (fun a ↦ φ b * g a)^[p - 1] (φ b) - -φ b * g^[p - 1] (φ b ^ (p - 1)) := by
  have hsmul : Function.Semiconj φ (fun a ↦ b * f a) (fun a ↦ φ b * g a) := fun a ↦ by
    rw [map_mul, h.eq]
  simp only [map_sub, map_mul, map_neg, map_pow, (h.iterate_right _).eq,
    (hsmul.iterate_right _).eq]

/-- **Deligne's scaling coefficient** ([Kat70, Proposition 5.3], with the sign corrected in
[Kat70Err]): in prime characteristic `p`, for any derivation `D : Derivation R A A` and `g : A`,
`(g • D)^[p - 1] g = -g * D^[p - 1] (g ^ (p - 1))`. -/
theorem smul_iterate_pred_self (p : ℕ) [Fact p.Prime] [CharP A p] (D : Derivation R A A) (g : A) :
    (g • D)^[p - 1] g = -g * D^[p - 1] (g ^ (p - 1)) := by
  rw [← sub_eq_zero]
  have hsmul : ⇑(g • D) = fun a ↦ g * D a := by
    ext a
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hsmul]
  refine eq_zero_of_semiconj_of_forall_unit p
    (fun B _ f b ↦ (fun a ↦ b * f a)^[p - 1] b - -b * f^[p - 1] (b ^ (p - 1)))
    (fun φ _ _ h b ↦ map_deligne φ h p b) (fun E u ↦ ?_) D g
  have hsmul' : (fun a ↦ u.val * E a) = ⇑(u.val • E) := by
    ext a
    rw [_root_.smul_apply, smul_eq_mul]
  rw [hsmul', sub_eq_zero]
  exact smul_iterate_pred_self_of_unit p E u

/-- Rewriting `Derivation.pPow_smul` with Deligne's coefficient ([Kat70, Proposition 5.3], with the
sign corrected in [Kat70Err]):
`(g • D).pPow p = g ^ p • D.pPow p + (-(g * D^[p - 1] (g ^ (p - 1)))) • D`. -/
theorem pPow_smul_eq_add_neg_smul (p : ℕ) [Fact p.Prime] [CharP A p] (D : Derivation R A A)
    (g : A) :
    (g • D).pPow p = g ^ p • D.pPow p + (-(g * D^[p - 1] (g ^ (p - 1)))) • D := by
  rw [pPow_smul, smul_iterate_pred_self, neg_mul]

end Derivation
