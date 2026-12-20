/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.PPow
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Derivation.Localization
import TauCeti.RingTheory.Derivation.MapCoeffs
import TauCeti.RingTheory.Derivation.PCurvature.RankOne

/-!
# Hochschild's identity and Deligne's scaling coefficient in prime characteristic

Let `p` be a prime, let `A` be a commutative `R`-algebra of characteristic `p`, and let
`D : Derivation R A A`. This file establishes two characteristic-`p` derivation identities used
in Katz's `p`-curvature theory:

* **Hochschild's identity** ([Kat72, (3.5.2.6)]): for every `x : A` (without assuming `x` is a
  unit or non-zero-divisor),
  `D^[p - 1] (x ^ (p - 1) * D x) - x ^ (p - 1) * D^[p] x = -(D x) ^ p`.
* **Deligne's scaling coefficient** ([Kat70, Proposition 5.3]): for every `g : A`,
  `(g • D)^[p - 1] g = -g * D^[p - 1] (g ^ (p - 1))`,
  which rewrites `Derivation.pPow_smul` as
  `(g • D).pPow p = g ^ p • D.pPow p - (g * D^[p - 1] (g ^ (p - 1))) • D`.

## Main results

* `Derivation.hochschild_identity`: general Hochschild identity in characteristic `p`.
* `Derivation.smul_iterate_pred_self`: Deligne's formula
  `(g • D)^[p - 1] g = -g * D^[p - 1] (g ^ (p - 1))`.
* `Derivation.pPow_smul_eq_sub`:
  `(g • D).pPow p = g ^ p • D.pPow p + (-(g * D^[p - 1] (g ^ (p - 1)))) • D`.

## Implementation notes

Both identities are first proved when the element is a unit (`u : Aˣ`), using
`Derivation.pow_add_iterate_eq_of_unit` and `Derivation.pPow_smul` respectively, together with
the fact that `D` commutes with multiplication by `p`-th powers in characteristic `p`. For an
arbitrary element `x : A`, we pass to the monic polynomial `f = X + C x ∈ A[X]` (a
non-zero-divisor), invert `f` in `Localization.Away f` where `algebraMap A[X] (Localization.Away f)`
is injective, extend `D.mapCoeffsToPolynomial` to the localization, pull the identity back to
`A[X]`, and evaluate at `0`.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS **39** (1970),
  Proposition 5.3.
* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), (3.5.2.4)–(3.5.2.6).
-/

public section

open Polynomial

namespace Derivation

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

private theorem iterate_mul_pow_char (p : ℕ) [CharP A p] (D : Derivation R A A) (k : ℕ)
    (a b : A) : D^[k] (a ^ p * b) = a ^ p * D^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Derivation.leibniz,
      Derivation.leibniz_pow]
    simp [smul_eq_mul]

private theorem neg_pow_char (p : ℕ) [Fact p.Prime] [CharP A p] (a : A) : (-a) ^ p = -a ^ p := by
  rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | hodd
  · have h2 : (2 : A) = 0 := CharP.cast_eq_zero A 2
    linear_combination a ^ 2 * h2
  · exact (Nat.odd_iff.mpr hodd).neg_pow a

private theorem iterate_extendOfIsLocalization_algebraMap {R' B L : Type*} [CommRing R']
    [CommRing B] [Algebra R' B] [CommRing L] [Algebra R' L] [Algebra B L] [IsScalarTower R' B L]
    (S : Submonoid B) [IsLocalization S L] (D : Derivation R' B B) (k : ℕ) (b : B) :
    (((Algebra.linearMap B L).compDer D).extendOfIsLocalization (T := L) S)^[k]
        (algebraMap B L b) =
      algebraMap B L (D^[k] b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      extendOfIsLocalization_algebraMap]
    rfl

private theorem smul_iterate_extendOfIsLocalization_algebraMap {R' B L : Type*} [CommRing R']
    [CommRing B] [Algebra R' B] [CommRing L] [Algebra R' L] [Algebra B L] [IsScalarTower R' B L]
    (S : Submonoid B) [IsLocalization S L] (D : Derivation R' B B) (g : B) (k : ℕ) (b : B) :
    ((algebraMap B L g) •
        ((Algebra.linearMap B L).compDer D).extendOfIsLocalization (T := L) S)^[k]
        (algebraMap B L b) =
      algebraMap B L ((g • D)^[k] b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      _root_.smul_apply, _root_.smul_apply, extendOfIsLocalization_algebraMap, smul_eq_mul,
      smul_eq_mul, map_mul]
    rfl

private theorem eval_zero_iterate_mapCoeffsToPolynomial (D : Derivation R A A) (k : ℕ)
    (f : A[X]) :
    Polynomial.eval 0 (D.mapCoeffsToPolynomial^[k] f) = D^[k] (Polynomial.eval 0 f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
      ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero,
      coeff_mapCoeffsToPolynomial]

private theorem eval_zero_smul_iterate_mapCoeffsToPolynomial (D : Derivation R A A) (g : A[X])
    (k : ℕ) (f : A[X]) :
    Polynomial.eval 0 ((g • D.mapCoeffsToPolynomial)^[k] f) =
      ((Polynomial.eval 0 g) • D)^[k] (Polynomial.eval 0 f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul, Polynomial.eval_mul]
    simp only [← Polynomial.coeff_zero_eq_eval_zero, coeff_mapCoeffsToPolynomial]

private theorem hochschild_identity_of_unit (p : ℕ) [Fact p.Prime] [CharP A p]
    (D : Derivation R A A) (u : Aˣ) :
    D^[p - 1] ((u : A) ^ (p - 1) * D u) - (u : A) ^ (p - 1) * D^[p] u = -(D u) ^ p := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  set a : A := -(↑u⁻¹ : A) * D u
  set b : A := -(↑u⁻¹ : A) * D^[p] u
  have ha : D u + a * u = 0 := by
    simp only [a]
    linear_combination -D u * u.inv_mul
  have hb : D.pPow p u + b * u = 0 := by
    simp only [b, pPow_apply]
    linear_combination -D^[p] u * u.inv_mul
  have hunit := pow_add_iterate_eq_of_unit p D u ha hb
  have hmul := congrArg ((u : A) ^ p * ·) hunit
  have hpow : (u : A) ^ p * (↑u⁻¹ : A) = (u : A) ^ (p - 1) := by
    nth_rw 1 [← Nat.sub_add_cancel hp]
    rw [pow_succ, mul_assoc, u.mul_inv, mul_one]
  have hup_a : (u : A) ^ p * a = -((u : A) ^ (p - 1) * D u) := by
    simp only [a]
    linear_combination -D u * hpow
  have hup_b : (u : A) ^ p * b = -((u : A) ^ (p - 1) * D^[p] u) := by
    simp only [b]
    linear_combination -D^[p] u * hpow
  have hup_ap : (u : A) ^ p * a ^ p = -(D u) ^ p := by
    rw [← mul_pow, show (u : A) * a = -D u by simp only [a]; linear_combination -D u * u.mul_inv,
      neg_pow_char p]
  have hup_iter : (u : A) ^ p * D^[p - 1] a = -D^[p - 1] ((u : A) ^ (p - 1) * D u) := by
    rw [← iterate_mul_pow_char p D (p - 1) u a, hup_a]
    have hneg : ∀ (k : ℕ) (z : A), D^[k] (-z) = -D^[k] z := fun k z ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_neg]
    exact hneg (p - 1) _
  rw [mul_add, hup_ap, hup_iter, hup_b] at hmul
  linear_combination -hmul

private theorem hochschild_identity_via_loc (p : ℕ) [Fact p.Prime] [CharP A p]
    (D : Derivation R A A) (x : A) (L : Type*) [CommRing L] [Algebra A[X] L]
    [IsLocalization (Submonoid.powers (Polynomial.X + Polynomial.C x)) L] :
    D^[p - 1] (x ^ (p - 1) * D x) - x ^ (p - 1) * D^[p] x = -(D x) ^ p := by
  let f : A[X] := Polynomial.X + Polynomial.C x
  have hmem : Submonoid.powers f ≤ nonZeroDivisors A[X] :=
    Submonoid.powers_le.mpr (Polynomial.Monic.mem_nonZeroDivisors (Polynomial.monic_X_add_C x))
  have hinj : Function.Injective (algebraMap A[X] L) := IsLocalization.injective L hmem
  have : CharP L p := charP_of_injective_algebraMap hinj p
  let D₁ : Derivation ℤ A[X] A[X] := (D.restrictScalars ℤ).mapCoeffsToPolynomial
  let D₂ : Derivation ℤ L L :=
    ((Algebra.linearMap A[X] L).compDer D₁).extendOfIsLocalization (T := L) (Submonoid.powers f)
  let u : Lˣ := (IsLocalization.Away.algebraMap_isUnit f).unit
  have hu : (u : L) = algebraMap A[X] L f := rfl
  have hL := hochschild_identity_of_unit p D₂ u
  rw [hu] at hL
  have hpoly : D₁^[p - 1] (f ^ (p - 1) * D₁ f) - f ^ (p - 1) * D₁^[p] f = -(D₁ f) ^ p := by
    apply hinj
    have hD₂f : D₂ (algebraMap A[X] L f) = algebraMap A[X] L (D₁ f) := by
      simp [D₂, extendOfIsLocalization_algebraMap]
    rw [hD₂f, ← map_pow, ← map_mul,
      iterate_extendOfIsLocalization_algebraMap (Submonoid.powers f) D₁,
      iterate_extendOfIsLocalization_algebraMap (Submonoid.powers f) D₁] at hL
    simpa only [map_sub, map_neg, map_pow, map_mul] using hL
  have hev := congrArg (Polynomial.eval 0) hpoly
  have hfx : Polynomial.eval 0 f = x := by simp [f]
  have hD₁f : Polynomial.eval 0 ((D.restrictScalars ℤ).mapCoeffsToPolynomial f) = D x := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_mapCoeffsToPolynomial,
      Polynomial.coeff_zero_eq_eval_zero, hfx]
    rfl
  dsimp only [D₁] at hev
  rw [Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_mul,
    eval_zero_iterate_mapCoeffsToPolynomial, eval_zero_iterate_mapCoeffsToPolynomial,
    Polynomial.eval_mul, Polynomial.eval_pow, hfx, hD₁f] at hev
  exact hev

/-- **Hochschild's identity** ([Kat72, (3.5.2.6)]): in prime characteristic `p`, for any
derivation `D : Derivation R A A` and any `x : A`,
`D^[p - 1] (x ^ (p - 1) * D x) - x ^ (p - 1) * D^[p] x = -(D x) ^ p`. -/
theorem hochschild_identity (p : ℕ) [Fact p.Prime] [CharP A p] (D : Derivation R A A) (x : A) :
    D^[p - 1] (x ^ (p - 1) * D x) - x ^ (p - 1) * D^[p] x = -(D x) ^ p :=
  hochschild_identity_via_loc p D x (Localization.Away (Polynomial.X + Polynomial.C x))

private theorem smul_iterate_pred_self_of_unit (p : ℕ) [Fact p.Prime] [CharP A p]
    (D : Derivation R A A) (u : Aˣ) :
    ((u : A) • D)^[p - 1] u = -(u : A) * D^[p - 1] ((u : A) ^ (p - 1)) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  let E : Derivation R A[X] A[X] :=
    D.mapCoeffsToPolynomial + (Polynomial.derivative' (R := A)).restrictScalars R
  have hEC : ∀ a : A, E (Polynomial.C a) = Polynomial.C (D a) := fun a ↦ by
    simp [E]
  have hEX : E Polynomial.X = 1 := by simp [E]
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
    rw [← iterate_mul_pow_char p E (p - 1) cu cu_inv]
    congr 1
    nth_rw 1 [← Nat.sub_add_cancel hp]
    rw [pow_succ, mul_assoc, mul_comm cu cu_inv, hcu_mul, mul_one]
  rw [hiter_mul] at hmul
  have hEC_iter : ∀ (k : ℕ) (a : A), E^[k] (Polynomial.C a) = Polynomial.C (D^[k] a) := fun k a ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hEC]
  have hEcu_iter : ∀ (k : ℕ) (a : A),
      (cu • E)^[k] (Polynomial.C a) = Polynomial.C (((u : A) • D)^[k] a) := fun k a ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        _root_.smul_apply, _root_.smul_apply, hEC, smul_eq_mul, smul_eq_mul, ← map_mul]
  have hC : Polynomial.C (((u : A) • D)^[p - 1] u) =
      Polynomial.C (-(u : A) * D^[p - 1] ((u : A) ^ (p - 1))) := by
    rw [← hEcu_iter, map_mul, map_neg, ← hEC_iter, map_pow]
    exact hmul
  exact Polynomial.C_injective hC

private theorem smul_iterate_pred_self_via_loc (p : ℕ) [Fact p.Prime] [CharP A p]
    (D : Derivation R A A) (g : A) (L : Type*) [CommRing L] [Algebra A[X] L]
    [IsLocalization (Submonoid.powers (Polynomial.X + Polynomial.C g)) L] :
    (g • D)^[p - 1] g = -g * D^[p - 1] (g ^ (p - 1)) := by
  let f : A[X] := Polynomial.X + Polynomial.C g
  have hmem : Submonoid.powers f ≤ nonZeroDivisors A[X] :=
    Submonoid.powers_le.mpr (Polynomial.Monic.mem_nonZeroDivisors (Polynomial.monic_X_add_C g))
  have hinj : Function.Injective (algebraMap A[X] L) := IsLocalization.injective L hmem
  have : CharP L p := charP_of_injective_algebraMap hinj p
  let D₁ : Derivation ℤ A[X] A[X] := (D.restrictScalars ℤ).mapCoeffsToPolynomial
  let D₂ : Derivation ℤ L L :=
    ((Algebra.linearMap A[X] L).compDer D₁).extendOfIsLocalization (T := L) (Submonoid.powers f)
  let u : Lˣ := (IsLocalization.Away.algebraMap_isUnit f).unit
  have hu : (u : L) = algebraMap A[X] L f := rfl
  have hL := smul_iterate_pred_self_of_unit p D₂ u
  rw [hu] at hL
  have hpoly : (f • D₁)^[p - 1] f = -f * D₁^[p - 1] (f ^ (p - 1)) := by
    apply hinj
    rw [← map_pow] at hL
    simpa only [D₂, map_neg, map_mul,
      smul_iterate_extendOfIsLocalization_algebraMap (Submonoid.powers f) D₁,
      iterate_extendOfIsLocalization_algebraMap (Submonoid.powers f) D₁] using hL
  have hev := congrArg (Polynomial.eval 0) hpoly
  have hfg : Polynomial.eval 0 f = g := by simp [f]
  dsimp only [D₁] at hev
  rw [Polynomial.eval_mul, Polynomial.eval_neg, eval_zero_smul_iterate_mapCoeffsToPolynomial,
    eval_zero_iterate_mapCoeffsToPolynomial, Polynomial.eval_pow, hfg] at hev
  exact hev

/-- **Deligne's scaling coefficient** ([Kat70, Proposition 5.3]): in prime characteristic `p`,
for any derivation `D : Derivation R A A` and `g : A`,
`(g • D)^[p - 1] g = -g * D^[p - 1] (g ^ (p - 1))`. -/
theorem smul_iterate_pred_self (p : ℕ) [Fact p.Prime] [CharP A p] (D : Derivation R A A) (g : A) :
    (g • D)^[p - 1] g = -g * D^[p - 1] (g ^ (p - 1)) :=
  smul_iterate_pred_self_via_loc p D g (Localization.Away (Polynomial.X + Polynomial.C g))

/-- Rewriting `Derivation.pPow_smul` with Deligne's coefficient ([Kat70, Proposition 5.3]):
`(g • D).pPow p = g ^ p • D.pPow p + (-(g * D^[p - 1] (g ^ (p - 1)))) • D`. -/
theorem pPow_smul_eq_sub (p : ℕ) [Fact p.Prime] [CharP A p] (D : Derivation R A A) (g : A) :
    (g • D).pPow p = g ^ p • D.pPow p + (-(g * D^[p - 1] (g ^ (p - 1)))) • D := by
  rw [pPow_smul, smul_iterate_pred_self, neg_mul]

end Derivation
