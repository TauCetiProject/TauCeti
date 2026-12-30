/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.DifferentialRing
public import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The logarithmic derivative of units

For a derivation `D : A → M` of a commutative algebra into an `A`-module, the logarithmic
derivative `u ↦ u⁻¹ • D u` of a unit is additive in `u`: the Leibniz rule says exactly that
`(u v)⁻¹ • D (u v) = u⁻¹ • D u + v⁻¹ • D v`. This file packages it as an additive map
`Derivation.logDeriv D : Additive Aˣ →+ M` out of the multiplicative group of units. Applied to the
universal derivation into the Kähler differentials it is `u ↦ du / u`, the differential `dlog u`
of algebraic geometry.

If two units satisfy `a + b = 1` then `D b = -D a`, so their logarithmic derivatives are
proportional: `logDeriv b = -(b⁻¹ a) • logDeriv a`. In an exterior algebra this makes the product
`dlog a ∧ dlog b` vanish, which is the Steinberg relation for the differential symbol of Milnor
K-theory.

Over a differential field, the equation `f′ + a f = 0` has a nonzero solution exactly when
`a` is the logarithmic derivative of a unit. A solution of this linear equation, multiplied by a
constant of square zero, solves the Riccati equation `f′ + a f + f² = 0`.

## Main definitions

* `Derivation.logDeriv D`: the additive map `u ↦ u⁻¹ • D u` on the units of `A`.

## Main results

* `Derivation.logDeriv_apply`: the value `u⁻¹ • D u`.
* `Derivation.val_smul_logDeriv`: `u • logDeriv u = D u`.
* `Derivation.logDeriv_eq_zero_iff`: `logDeriv u = 0` exactly when `D u = 0`.
* `Derivation.logDeriv_map`: the logarithmic derivative along a homomorphism of rings that satisfies
  a chain rule.
* `Derivation.logDeriv_of_add_eq_one`: `logDeriv b = -(b⁻¹ a) • logDeriv a` when `a + b = 1`.
* `Derivation.map_logDeriv_comm`: if `D₁ (D₂ u) = D₂ (D₁ u)` for a unit `u`, the same holds for
  the logarithmic derivatives, `D₁ (u⁻¹ D₂ u) = D₂ (u⁻¹ D₁ u)`.
* `Derivation.exists_apply_eq_logDeriv`: if a natural number `n` is nilpotent in `A` and `u ≡ 1`
  modulo `n`, then `logDeriv u` is a value of `D`.
* `Derivation.riccati_mul_of_sq_eq_zero`: a solution of `f′ + a f = 0`, multiplied by a constant of
  square zero, solves the Riccati equation `f′ + a f + f² = 0`.
* `TauCeti.exists_ne_zero_deriv_add_mul_eq_zero_iff`: the rank-one equation `f′ + a f = 0` has
  a nonzero solution exactly when `a` is a logarithmic derivative.
-/

public section

namespace Derivation

section CommSemiring

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid M]
  [Module A M] [Module R M] (D : Derivation R A M)

/-- The **logarithmic derivative** `u ↦ u⁻¹ • D u` of a derivation, as an additive map out of the
multiplicative group of units. -/
noncomputable def logDeriv : Additive Aˣ →+ M where
  toFun u := (↑u.toMul⁻¹ : A) • D u.toMul
  map_zero' := by simp
  map_add' u v := by simp [smul_smul, mul_right_comm _ (↑u.toMul⁻¹ : A), add_comm]

@[simp]
theorem logDeriv_apply (u : Aˣ) : D.logDeriv (.ofMul u) = (↑u⁻¹ : A) • D u :=
  (rfl)

/-- Multiplying the logarithmic derivative of `u` by `u` recovers `D u`. -/
theorem val_smul_logDeriv (u : Aˣ) : (u : A) • D.logDeriv (.ofMul u) = D u := by
  simp [smul_smul]

/-- The logarithmic derivative of a unit `u` vanishes exactly when `D u` does. -/
theorem logDeriv_eq_zero_iff (u : Aˣ) : D.logDeriv (.ofMul u) = 0 ↔ D u = 0 := by
  rw [logDeriv_apply, ← Units.smul_def, smul_eq_zero_iff_eq]

/-- **The chain rule for the logarithmic derivative.** Let `σ : A →+* B` be a homomorphism of rings
and `T` a `σ`-semilinear map with `D' (σ u) = T (D u)`. Then `T` carries the logarithmic derivative
of `u` to that of `σ u`. For a homomorphism of differential rings `T` is `σ`, and for the
substitution of a function `g` it is `b ↦ g' σ(b)`. -/
theorem logDeriv_map {R' B N : Type*} [CommSemiring R'] [CommSemiring B] [Algebra R' B]
    [AddCommMonoid N] [Module B N] [Module R' N] (D' : Derivation R' B N) {σ : A →+* B}
    {T : M →ₛₗ[σ] N} {u : Aˣ} (h : D' (σ u) = T (D u)) :
    D'.logDeriv (.ofMul (Units.map (σ : A →* B) u)) = T (D.logDeriv (.ofMul u)) := by
  rw [logDeriv_apply, logDeriv_apply, map_smulₛₗ, ← map_inv, Units.coe_map, Units.coe_map,
    MonoidHom.coe_ofClass, h]

/-- **The linearized Riccati equation.** Let `s` solve the linear equation `D s + c s = 0`, and let
`e` be a constant with `e² = 0`. Then `e s` solves the Riccati equation `D f + c f + f² = 0`. -/
theorem riccati_mul_of_sq_eq_zero (D : Derivation R A A) {c e s : A} (he : e ^ 2 = 0)
    (hD : D e = 0) (hs : D s + c * s = 0) : D (e * s) + c * (e * s) + (e * s) ^ 2 = 0 := by
  calc D (e * s) + c * (e * s) + (e * s) ^ 2 = e * (D s + c * s) + e ^ 2 * s ^ 2 := by
        rw [leibniz, hD, smul_zero, smul_eq_mul]
        ring
    _ = 0 := by simp [he, hs]

end CommSemiring

section CommRing

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M]
  [Module A M] [Module R M] (D : Derivation R A M)

/-- If `a + b = 1`, the logarithmic derivatives of `a` and `b` are proportional:
`logDeriv b = -(b⁻¹ a) • logDeriv a`, since `D b = -D a`. -/
theorem logDeriv_of_add_eq_one {a b : Aˣ} (h : (a : A) + b = 1) :
    D.logDeriv (.ofMul b) = -((↑b⁻¹ : A) * a) • D.logDeriv (.ofMul a) := by
  have hb : (b : A) = 1 - a := eq_sub_of_add_eq' h
  simp [smul_smul, mul_assoc, hb, D.map_sub, D.map_one_eq_zero]

/-- If two derivations of `A` commute on a unit `u`, then the derivative along each of the
logarithmic derivative of `u` along the other is the same: `D₁ (u⁻¹ D₂ u) = D₂ (u⁻¹ D₁ u)`. -/
theorem map_logDeriv_comm (D₁ D₂ : Derivation R A A) {u : Aˣ} (h : D₁ (D₂ u) = D₂ (D₁ u)) :
    D₁ (D₂.logDeriv (.ofMul u)) = D₂ (D₁.logDeriv (.ofMul u)) := by
  simp only [logDeriv_apply, smul_eq_mul, leibniz, leibniz_of_mul_eq_one _ u.inv_mul, h]
  ring

/-- For a natural number `n`, the numerator of `n ^ (i + 1) / (i + 1)` can be divided by the
denominator modulo every power of `n`. -/
private theorem exists_natCast_mul_eq_pow_add (n N i : ℕ) :
    ∃ c b : ℤ, ((i + 1 : ℕ) : ℤ) * c = (n : ℤ) ^ (i + 1) + n ^ N * b := by
  have hdvd : (i + 1).gcd (n ^ N) ∣ n ^ (i + 1) := by
    refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun q k hq hk ↦ ?_
    rcases k.eq_zero_or_pos with rfl | hk0
    · simp
    have hqn : q ∣ n := hq.dvd_of_dvd_pow
      ((dvd_pow_self q hk0.ne').trans (hk.trans (Nat.gcd_dvd_right _ _)))
    have hki : k ≤ i + 1 := (Nat.lt_pow_self hq.one_lt).le.trans
      (Nat.le_of_dvd i.succ_pos (hk.trans (Nat.gcd_dvd_left _ _)))
    exact (pow_dvd_pow q hki).trans (pow_dvd_pow_of_dvd hqn _)
  obtain ⟨m, hm⟩ := hdvd
  refine ⟨Nat.gcdA (i + 1) (n ^ N) * m, -(Nat.gcdB (i + 1) (n ^ N) * m), ?_⟩
  have hbez := Nat.gcd_eq_gcd_ab (i + 1) (n ^ N)
  have hm' : (n : ℤ) ^ (i + 1) = ((i + 1).gcd (n ^ N) : ℤ) * m := mod_cast hm
  rw [hm', hbez]
  push_cast
  ring

/-- **The logarithm of a unit congruent to `1` modulo a nilpotent integer.** Let `n` be a natural
number that is nilpotent in `A`. For a unit `u ≡ 1` modulo `n`, the logarithmic derivative of `u` is
a value of the derivation `D`, namely the value at the logarithm
`∑_{i ≥ 1} (-1) ^ (i - 1) n ^ i a ^ i / i` of `u = 1 + n a`. -/
theorem exists_apply_eq_logDeriv {n : ℕ} (hn : IsNilpotent (n : A)) {u : Aˣ}
    (hu : (n : A) ∣ u - 1) : ∃ y, D y = D.logDeriv (.ofMul u) := by
  obtain ⟨N, hN⟩ := hn
  obtain ⟨a, ha⟩ := hu
  choose c b hc using exists_natCast_mul_eq_pow_add n N
  have hc' (i : ℕ) : ((i + 1 : ℕ) : A) * c i = (n : A) ^ (i + 1) := by
    have := congrArg (Int.cast (R := A)) (hc i)
    push_cast at this ⊢
    rw [this, hN, zero_mul, add_zero]
  have hinv : (↑u⁻¹ : A) = ∑ i ∈ Finset.range N, (-(n * a)) ^ i := by
    have hgeom := geom_sum_mul_neg (-((n : A) * a)) N
    rw [neg_pow, mul_pow, hN, zero_mul, mul_zero, sub_zero, sub_neg_eq_add,
      ← sub_eq_iff_eq_add'.mp ha] at hgeom
    exact (Units.eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans hgeom)).symm
  refine ⟨∑ i ∈ Finset.range N, (-1) ^ i * c i * a ^ (i + 1), ?_⟩
  rw [logDeriv_apply, hinv, Finset.sum_smul, map_sum, sub_eq_iff_eq_add.mp ha]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : D ((-1) ^ i * (c i : A)) = 0 := by
    have : ((-1) ^ i * (c i : A)) = (((-1) ^ i * c i : ℤ) : A) := by push_cast; rfl
    rw [this, D.map_intCast]
  have hi := hc' i
  rw [leibniz, h1, smul_zero, add_zero, leibniz_pow, map_add, D.map_one_eq_zero,
    add_zero, leibniz, D.map_natCast, smul_zero, add_zero, Nat.add_sub_cancel,
    ← Nat.cast_smul_eq_nsmul A, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [neg_pow ((n : A) * a), mul_pow]
  linear_combination (-1) ^ i * a ^ i * hi

end CommRing

end Derivation

namespace TauCeti

open scoped Differential

/-- **Rank one**: over a field, the equation `f′ + a f = 0` has a nonzero solution exactly when
`a` is the logarithmic derivative `u′ / u` of a unit `u`; then `f = u⁻¹` is a solution. -/
theorem exists_ne_zero_deriv_add_mul_eq_zero_iff {F : Type*} [Field F] [Differential F]
    (a : F) : (∃ f : F, f ≠ 0 ∧ f′ + a * f = 0) ↔
      ∃ u : Fˣ, (Differential.deriv : Derivation ℤ F F).logDeriv (.ofMul u) = a := by
  constructor
  · rintro ⟨f, hf, hfa⟩
    refine ⟨(Units.mk0 f hf)⁻¹, ?_⟩
    have hf' : f′ = -(a * f) := eq_neg_of_add_eq_zero_left hfa
    simp only [ofMul_inv, map_neg, Derivation.logDeriv_apply, Units.val_inv_eq_inv_val,
      Units.val_mk0, hf', smul_eq_mul, mul_neg, neg_neg]
    field_simp
  · rintro ⟨u, rfl⟩
    refine ⟨(u⁻¹ : Fˣ), Units.ne_zero _, ?_⟩
    simp only [Units.val_inv_eq_inv_val, Derivation.leibniz_inv, inv_pow, smul_eq_mul, neg_mul,
      Derivation.logDeriv_apply]
    field_simp
    ring

end TauCeti
