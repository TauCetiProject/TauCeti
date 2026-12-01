/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Cartier
import Mathlib.Data.Nat.ModEq
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Cartier components after substitution in a congruence coordinate

For `T = X * V(X^q)`, substituting `T` into a series before taking its Cartier component
amounts to substituting `X * V^q` into the component and multiplying by `V^r`. In the
original variable this lets us project a rescaling congruence and separate the leading
term `T^r` from a tail divisible by `T^(r+q)` in the same coordinate ring.

The projected rescaling identity is the formal-series calculation in
`New.CMLattice.exists_smul_negLogThetaPart_sub_rescale_eq` in
`grh/src/New/Derivatives/FormalGroup/Exponent.lean` of [lsernau/grh-lean][reference].

[reference]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace PowerSeries

/-- A coefficient map commutes with extracting a Cartier component. -/
@[simp] theorem cartier_map {A R : Type*} [Semiring A] [Semiring R]
    (f : A →+* R) (q r : ℕ) (F : A⟦X⟧) :
    cartier R q r (map f F) = map f (cartier A q r F) := by
  ext n
  simp [coeff_cartier]

variable {A R : Type*} [CommRing R] {q r : ℕ}

/-- Extracting a shifted expanded series gives the original series in the matching residue
class, and zero in every other class. -/
theorem cartier_X_pow_mul_expand {i : ℕ} (hr : r < q) (hi : i < q) (H : R⟦X⟧) :
    cartier R q r (X ^ i * expand q (by omega) H) = if r = i then H else 0 := by
  classical
  have hq : q ≠ 0 := by omega
  by_cases h : r = i
  · subst i
    simp only [ite_true]
    ext n
    rw [coeff_cartier, coeff_X_pow_mul, coeff_expand_mul]
  · simp only [ite_eq_right h]
    ext n
    rw [coeff_cartier, map_zero, coeff_X_pow_mul']
    split_ifs with hn
    · apply coeff_expand_of_not_dvd q hq
      intro hd
      have hm := Nat.modEq_of_dvd' hn hd
      rw [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hr] at hm
      exact h hm.symm
    · rfl

/-- Substituting `X * V(X^q)` into a shifted expanded series preserves its shift, while
composing its unexpanded factor with `X * V^q` and multiplying it by `V^i`. -/
theorem subst_X_pow_mul_expand (hq : q ≠ 0) (i : ℕ) (H V : R⟦X⟧) :
    (X ^ i * expand q hq H).subst (X * expand q hq V) =
      X ^ i * expand q hq (V ^ i * H.subst (X * V ^ q)) := by
  let T : R⟦X⟧ := X * expand q hq V
  let U : R⟦X⟧ := X * V ^ q
  have hT : HasSubst T := .of_constantCoeff_zero' (by simp [T])
  have hU : HasSubst U := .of_constantCoeff_zero' (by simp [U])
  have hpow : T ^ q = expand q hq U := by simp [T, U, mul_pow]
  have hcomp : (expand q hq H).subst T = expand q hq (H.subst U) := by
    rw [subst_expand q hq hT, hpow]
    exact (expand_subst q hq hU H).symm
  rw [subst_mul hT, subst_pow hT, subst_X hT, hcomp]
  simp [T, U, mul_pow, mul_assoc]

/-- Compressing degrees in the residue class `r` after substituting `X * V(X^q)` gives
`V^r` times the `r`-th Cartier component composed with `X * V^q`. -/
theorem cartier_subst_X_mul_expand (hr : r < q) (F V : R⟦X⟧) :
    cartier R q r (F.subst (X * expand q (by omega) V)) =
      V ^ r * (cartier R q r F).subst (X * V ^ q) := by
  classical
  have hq : q ≠ 0 := by omega
  let T : R⟦X⟧ := X * expand q hq V
  have hT : HasSubst T := .of_constantCoeff_zero' (by simp [T])
  have hcomp (i : ℕ) := subst_X_pow_mul_expand hq i (cartier R q i F) V
  calc
    cartier R q r (F.subst T) =
        ∑ i ∈ Finset.range q, cartier R q r ((X ^ i * expand q hq (cartier R q i F)).subst T) := by
      conv_lhs => rw [sum_X_pow_mul_expand_cartier q hq F]
      rw [← coe_substAlgHom hT, map_sum, map_sum]
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr)]
      · rw [hcomp, cartier_X_pow_mul_expand hr hr, ite_eq_left rfl]
      · intro i hi hir
        rw [hcomp, cartier_X_pow_mul_expand hr (Finset.mem_range.mp hi), ite_eq_right (Ne.symm hir)]

/-- Project a rescaling congruence to degrees `r` modulo `q`. If the original difference is
`c * G(T)` with `G` over a coefficient ring `A`, the projected difference is a scalar multiple
of `T^r` plus a tail of order at least `r + q` **in the same coordinate over `A`**. -/
theorem smul_X_pow_mul_expand_cartier_sub_rescale_eq [CommRing A] (f : A →+* R)
    (hr : r < q) (V F : R⟦X⟧) {a b c : R} {G : A⟦X⟧}
    (hF : a • F - rescale b F = c • (map f G).subst (X * expand q (by omega) V)) :
    let T : R⟦X⟧ := X * expand q (by omega) V
    let Fᵣ : R⟦X⟧ := X ^ r * expand q (by omega) (cartier R q r F)
    ∃ H : A⟦X⟧, a • Fᵣ - rescale b Fᵣ =
      c • (f (coeff r G) • T ^ r + T ^ (r + q) * (map f H).subst T) := by
  dsimp only
  have hq : q ≠ 0 := by omega
  have hT : HasSubst (X * expand q hq V) := .of_constantCoeff_zero' (by simp)
  let D := cartier A q r G
  let E := mk fun n ↦ coeff (n + 1) D
  have hD : cartier A q r G = X * E + C (coeff r G) :=
    D.eq_X_mul_shift_add_const.trans (by rw [constantCoeff_cartier])
  refine ⟨expand q hq E, ?_⟩
  have h := congrArg (fun P ↦ X ^ r * expand q hq (cartier R q r P)) hF
  simp only [map_sub, map_smul, mul_sub, mul_smul_comm, cartier_rescale] at h
  rw [cartier_subst_X_mul_expand hr, ← subst_X_pow_mul_expand, cartier_map] at h
  have hsplit : X ^ r * expand q hq (map f (cartier A q r G)) =
      f (coeff r G) • X ^ r + X ^ (r + q) * map f (expand q hq E) := by
    rw [hD]
    simp only [map_add, map_mul, map_X, map_C, expand_X, expand_C, mul_add, pow_add,
      map_expand, smul_eq_C_mul]
    ac_rfl
  rw [hsplit] at h
  have hconst : (C (f (coeff r G))).subst (X * expand q hq V) = C (f (coeff r G)) := subst_C _
  simpa only [subst_add hT, subst_mul hT, subst_pow hT, subst_X hT, smul_eq_C_mul, hconst,
    map_mul, map_pow, rescale_expand, rescale_X, mul_pow, mul_assoc] using h

end PowerSeries
