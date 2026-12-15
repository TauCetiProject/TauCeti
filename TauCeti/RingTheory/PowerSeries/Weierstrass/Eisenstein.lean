/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation

import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Eisenstein polynomials from Weierstrass preparation

Let `g = f * h` be a Weierstrass factorization of a power series `g` over a commutative ring `R`
at an ideal `I`: `f` is a distinguished polynomial (monic, with all lower coefficients in `I`)
and `h` is a unit. Since `g(0) = f(0) h(0)` with `h(0)` a unit, `f(0) ∉ I ^ 2` as soon as
`g(0) ∉ I ^ 2`, and then `f` is Eisenstein at `I`.

Over a local ring `R` complete for its maximal ideal `𝔪`, this applies to `X ^ e u(X) + a` with
`u(X)` a unit and `a ∈ 𝔪 \ 𝔪 ^ 2`: its reduction modulo `𝔪` is `X ^ e` times a unit, so
Weierstrass preparation writes it as a monic Eisenstein polynomial of degree `e` times a unit.
Over a discrete valuation ring and for `e ≥ 1` this is the converse of
`Polynomial.IsEisensteinAt.exists_unitSeries_X_pow_mul_add_C_eq`.

## Main results

* `PowerSeries.IsWeierstrassFactorizationAt.isEisensteinAt`: the polynomial of a Weierstrass
  factorization of `g` at `I` is Eisenstein at `I` when `g(0) ∉ I ^ 2`.
* `PowerSeries.exists_isEisensteinAt_X_pow_mul_add_C_eq`: over a complete local ring, for a unit
  `u(X)` and `a ∈ 𝔪 \ 𝔪 ^ 2`, `X ^ e u(X) + a = P(X) U(X)` with `P` monic, Eisenstein at `𝔪`
  and of degree `e`, and `U` a unit.

## References

* L. Washington, *Introduction to Cyclotomic Fields*, second edition, GTM 83, §7.1,
  Theorem 7.3 (Weierstrass preparation).
-/

public section

open Polynomial IsLocalRing

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- The polynomial `f` of a Weierstrass factorization `g = f * h` at an ideal `I` is Eisenstein
at `I` when the constant coefficient of `g` is not in `I ^ 2` (which forces `I ≠ ⊤`). -/
theorem IsWeierstrassFactorizationAt.isEisensteinAt {g h : R⟦X⟧} {f : R[X]} {I : Ideal R}
    (H : g.IsWeierstrassFactorizationAt f h I) (hg : constantCoeff g ∉ I ^ 2) :
    f.IsEisensteinAt I := by
  have hI : I ≠ ⊤ := by
    rintro rfl
    exact hg (by simp [Ideal.top_pow])
  refine H.isDistinguishedAt.monic.isEisensteinAt_of_mem_of_notMem hI H.isDistinguishedAt.mem
    fun hf ↦ hg ?_
  rw [H.eq_mul, map_mul, ← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
  exact Ideal.mul_mem_right _ _ hf

/-- **Weierstrass preparation of `X ^ e u(X) + a`.** Over a local ring complete for its maximal
ideal `𝔪`, let `u(X)` be a unit power series, `e ∈ ℕ` and `a ∈ 𝔪 \ 𝔪 ^ 2`. Then
`X ^ e u(X) + a = P(X) U(X)` with `P` monic, Eisenstein at `𝔪` and of degree `e`, and `U` a unit.
For `e = 0` the series is a unit and `P = 1`. -/
theorem exists_isEisensteinAt_X_pow_mul_add_C_eq [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (e : ℕ) (u : R⟦X⟧ˣ) {a : R}
    (ha : a ∈ maximalIdeal R) (ha2 : a ∉ maximalIdeal R ^ 2) :
    ∃ (P : R[X]) (U : R⟦X⟧ˣ), P.Monic ∧ P.IsEisensteinAt (maximalIdeal R) ∧
      P.natDegree = e ∧ X ^ e * (u : R⟦X⟧) + C a = (P : R⟦X⟧) * (U : R⟦X⟧) := by
  have hu : IsUnit ((u : R⟦X⟧).map (residue R)) := u.isUnit.map _
  have hmap : (X ^ e * (u : R⟦X⟧) + C a).map (residue R) =
      X ^ e * (u : R⟦X⟧).map (residue R) := by
    simp [(residue_eq_zero_iff a).mpr ha]
  have hne : (X ^ e * (u : R⟦X⟧) + C a).map (residue R) ≠ 0 :=
    hmap ▸ mul_ne_zero (pow_ne_zero _ X_ne_zero) hu.ne_zero
  obtain ⟨P, U, H⟩ := exists_isWeierstrassFactorization hne
  -- The constant coefficient is `a` for `e ≠ 0`, and the unit `u(0) + a` for `e = 0`.
  have hconst : constantCoeff (X ^ e * (u : R⟦X⟧) + C a) ∉ maximalIdeal R ^ 2 := by
    rcases eq_or_ne e 0 with rfl | he
    · refine fun h2 ↦ notMem_maximalIdeal.mpr (u.isUnit.map constantCoeff) ?_
      have h1 := sub_mem (Ideal.pow_le_self two_ne_zero h2) ha
      simpa using h1
    · simpa [zero_pow he] using ha2
  refine ⟨P, H.isUnit.unit, H.isDistinguishedAt.monic, H.isEisensteinAt hconst, ?_, H.eq_mul⟩
  rw [H.natDegree_eq_toNat_order_map, hmap, order_mul, order_X_pow, order_zero_of_isUnit hu,
    add_zero, ENat.toNat_natCast]

end PowerSeries
