/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.RingTheory.Hilbert90.Profinite

/-!
# Local norms and trace-one descent from profinite tame actions

This file transfers profinite tame Hilbert 90 data along a semiconjugate ring homomorphism
`ev : O →+* K` (such as evaluation of integral finite adeles at a place fixed by a Galois
automorphism `τ`). It bridges `TauCeti.RingTheory.Hilbert90.Profinite` with both the pro-`p`
Iwahori Hilbert 90 (`TauCeti.RingTheory.Hilbert90.UpperUnitriangular`) and the pro-`p` Iwahori
double-coset matching theorem
(`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.DoubleCoset.Matching`).

## Main results

* `TauCeti.TameHilbert90.IsTameAtLevel.exists_sum_range_pow_apply_eq_one_of_semiconj`: tameness at
  level `0` produces a local element of `σ`-trace `1`.
* `TauCeti.TameHilbert90.IsTameAtLevel.exists_unit_map_prod_range_pow_eq_of_semiconj`: when `τ` is
  tame at level `a` on a profinite ring `O` and `1 + a` is a unit, there exists `z : Oˣ` with
  `a ∣ z - 1`, `a ∣ z⁻¹ - 1`, and `∏ i ∈ Finset.range p, (σ ^ i) (ev z) = 1 + ev a`.
* `TauCeti.TameHilbert90.IsTameAtLevel.exists_unit_dvd_sub_one_prod_range_pow_eq_of_semiconj` and
  `IsTameAtLevel.exists_unit_valuation_sub_one_le_prod_range_pow_eq_of_semiconj`: corollaries
  giving `y : Kˣ` with `∏ i ∈ Finset.range p, (σ ^ i) (y : K) = 1 + ev a`, congruent to `1` modulo
  `ev a` and satisfying the valuation bound `v (y - 1) ≤ v (ev a)` when `∀ o, v (ev o) ≤ 1`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/GaloisRep/BaseChange/IwahoriEigenforms.lean` (`New.exists_local_norm_eq` and the
trace-one step of `New.cocyclesSplit_comap_proIwahori`).
-/

public section

namespace TauCeti.TameHilbert90

open Finset

/-- Tameness at level `0` yields a local element of `σ`-trace `1` along any semiconjugate ring
homomorphism `ev : O →+* K`. -/
theorem IsTameAtLevel.exists_sum_range_pow_apply_eq_one_of_semiconj {O K : Type*} [CommRing O]
    [Semiring K] {τ : O →+* O} {p : ℕ} (h_tame : IsTameAtLevel τ p 0) {ev : O →+* K}
    {σ : K →+* K} (h : Function.Semiconj ev τ σ) :
    ∃ c : O, ∑ i ∈ range p, (σ ^ i) (ev c) = 1 := by
  obtain ⟨c, hc⟩ := h_tame.exists_dvd_sum_range_pow_sub_one
  have hc1 : ∑ i ∈ range p, (τ ^ i) c = 1 := sub_eq_zero.mp (zero_dvd_iff.mp hc)
  have hpow (i : ℕ) : ev ((τ ^ i) c) = (σ ^ i) (ev c) := by
    simpa only [RingHom.coe_pow] using (h.iterate_right i).eq c
  refine ⟨c, ?_⟩
  simpa only [map_sum, map_one, hpow] using congrArg ev hc1

/-- If `τ` is tame at level `a` on a profinite ring `O`, `1 + a` is a unit, and `ev : O →+* K`
semiconjugates `τ` to `σ`, then there is a unit `z : Oˣ` with `a ∣ z - 1`, `a ∣ z⁻¹ - 1`, and
`∏ i ∈ range p, (σ ^ i) (ev z) = 1 + ev a`. -/
theorem IsTameAtLevel.exists_unit_map_prod_range_pow_eq_of_semiconj {O K : Type*} [CommRing O]
    [IsProfiniteRing O] [CommSemiring K] {τ : O →+* O} {p : ℕ} {a : O}
    (h_tame : IsTameAtLevel τ p a) (hu : IsUnit (1 + a)) {ev : O →+* K} {σ : K →+* K}
    (h : Function.Semiconj ev τ σ) :
    ∃ z : Oˣ, a ∣ (z : O) - 1 ∧ a ∣ ((z⁻¹ : Oˣ) : O) - 1 ∧
      ∏ i ∈ range p, (σ ^ i) (ev z) = 1 + ev a := by
  have hfix : τ (hu.unit : O) = (hu.unit : O) := by
    simp only [IsUnit.unit_spec, map_add, map_one, h_tame.map_level]
  have hdvd : a ∣ (hu.unit : O) - 1 := by simp only [IsUnit.unit_spec, add_sub_cancel_left, dvd_rfl]
  obtain ⟨z, hz1, hzinv, hzprod⟩ := h_tame.exists_prod_range_pow_eq_of_isProfiniteRing hfix hdvd
  have hpow (i : ℕ) : ev ((τ ^ i) (z : O)) = (σ ^ i) (ev z) := by
    simpa only [RingHom.coe_pow] using (h.iterate_right i).eq (z : O)
  refine ⟨z, hz1, hzinv, ?_⟩
  simpa only [map_prod, hpow, IsUnit.unit_spec, map_add, map_one] using congrArg ev hzprod

/-- When `τ` is tame at level `a` on a profinite ring `O`, `1 + a` is a unit, and `ev : O →+* K`
semiconjugates `τ` to `σ`, `1 + ev a` is the `σ`-norm of a unit `y : Kˣ` with `ev a ∣ y - 1` and
`ev a ∣ y⁻¹ - 1`. -/
theorem IsTameAtLevel.exists_unit_dvd_sub_one_prod_range_pow_eq_of_semiconj {O K : Type*}
    [CommRing O] [IsProfiniteRing O] [CommRing K] {τ : O →+* O} {p : ℕ} {a : O}
    (h_tame : IsTameAtLevel τ p a) (hu : IsUnit (1 + a)) {ev : O →+* K} {σ : K →+* K}
    (h : Function.Semiconj ev τ σ) :
    ∃ y : Kˣ, ev a ∣ (y : K) - 1 ∧ ev a ∣ ((y⁻¹ : Kˣ) : K) - 1 ∧
      ∏ i ∈ range p, (σ ^ i) (y : K) = 1 + ev a := by
  obtain ⟨z, hz1, hzinv, hzprod⟩ :=
    h_tame.exists_unit_map_prod_range_pow_eq_of_semiconj hu h
  exact ⟨Units.map ev.toMonoidHom z, by simpa [map_sub, map_one] using map_dvd ev hz1,
    by simpa [map_sub, map_one] using map_dvd ev hzinv, hzprod⟩

/-- Valuation-bounded form: when `τ` is tame at level `a` on a profinite ring `O`, `1 + a` is a
unit, `ev : O →+* K` semiconjugates `τ` to `σ`, and `v : Valuation K Γ₀` satisfies `v (ev o) ≤ 1`
for all `o : O`, `1 + ev a` is the `σ`-norm of a unit `y : Kˣ` with `v (y - 1) ≤ v (ev a)` and
`v (y⁻¹ - 1) ≤ v (ev a)`. -/
theorem IsTameAtLevel.exists_unit_valuation_sub_one_le_prod_range_pow_eq_of_semiconj
    {O K Γ₀ : Type*} [CommRing O] [IsProfiniteRing O] [CommRing K]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation K Γ₀) {τ : O →+* O} {p : ℕ} {a : O}
    (h_tame : IsTameAtLevel τ p a) (hu : IsUnit (1 + a)) {ev : O →+* K}
    (hev : ∀ o : O, v (ev o) ≤ 1) {σ : K →+* K} (h : Function.Semiconj ev τ σ) :
    ∃ y : Kˣ, v ((y : K) - 1) ≤ v (ev a) ∧ v (((y⁻¹ : Kˣ) : K) - 1) ≤ v (ev a) ∧
      ∏ i ∈ range p, (σ ^ i) (y : K) = 1 + ev a := by
  obtain ⟨z, ⟨b, hb⟩, ⟨b', hb'⟩, hzprod⟩ :=
    h_tame.exists_unit_map_prod_range_pow_eq_of_semiconj hu h
  refine ⟨Units.map ev.toMonoidHom z, ?_, ?_, hzprod⟩
  · have hsub : ev (z : O) - 1 = ev a * ev b := by rw [← map_one ev, ← map_sub, hb, map_mul]
    simpa [hsub, map_mul] using mul_le_mul_right (hev b) (v (ev a))
  · have hsub : ev ((z⁻¹ : Oˣ) : O) - 1 = ev a * ev b' := by
      rw [← map_one ev, ← map_sub, hb', map_mul]
    simpa [hsub, map_mul] using mul_le_mul_right (hev b') (v (ev a))

end TauCeti.TameHilbert90
