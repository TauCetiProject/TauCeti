/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.RingTheory.Hilbert90.Profinite

/-!
# Local norms from profinite tame actions

This file transfers profinite tame Hilbert 90 norm surjectivity along a semiconjugate ring
homomorphism `ev : O →+* K` (such as evaluation of integral finite adeles at a place fixed by a
Galois automorphism `τ`). It bridges `TauCeti.RingTheory.Hilbert90.Profinite` with both the pro-`p`
Iwahori Hilbert 90 (`TauCeti.RingTheory.Hilbert90.UpperUnitriangular`) and the pro-`p` Iwahori
double-coset matching theorem
(`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.DoubleCoset.Matching`).

## Main results

* `TauCeti.TameHilbert90.IsTameAtLevel.exists_unit_map_prod_range_pow_eq_of_semiconj`: when `τ` is
  tame at level `a` on a profinite ring `O` and `x : Oˣ` is `τ`-fixed with `a ∣ x - 1`, there
  exists `z : Oˣ` with `a ∣ z - 1`, `a ∣ z⁻¹ - 1`, and
  `∏ i ∈ Finset.range p, (σ ^ i) (ev z) = ev x`.
* `TauCeti.TameHilbert90.IsTameAtLevel.exists_unit_dvd_sub_one_prod_range_pow_eq_of_semiconj` and
  `IsTameAtLevel.exists_unit_valuation_sub_one_le_prod_range_pow_eq_of_semiconj`: corollaries
  giving `y : Kˣ` with `∏ i ∈ Finset.range p, (σ ^ i) (y : K) = ev x`, congruent to `1` modulo
  `ev a` and satisfying the valuation bound `v (y - 1) ≤ v (ev a)` when `∀ o, v (ev o) ≤ 1`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/GaloisRep/BaseChange/IwahoriEigenforms.lean` (`New.exists_local_norm_eq`).
-/

public section

namespace TauCeti.TameHilbert90

open Finset

/-- If `τ` is tame at level `a` on a profinite ring `O`, `x : Oˣ` is `τ`-fixed with `a ∣ x - 1`,
and `ev : O →+* K` semiconjugates `τ` to `σ`, then there is a unit `z : Oˣ` with `a ∣ z - 1`,
`a ∣ z⁻¹ - 1`, and `∏ i ∈ range p, (σ ^ i) (ev z) = ev x`. -/
theorem IsTameAtLevel.exists_unit_map_prod_range_pow_eq_of_semiconj {O K : Type*} [CommRing O]
    [IsProfiniteRing O] [CommSemiring K] {τ : O →+* O} {p : ℕ} {a : O}
    (h_tame : IsTameAtLevel τ p a) {x : Oˣ} (hτx : τ (x : O) = (x : O)) (hx : a ∣ (x : O) - 1)
    {ev : O →+* K} {σ : K →+* K} (h : Function.Semiconj ev τ σ) :
    ∃ z : Oˣ, a ∣ (z : O) - 1 ∧ a ∣ ((z⁻¹ : Oˣ) : O) - 1 ∧
      ∏ i ∈ range p, (σ ^ i) (ev z) = ev x := by
  obtain ⟨z, hz1, hzinv, hzprod⟩ := h_tame.exists_prod_range_pow_eq_of_isProfiniteRing hτx hx
  have hpow (i : ℕ) : ev ((τ ^ i) (z : O)) = (σ ^ i) (ev z) := by
    simpa only [RingHom.coe_pow] using (h.iterate_right i).eq (z : O)
  refine ⟨z, hz1, hzinv, ?_⟩
  simpa only [map_prod, hpow] using congrArg ev hzprod

/-- When `τ` is tame at level `a` on a profinite ring `O`, `x : Oˣ` is `τ`-fixed with `a ∣ x - 1`,
and `ev : O →+* K` semiconjugates `τ` to `σ`, `ev x` is the `σ`-norm of a unit `y : Kˣ` with
`ev a ∣ y - 1` and `ev a ∣ y⁻¹ - 1`. -/
theorem IsTameAtLevel.exists_unit_dvd_sub_one_prod_range_pow_eq_of_semiconj {O K : Type*}
    [CommRing O] [IsProfiniteRing O] [CommRing K] {τ : O →+* O} {p : ℕ} {a : O}
    (h_tame : IsTameAtLevel τ p a) {x : Oˣ} (hτx : τ (x : O) = (x : O)) (hx : a ∣ (x : O) - 1)
    {ev : O →+* K} {σ : K →+* K} (h : Function.Semiconj ev τ σ) :
    ∃ y : Kˣ, ev a ∣ (y : K) - 1 ∧ ev a ∣ ((y⁻¹ : Kˣ) : K) - 1 ∧
      ∏ i ∈ range p, (σ ^ i) (y : K) = ev x := by
  obtain ⟨z, hz1, hzinv, hzprod⟩ :=
    h_tame.exists_unit_map_prod_range_pow_eq_of_semiconj hτx hx h
  have hcoe (w : Oˣ) : ((Units.map ev.toMonoidHom w : Kˣ) : K) = ev w := by
    rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  refine ⟨Units.map ev.toMonoidHom z, ?_, ?_, ?_⟩
  · rw [hcoe, ← map_one ev, ← map_sub]
    exact map_dvd ev hz1
  · rw [← map_inv, hcoe, ← map_one ev, ← map_sub]
    exact map_dvd ev hzinv
  · simpa only [hcoe] using hzprod

/-- Valuation-bounded form: when `τ` is tame at level `a` on a profinite ring `O`, `x : Oˣ` is
`τ`-fixed with `a ∣ x - 1`, `ev : O →+* K` semiconjugates `τ` to `σ`, and `v : Valuation K Γ₀`
satisfies `v (ev o) ≤ 1` for all `o : O`, `ev x` is the `σ`-norm of a unit `y : Kˣ` with
`v (y - 1) ≤ v (ev a)` and `v (y⁻¹ - 1) ≤ v (ev a)`. -/
theorem IsTameAtLevel.exists_unit_valuation_sub_one_le_prod_range_pow_eq_of_semiconj
    {O K Γ₀ : Type*} [CommRing O] [IsProfiniteRing O] [CommRing K]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation K Γ₀) {τ : O →+* O} {p : ℕ} {a : O}
    (h_tame : IsTameAtLevel τ p a) {x : Oˣ} (hτx : τ (x : O) = (x : O)) (hx : a ∣ (x : O) - 1)
    {ev : O →+* K} (hev : ∀ o : O, v (ev o) ≤ 1) {σ : K →+* K} (h : Function.Semiconj ev τ σ) :
    ∃ y : Kˣ, v ((y : K) - 1) ≤ v (ev a) ∧ v (((y⁻¹ : Kˣ) : K) - 1) ≤ v (ev a) ∧
      ∏ i ∈ range p, (σ ^ i) (y : K) = ev x := by
  obtain ⟨z, hz1, hzinv, hzprod⟩ :=
    h_tame.exists_unit_map_prod_range_pow_eq_of_semiconj hτx hx h
  have hcoe (w : Oˣ) : ((Units.map ev.toMonoidHom w : Kˣ) : K) = ev w := by
    rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  have hbound (w : Oˣ) (hw : a ∣ (w : O) - 1) : v (ev (w : O) - 1) ≤ v (ev a) := by
    obtain ⟨b, hb⟩ := hw
    have hsub : ev (w : O) - 1 = ev a * ev b := by rw [← map_one ev, ← map_sub, hb, map_mul]
    rw [hsub, map_mul]
    simpa only [mul_one] using mul_le_mul_right (hev b) (v (ev a))
  refine ⟨Units.map ev.toMonoidHom z, ?_, ?_, ?_⟩
  · rw [hcoe]
    exact hbound z hz1
  · rw [← map_inv, hcoe]
    exact hbound z⁻¹ hzinv
  · simpa only [hcoe] using hzprod

end TauCeti.TameHilbert90
