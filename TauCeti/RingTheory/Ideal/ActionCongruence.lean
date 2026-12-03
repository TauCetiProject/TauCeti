/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import TauCeti.RingTheory.Ideal.FixedPoint

import Mathlib.Algebra.Ring.GeomSum

/-!
# Action and endomorphism congruences across denominators

Congruence transfer principles for ring endomorphisms and monoid actions (`MulSemiringAction`)
across bounded denominators and unit-scaled modular decompositions:

* `TauCeti.sq_smul_map_sub_eq`: exact identity
  `E ^ 2 • (ψ x - x) = v • (E • (ψ s - s) - (φ E - E) • s)` when `E = φ E * v` and `E • x = s`.
* `TauCeti.sq_smul_map_sub_mem`, `TauCeti.pow_two_mul_smul_map_sub_mem`,
  `TauCeti.pow_two_mul_smul_map_sub_mem_span_singleton`: transfer of submodule, ideal, and
  principal-span congruences from `E` and `E ^ m • x` to `E ^ (2 * m) • (ψ x - x)`.
* `TauCeti.map_sub_mem_of_unit_mul_sub_mem`, `TauCeti.dvd_map_sub_of_unit_mul_eq_add`: descent of
  `φ y - y ∈ I` and `z ∣ φ y - y` across a `φ`-fixed unit `u` with `u * y - w ∈ I`.
* `TauCeti.pow_two_mul_smul_sub_mem`, `TauCeti.pow_two_mul_smul_sub_mem_fixedPointIdeal`,
  `TauCeti.pow_two_mul_smul_sub_mem_span_singleton`, `TauCeti.dvd_smul_sub_of_unit_mul_eq_add`:
  `MulSemiringAction` specializations.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/PadicHodge/Kisin/FrameTheorem.lean`
(`New.Lift.KummerChart.JumpLattice.pow_smul_gal_sub_mem_span_of_dvd`) and
`src/Lib/PadicHodge/Kisin/Bicommutant.lean` (`New.Lift.Chart.z_dvd_sub`).
-/

public section

namespace TauCeti

section Semilinear

variable {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]

/-- Exact displacement identity for a `φ`-semilinear endomorphism `ψ : M →ₛₗ[φ] M` on an element
`x : M` with bounded denominator `E • x = s` when `E = φ E * v`. -/
theorem sq_smul_map_sub_eq {φ : B →+* B} (ψ : M →ₛₗ[φ] M) {E v : B} {x s : M}
    (hv : E = φ E * v) (hx : E • x = s) :
    E ^ 2 • (ψ x - x) = v • (E • (ψ s - s) - (φ E - E) • s) := by
  have h1 : E ^ 2 • ψ x = v • (E • ψ s) := by
    have hE2 : E ^ 2 = v * E * φ E := by rw [sq, mul_comm v E, mul_assoc, mul_comm v (φ E), ← hv]
    rw [hE2, mul_smul, mul_smul, ← ψ.map_smulₛₗ, hx]
  have h2 : E ^ 2 • x = v • (φ E • s) := by
    rw [sq, mul_smul, hx, ← mul_smul, mul_comm v (φ E), ← hv]
  rw [smul_sub, h1, h2, ← smul_sub, smul_sub E, sub_smul, sub_sub_sub_cancel_right]

/-- If `ψ : M →ₛₗ[φ] M` is `φ`-semilinear, `φ E ∣ E`, `E • x = s`, and both `ψ s - s` and
`(φ E - E) • s` lie in a `B`-submodule `P`, then `E ^ 2 • (ψ x - x) ∈ P`. -/
theorem sq_smul_map_sub_mem {φ : B →+* B} (ψ : M →ₛₗ[φ] M) {P : Submodule B M} {E : B} {x s : M}
    (hE : φ E ∣ E) (hx : E • x = s) (hs : ψ s - s ∈ P) (hEs : (φ E - E) • s ∈ P) :
    E ^ 2 • (ψ x - x) ∈ P := by
  obtain ⟨v, hv⟩ := hE
  rw [sq_smul_map_sub_eq ψ hv hx]
  exact P.smul_mem v (P.sub_mem (P.smul_mem E hs) hEs)

/-- Power-denominator ideal congruence transfer: if `φ E ∣ E`, `φ E - E ∈ I`, `E ^ m • x = s`, and
`ψ s - s ∈ I • ⊤`, then `E ^ (2 * m) • (ψ x - x) ∈ I • ⊤`. -/
theorem pow_two_mul_smul_map_sub_mem {φ : B →+* B} (ψ : M →ₛₗ[φ] M) {I : Ideal B} {E : B}
    {m : ℕ} {x s : M} (hE : φ E ∣ E) (hEI : φ E - E ∈ I) (hx : E ^ m • x = s)
    (hs : ψ s - s ∈ I • (⊤ : Submodule B M)) :
    E ^ (2 * m) • (ψ x - x) ∈ I • (⊤ : Submodule B M) := by
  have hEm : φ (E ^ m) ∣ E ^ m := map_pow φ E m ▸ pow_dvd_pow_of_dvd hE m
  have hEIm : φ (E ^ m) - E ^ m ∈ I :=
    map_pow φ E m ▸ Ideal.mem_of_dvd I (sub_dvd_pow_sub_pow (φ E) E m) hEI
  rw [mul_comm, pow_mul]
  exact sq_smul_map_sub_mem ψ hEm hx hs (Submodule.smul_mem_smul hEIm Submodule.mem_top)

/-- Algebra specialization of bounded-denominator congruence transfer: if `ψ : K →+* K` extends
`φ : B →+* B` along `algebraMap B K`, `φ E ∣ E`, `d ∣ φ E - E`, `d ∣ φ s - s`, and
`E ^ m • x = algebraMap B K s`, then `E ^ (2 * m) • (ψ x - x)` lies in the `B`-span of
`algebraMap B K d`. -/
theorem pow_two_mul_smul_map_sub_mem_span_singleton {K : Type*} [Ring K] [Algebra B K]
    {φ : B →+* B} (ψ : K →+* K) (hφψ : ∀ b : B, ψ (algebraMap B K b) = algebraMap B K (φ b))
    {d E s : B} {m : ℕ} {x : K} (hE : φ E ∣ E) (hdE : d ∣ φ E - E) (hds : d ∣ φ s - s)
    (hx : E ^ m • x = algebraMap B K s) :
    E ^ (2 * m) • (ψ x - x) ∈ Submodule.span B {algebraMap B K d} := by
  let ψ' : K →ₛₗ[φ] K :=
    { toFun := ψ, map_add' := map_add ψ
      map_smul' := fun b y ↦ by rw [Algebra.smul_def, map_mul, hφψ, ← Algebra.smul_def] }
  have hEm : φ (E ^ m) ∣ E ^ m := map_pow φ E m ▸ pow_dvd_pow_of_dvd hE m
  obtain ⟨r, hr⟩ := hdE.trans (sub_dvd_pow_sub_pow (φ E) E m)
  obtain ⟨t, ht⟩ := hds
  have hs : ψ' (algebraMap B K s) - algebraMap B K s ∈ Submodule.span B {algebraMap B K d} := by
    refine Submodule.mem_span_singleton.mpr ⟨t, ?_⟩
    rw [Algebra.smul_def, ← map_mul, mul_comm, ← ht, map_sub, ← hφψ]; rfl
  have hEs : (φ (E ^ m) - E ^ m) • algebraMap B K s ∈ Submodule.span B {algebraMap B K d} := by
    refine Submodule.mem_span_singleton.mpr ⟨r * s, ?_⟩
    rw [Algebra.smul_def, Algebra.smul_def, ← map_mul, ← map_mul, map_pow, hr]; ring_nf
  rw [mul_comm, pow_mul]
  exact sq_smul_map_sub_mem ψ' hEm hx hs hEs

end Semilinear

section IdealDecomposition

/-- Unit-denominator congruence descent: if a left ideal `I` of a ring `B` is preserved by
`φ : B →+* B`, `u` is a `φ`-fixed unit, `φ w - w ∈ I`, and `u * y - w ∈ I`, then `φ y - y ∈ I`. -/
theorem map_sub_mem_of_unit_mul_sub_mem {B : Type*} [Ring B] {φ : B →+* B} {I : Ideal B}
    (hI : ∀ a ∈ I, φ a ∈ I) {u y w : B} (hu : IsUnit u) (hφu : φ u = u) (hφw : φ w - w ∈ I)
    (hy : u * y - w ∈ I) : φ y - y ∈ I := by
  have hmul : u * (φ y - y) ∈ I := by
    have heq : u * (φ y - y) = φ (u * y - w) - (u * y - w) + (φ w - w) := by
      rw [map_sub, map_mul, hφu, mul_sub]; abel
    exact heq ▸ I.add_mem (I.sub_mem (hI _ hy) hy) hφw
  have hinv : (↑hu.unit⁻¹ : B) * (u * (φ y - y)) ∈ I := I.mul_mem_left _ hmul
  rwa [← mul_assoc, hu.val_inv_mul, one_mul] at hinv

/-- Divisibility specialization of `map_sub_mem_of_unit_mul_sub_mem`: if `z ∣ φ z`, `u` is a
`φ`-fixed unit, `φ w = w`, and `u * y = w + z * x`, then `z ∣ φ y - y`. -/
theorem dvd_map_sub_of_unit_mul_eq_add {B : Type*} [CommRing B] {φ : B →+* B} {z u y w x : B}
    (hz : z ∣ φ z) (hu : IsUnit u) (hφu : φ u = u) (hφw : φ w = w) (hy : u * y = w + z * x) :
    z ∣ φ y - y := by
  rw [← Ideal.mem_span_singleton]
  refine map_sub_mem_of_unit_mul_sub_mem (fun a ha ↦ ?_) hu hφu
      (by rw [hφw, sub_self]; exact zero_mem _)
      (Ideal.mem_span_singleton.mpr ⟨x, sub_eq_of_eq_add' hy⟩)
  rw [Ideal.mem_span_singleton] at ha ⊢
  exact hz.trans (map_dvd φ ha)

end IdealDecomposition

section MulSemiringAction

variable {G B : Type*} [Monoid G] [CommRing B] [MulSemiringAction G B]

/-- `MulSemiringAction` version of `pow_two_mul_smul_map_sub_mem`. -/
theorem pow_two_mul_smul_sub_mem {M : Type*} [AddCommGroup M] [Module B M] [DistribMulAction G M]
    [SMulDistribClass G B M] (g : G) {I : Ideal B} {E : B} {m : ℕ} {x s : M}
    (hE : g • E ∣ E) (hEI : g • E - E ∈ I) (hx : E ^ m • x = s)
    (hs : g • s - s ∈ I • (⊤ : Submodule B M)) :
    E ^ (2 * m) • (g • x - x) ∈ I • (⊤ : Submodule B M) :=
  pow_two_mul_smul_map_sub_mem (φ := MulSemiringAction.toRingHom G B g)
    { toFun := (g • ·), map_add' := smul_add g, map_smul' := smul_distrib_smul g }
    hE hEI hx hs

/-- Bounded-denominator congruence transfer for `MulSemiringAction.fixedPointIdeal G B`. -/
theorem pow_two_mul_smul_sub_mem_fixedPointIdeal {M : Type*} [AddCommGroup M] [Module B M]
    [DistribMulAction G M] [SMulDistribClass G B M] (g : G) {E : B} {m : ℕ} {x s : M}
    (hE : g • E ∣ E) (hx : E ^ m • x = s)
    (hs : g • s - s ∈ MulSemiringAction.fixedPointIdeal G B • (⊤ : Submodule B M)) :
    E ^ (2 * m) • (g • x - x) ∈ MulSemiringAction.fixedPointIdeal G B • (⊤ : Submodule B M) :=
  pow_two_mul_smul_sub_mem g hE (MulSemiringAction.smul_sub_mem_fixedPointIdeal g E) hx hs

/-- `MulSemiringAction` version of `pow_two_mul_smul_map_sub_mem_span_singleton`. -/
theorem pow_two_mul_smul_sub_mem_span_singleton {K : Type*} [Ring K] [Algebra B K]
    [MulSemiringAction G K] [SMulDistribClass G B K] (g : G) {d E s : B} {m : ℕ} {x : K}
    (hE : g • E ∣ E) (hdE : d ∣ g • E - E) (hds : d ∣ g • s - s)
    (hx : E ^ m • x = algebraMap B K s) :
    E ^ (2 * m) • (g • x - x) ∈ Submodule.span B {algebraMap B K d} :=
  pow_two_mul_smul_map_sub_mem_span_singleton (φ := MulSemiringAction.toRingHom G B g)
    (MulSemiringAction.toRingHom G K g)
    (fun b ↦ by
      rw [MulSemiringAction.toRingHom_apply, MulSemiringAction.toRingHom_apply,
        Algebra.algebraMap_eq_smul_one, smul_distrib_smul, smul_one,
        Algebra.algebraMap_eq_smul_one])
    hE hdE hds hx

/-- `MulSemiringAction` version of `dvd_map_sub_of_unit_mul_eq_add`. -/
theorem dvd_smul_sub_of_unit_mul_eq_add (g : G) {z u y w x : B}
    (hz : z ∣ g • z) (hu : IsUnit u) (hgu : g • u = u) (hgw : g • w = w)
    (hy : u * y = w + z * x) : z ∣ g • y - y :=
  dvd_map_sub_of_unit_mul_eq_add (φ := MulSemiringAction.toRingHom G B g) hz hu hgu hgw hy

end MulSemiringAction

end TauCeti
