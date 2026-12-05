/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import TauCeti.Algebra.Module.LinearMap.ActionCongruence

import Mathlib.Tactic.Ring

/-!
# Ideal and action congruences across denominators

Ideal, principal-span, and `MulSemiringAction` specializations of bounded-denominator congruence
transfer (built on `TauCeti.Algebra.Module.LinearMap.ActionCongruence`), together with
unit-denominator congruence descent:

* `LinearMap.pow_two_mul_smul_map_sub_mem_ideal`: specialization of
  `LinearMap.pow_two_mul_smul_map_sub_mem` to `I • ⊤`.
* `RingHom.toSemilinearMapOfAlgebra` and `RingHom.pow_two_mul_smul_map_sub_mem_span_singleton`:
  semilinear view of an algebra-compatible ring endomorphism and transfer of principal-span
  congruences across `E ^ m • x = algebraMap B K s`.
* `TauCeti.map_sub_mem_of_unit_mul_sub_mem`, `TauCeti.dvd_map_sub_of_unit_mul_sub`: descent of
  `φ y - y ∈ I` and `z ∣ φ y - y` across a `φ`-fixed unit `u` with `u * y - w ∈ I` (respectively
  `z ∣ u * y - w`).
* `TauCeti.pow_two_mul_smul_sub_mem`, `TauCeti.pow_two_mul_smul_sub_mem_ideal`,
  `TauCeti.pow_two_mul_smul_sub_mem_span_singleton`, `TauCeti.dvd_smul_sub_of_unit_mul_sub`:
  `MulSemiringAction` specializations.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/PadicHodge/Kisin/FrameTheorem.lean`
(`New.Lift.KummerChart.JumpLattice.pow_smul_gal_sub_mem_span_of_dvd`) and
`src/Lib/PadicHodge/Kisin/Bicommutant.lean` (`New.Lift.Chart.z_dvd_sub`).
-/

public section

namespace LinearMap

/-- Power-denominator ideal congruence transfer: if `φ E ∣ E`, `φ E - E ∈ I`, `E ^ m • x = s`, and
`ψ s - s ∈ I • ⊤`, then `E ^ (2 * m) • (ψ x - x) ∈ I • ⊤`. -/
theorem pow_two_mul_smul_map_sub_mem_ideal {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]
    {φ : B →+* B} (ψ : M →ₛₗ[φ] M) {I : Ideal B} {E : B} {m : ℕ} {x s : M}
    (hE : φ E ∣ E) (hEI : φ E - E ∈ I) (hx : E ^ m • x = s)
    (hs : ψ s - s ∈ I • (⊤ : Submodule B M)) :
    E ^ (2 * m) • (ψ x - x) ∈ I • (⊤ : Submodule B M) :=
  ψ.pow_two_mul_smul_map_sub_mem hE hx hs (Submodule.smul_mem_smul hEI Submodule.mem_top)

end LinearMap

namespace RingHom

/-- View a ring endomorphism `ψ : K →+* K` compatible with `φ : B →+* B` along `algebraMap B K`
as a `φ`-semilinear endomorphism `K →ₛₗ[φ] K`. -/
def toSemilinearMapOfAlgebra {B K : Type*} [CommSemiring B] [Semiring K] [Algebra B K]
    (ψ : K →+* K) {φ : B →+* B} (hφψ : ∀ b : B, ψ (algebraMap B K b) = algebraMap B K (φ b)) :
    K →ₛₗ[φ] K where
  toFun := ψ
  map_add' := map_add ψ
  map_smul' b y := by rw [Algebra.smul_def, map_mul, hφψ, ← Algebra.smul_def]

/-- `RingHom.toSemilinearMapOfAlgebra` agrees pointwise with the underlying ring homomorphism. -/
@[simp]
theorem toSemilinearMapOfAlgebra_apply {B K : Type*} [CommSemiring B] [Semiring K] [Algebra B K]
    (ψ : K →+* K) {φ : B →+* B} (hφψ : ∀ b : B, ψ (algebraMap B K b) = algebraMap B K (φ b))
    (x : K) :
    ψ.toSemilinearMapOfAlgebra hφψ x = ψ x := (rfl)

/-- Algebra specialization of bounded-denominator congruence transfer: if `ψ : K →+* K` extends
`φ : B →+* B` along `algebraMap B K`, `φ E ∣ E`, `d ∣ φ E - E`, `d ∣ φ s - s`, and
`E ^ m • x = algebraMap B K s`, then `E ^ (2 * m) • (ψ x - x)` lies in the `B`-span of
`algebraMap B K d`. -/
theorem pow_two_mul_smul_map_sub_mem_span_singleton {B K : Type*} [CommRing B] [Ring K]
    [Algebra B K] (ψ : K →+* K) {φ : B →+* B}
    (hφψ : ∀ b : B, ψ (algebraMap B K b) = algebraMap B K (φ b))
    {d E s : B} {m : ℕ} {x : K} (hE : φ E ∣ E) (hdE : d ∣ φ E - E) (hds : d ∣ φ s - s)
    (hx : E ^ m • x = algebraMap B K s) :
    E ^ (2 * m) • (ψ x - x) ∈ Submodule.span B {algebraMap B K d} := by
  let ψ' := ψ.toSemilinearMapOfAlgebra hφψ
  obtain ⟨t, ht⟩ := hds
  obtain ⟨r, hr⟩ := hdE
  have hs : ψ' (algebraMap B K s) - algebraMap B K s ∈ Submodule.span B {algebraMap B K d} := by
    refine Submodule.mem_span_singleton.mpr ⟨t, ?_⟩
    simp only [ψ', toSemilinearMapOfAlgebra_apply, hφψ, Algebra.smul_def, ← map_mul, ← map_sub]
    congr 1
    rw [ht]
    ring
  have hEs : (φ E - E) • algebraMap B K s ∈ Submodule.span B {algebraMap B K d} := by
    refine Submodule.mem_span_singleton.mpr ⟨r * s, ?_⟩
    simp only [Algebra.smul_def, ← map_mul]
    congr 1
    rw [hr]
    ring
  exact ψ'.pow_two_mul_smul_map_sub_mem hE hx hs hEs

end RingHom

namespace TauCeti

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
  exact (I.unit_mul_mem_iff_mem hu).mp hmul

/-- Divisibility specialization of `map_sub_mem_of_unit_mul_sub_mem`: if `z ∣ φ z`, `u` is a
`φ`-fixed unit, `z ∣ φ w - w`, and `z ∣ u * y - w`, then `z ∣ φ y - y`. -/
theorem dvd_map_sub_of_unit_mul_sub {B : Type*} [CommRing B] {φ : B →+* B} {z u y w : B}
    (hz : z ∣ φ z) (hu : IsUnit u) (hφu : φ u = u) (hφw : z ∣ φ w - w) (hy : z ∣ u * y - w) :
    z ∣ φ y - y := by
  rw [← Ideal.mem_span_singleton] at hφw hy ⊢
  refine map_sub_mem_of_unit_mul_sub_mem (fun a ha ↦ ?_) hu hφu hφw hy
  rw [Ideal.mem_span_singleton] at ha ⊢
  exact hz.trans (map_dvd φ ha)

end IdealDecomposition

section MulSemiringAction

variable {G B : Type*} [Monoid G] [CommRing B] [MulSemiringAction G B]

/-- `MulSemiringAction` version of `LinearMap.pow_two_mul_smul_map_sub_mem` for an arbitrary
`B`-submodule `P`. -/
theorem pow_two_mul_smul_sub_mem {M : Type*} [AddCommGroup M] [Module B M] [DistribMulAction G M]
    [SMulDistribClass G B M] (g : G) {P : Submodule B M} {E : B} {m : ℕ} {x s : M}
    (hE : g • E ∣ E) (hx : E ^ m • x = s) (hs : g • s - s ∈ P) (hEs : (g • E - E) • s ∈ P) :
    E ^ (2 * m) • (g • x - x) ∈ P :=
  LinearMap.pow_two_mul_smul_map_sub_mem (φ := MulSemiringAction.toRingHom G B g)
    { toFun := (g • ·), map_add' := smul_add g, map_smul' := smul_distrib_smul g }
    hE hx hs hEs

/-- `MulSemiringAction` version of `LinearMap.pow_two_mul_smul_map_sub_mem_ideal`. -/
theorem pow_two_mul_smul_sub_mem_ideal {M : Type*} [AddCommGroup M] [Module B M]
    [DistribMulAction G M] [SMulDistribClass G B M] (g : G) {I : Ideal B} {E : B} {m : ℕ}
    {x s : M} (hE : g • E ∣ E) (hEI : g • E - E ∈ I) (hx : E ^ m • x = s)
    (hs : g • s - s ∈ I • (⊤ : Submodule B M)) :
    E ^ (2 * m) • (g • x - x) ∈ I • (⊤ : Submodule B M) :=
  pow_two_mul_smul_sub_mem g hE hx hs (Submodule.smul_mem_smul hEI Submodule.mem_top)

/-- `MulSemiringAction` version of `RingHom.pow_two_mul_smul_map_sub_mem_span_singleton`. -/
theorem pow_two_mul_smul_sub_mem_span_singleton {K : Type*} [Ring K] [Algebra B K]
    [MulSemiringAction G K] [SMulDistribClass G B K] (g : G) {d E s : B} {m : ℕ} {x : K}
    (hE : g • E ∣ E) (hdE : d ∣ g • E - E) (hds : d ∣ g • s - s)
    (hx : E ^ m • x = algebraMap B K s) :
    E ^ (2 * m) • (g • x - x) ∈ Submodule.span B {algebraMap B K d} :=
  (MulSemiringAction.toRingHom G K g).pow_two_mul_smul_map_sub_mem_span_singleton
    (φ := MulSemiringAction.toRingHom G B g)
    (fun b ↦ by
      simp [MulSemiringAction.toRingHom_apply, Algebra.algebraMap_eq_smul_one, smul_distrib_smul])
    hE hdE hds hx

/-- `MulSemiringAction` version of `dvd_map_sub_of_unit_mul_sub`. -/
theorem dvd_smul_sub_of_unit_mul_sub (g : G) {z u y w : B}
    (hz : z ∣ g • z) (hu : IsUnit u) (hgu : g • u = u) (hgw : z ∣ g • w - w)
    (hy : z ∣ u * y - w) : z ∣ g • y - y :=
  dvd_map_sub_of_unit_mul_sub (φ := MulSemiringAction.toRingHom G B g) hz hu hgu hgw hy

end MulSemiringAction

end TauCeti
