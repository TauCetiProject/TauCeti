/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Modular approximation divisibility and ratio clearing over discrete valuation rings

Discrete-valuation-ring toolkit for preserving divisibility and proportionality under
submonoid-linear endomorphisms with modular approximations, and for clearing a nonzero DVR
denominator from a ratio relation, used for Fontaine's fixed-ratio theorem over `B_max` and `B_dR⁺`.

## Main results

* `TauCeti.IsDiscreteValuationRing.dvd_iff_forall_pow_dvd`: in a DVR with uniformizer `ξ`,
  `x ∣ y` iff every power of `ξ` dividing `x` divides `y`.
* `TauCeti.sum_mul_dvd_sum_mul_of_forall_pow_dvd`, `TauCeti.map_eq_mul_of_forall_pow_dvd`:
  submonoid-linear endomorphisms preserve DVR divisibility and proportionality under modular
  approximation.
* `TauCeti.smul_eq_smul_of_mul_eq`: clearing a scalar factor `w₁` from `b = α * b'` and
  `α * w₁ = w₀` in a faithful `B`-algebra `L`.
* `TauCeti.exists_pow_smul_eq_smul_of_mul_eq`: DVR form producing `ϖ ^ r • b = w • b'`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Crystalline/FixedRatios.lean` (`Lift.Chart.IsChartOf.dvd_extendToBPlus`,
`Lift.Chart.IsChartOf.extendedCoord_eq_mul_of_eq_mul`, and
`Period.exists_pow_mul_eq_wittFq_mul_of_mul_eq`), generalized to arbitrary commutative rings
and discrete valuation rings.
-/

public section

namespace TauCeti

section DVRAccess

variable {B D : Type*} [CommRing B] [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]

/-- In a discrete valuation ring with uniformizer `ξ`, `x ∣ y` if and only if every power of `ξ`
dividing `x` also divides `y`. -/
theorem IsDiscreteValuationRing.dvd_iff_forall_pow_dvd {ξ x y : D} (hξ : Irreducible ξ) :
    x ∣ y ↔ ∀ m : ℕ, ξ ^ m ∣ x → ξ ^ m ∣ y := by
  refine ⟨fun hxy m hmx ↦ hmx.trans hxy, fun h ↦ ?_⟩
  rw [← _root_.IsDiscreteValuationRing.addVal_le_iff_dvd, ← ENat.forall_natCast_le_iff_le]
  intro m hm
  rw [← hξ.addVal_pow m, _root_.IsDiscreteValuationRing.addVal_le_iff_dvd] at hm ⊢
  exact h m hm

/-- For a homomorphism `i : B →+* D` into a DVR `D` with uniformizer `ξ`, an additive map
`f : B →+ B` linear over a submonoid `T` containing `E` (with `ξ ∣ i E` and
`ξ ^ m ∣ i x → E ^ m ∣ x`) satisfies `∑ l ∈ s, a l * i (y l) ∣ ∑ l ∈ s, a l * i (f (y l))`
whenever each `a l` is approximated by `i '' T` modulo every power of `ξ`. -/
theorem sum_mul_dvd_sum_mul_of_forall_pow_dvd {ι : Type*} (i : B →+* D) {E : B} {ξ : D}
    (hξ : Irreducible ξ) (hξE : ξ ∣ i E) (hE_dvd : ∀ (m : ℕ) (x : B), ξ ^ m ∣ i x → E ^ m ∣ x)
    (T : Submonoid B) (hE : E ∈ T) (f : B →+ B) (hf : ∀ t ∈ T, ∀ x : B, f (t * x) = t * f x)
    (s : Finset ι) (a : ι → D) (ha : ∀ m : ℕ, ∀ l ∈ s, ∃ t ∈ T, ξ ^ m ∣ i t - a l) (y : ι → B) :
    ∑ l ∈ s, a l * i (y l) ∣ ∑ l ∈ s, a l * i (f (y l)) := by
  refine (IsDiscreteValuationRing.dvd_iff_forall_pow_dvd hξ).mpr fun m hm ↦ ?_
  have hex : ∀ l : ι, ∃ t : B, l ∈ s → t ∈ T ∧ ξ ^ m ∣ i t - a l := fun l ↦ by
    by_cases hl : l ∈ s
    · obtain ⟨t, htT, ht⟩ := ha m l hl; exact ⟨t, fun _ ↦ ⟨htT, ht⟩⟩
    · exact ⟨1, fun h ↦ absurd h hl⟩
  choose t ht using hex
  have h_iff (z : ι → B) : ξ ^ m ∣ i (∑ l ∈ s, t l * z l) ↔ ξ ^ m ∣ ∑ l ∈ s, a l * i (z l) := by
    have h_sub_eq : i (∑ l ∈ s, t l * z l) - ∑ l ∈ s, a l * i (z l) =
        ∑ l ∈ s, (i (t l) - a l) * i (z l) := by
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, sub_mul]
    have h_sub : ξ ^ m ∣ i (∑ l ∈ s, t l * z l) - ∑ l ∈ s, a l * i (z l) := by
      rw [h_sub_eq]
      exact Finset.dvd_sum fun l hl ↦ (ht l hl).right.mul_right _
    exact dvd_iff_dvd_of_dvd_sub h_sub
  obtain ⟨u, hu⟩ := hE_dvd m _ ((h_iff y).mpr hm)
  have hf_eq : ∑ l ∈ s, t l * f (y l) = E ^ m * f u := by
    have h := congrArg f hu
    rw [map_sum, hf _ (pow_mem hE m)] at h
    rw [← h]
    exact Finset.sum_congr rfl fun l hl ↦ (hf _ (ht l hl).left (y l)).symm
  refine (h_iff fun l ↦ f (y l)).mp ?_
  rw [hf_eq, map_mul, map_pow]
  exact (pow_dvd_pow_of_dvd hξE m).mul_right _

/-- Under the hypotheses of `sum_mul_dvd_sum_mul_of_forall_pow_dvd`, if `a : D` is approximated by
`i '' T` modulo every power of `ξ` and `i x = a * i y`, then `i (f x) = a * i (f y)`. -/
theorem map_eq_mul_of_forall_pow_dvd (i : B →+* D) {E : B} {ξ : D} (hξ : Irreducible ξ)
    (hξE : ξ ∣ i E) (hE_dvd : ∀ (m : ℕ) (x : B), ξ ^ m ∣ i x → E ^ m ∣ x)
    (T : Submonoid B) (hE : E ∈ T) (f : B →+ B) (hf : ∀ t ∈ T, ∀ x : B, f (t * x) = t * f x)
    {a : D} (ha : ∀ m : ℕ, ∃ t ∈ T, ξ ^ m ∣ i t - a) {x y : B} (hxy : i x = a * i y) :
    i (f x) = a * i (f y) := by
  rw [← sub_eq_zero, ← zero_dvd_iff, IsDiscreteValuationRing.dvd_iff_forall_pow_dvd hξ]
  intro m _
  obtain ⟨t, htT, ht⟩ := ha m
  have hxty : ξ ^ m ∣ i (x - t * y) := by
    rw [map_sub, map_mul, hxy, ← sub_mul]
    exact (dvd_sub_comm.mp ht).mul_right _
  obtain ⟨u, hu⟩ := hE_dvd m _ hxty
  have hfu : f x - t * f y = E ^ m * f u := by
    have h := congrArg f hu
    rwa [map_sub, hf t htT y, hf _ (pow_mem hE m)] at h
  have h_sub : ξ ^ m ∣ i (f x) - i t * i (f y) := by
    rw [← map_mul, ← map_sub, hfu, map_mul, map_pow]
    exact (pow_dvd_pow_of_dvd hξE m).mul_right _
  have h_diff : i (f x) - a * i (f y) = (i (f x) - i t * i (f y)) + (i t - a) * i (f y) := by ring
  rw [h_diff]
  exact dvd_add h_sub (ht.mul_right _)

end DVRAccess

/-- If `b = α * b'` and `α * w₁ = w₀` in a faithful `B`-algebra `L` with scalar tower
`W → B → L`, then `w₁ • b = w₀ • b'`. -/
theorem smul_eq_smul_of_mul_eq {W B L : Type*} [CommRing W] [CommRing B] [CommRing L]
    [Algebra W B] [Algebra B L] [Algebra W L] [IsScalarTower W B L] [FaithfulSMul B L]
    {b b' : B} {α : L} {w₀ w₁ : W}
    (hab : algebraMap B L b = α * algebraMap B L b')
    (h_mul : α * algebraMap W L w₁ = algebraMap W L w₀) :
    w₁ • b = w₀ • b' := by
  refine FaithfulSMul.algebraMap_injective B L ?_
  simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  linear_combination algebraMap W L w₁ * hab + algebraMap B L b' * h_mul

/-- Over a DVR `W` with uniformizer `ϖ`, if `b = α * b'` and `α * w₁ = w₀` in a faithful
`B`-algebra `L` with `w₁ ≠ 0`, then `ϖ ^ r • b = w • b'` for some `r : ℕ` and `w : W`. -/
theorem exists_pow_smul_eq_smul_of_mul_eq {W B L : Type*}
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [CommRing B] [CommRing L]
    [Algebra W B] [Algebra B L] [Algebra W L] [IsScalarTower W B L] [FaithfulSMul B L]
    {ϖ : W} (hϖ : Irreducible ϖ) {b b' : B} {α : L} {w₀ w₁ : W}
    (hw₁ : w₁ ≠ 0) (hab : algebraMap B L b = α * algebraMap B L b')
    (h_mul : α * algebraMap W L w₁ = algebraMap W L w₀) :
    ∃ (r : ℕ) (w : W), ϖ ^ r • b = w • b' := by
  obtain ⟨r, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hw₁ hϖ
  refine ⟨r, ↑u⁻¹ * w₀, ?_⟩
  have h := congrArg ((↑u⁻¹ : W) • ·) (smul_eq_smul_of_mul_eq hab h_mul)
  simpa [smul_smul, ← mul_assoc] using h

end TauCeti
