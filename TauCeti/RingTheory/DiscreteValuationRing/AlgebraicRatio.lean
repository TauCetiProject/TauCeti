/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.Algebra.Algebra.Tower
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Modular approximation divisibility and ratio clearing over discrete valuation rings

Discrete-valuation-ring toolkit for preserving divisibility and proportionality under
submonoid-linear endomorphisms with modular approximations, and for clearing a nonzero DVR
denominator from a ratio relation, used for Fontaine's fixed-ratio theorem over `B_max` and `B_dR⁺`.

## Main results

* `TauCeti.pow_dvd_map_of_pow_dvd`: submonoid-linear additive maps preserve `ξ ^ m`-divisibility
  of `i`-images whenever `ξ ∣ i E` and `ξ ^ m ∣ i x → E ^ m ∣ x`.
* `TauCeti.sum_mul_dvd_sum_mul_of_forall_pow_dvd`, `TauCeti.map_eq_mul_of_forall_pow_dvd`:
  submonoid-linear endomorphisms preserve DVR divisibility and proportionality under modular
  approximation.
* `TauCeti.exists_pow_smul_eq_smul_of_mul_eq`: DVR ratio clearing producing `ϖ ^ r • b = w • b'`.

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

/-- Under a ring homomorphism `i : B →+* D` with `ξ ∣ i E` and `ξ ^ m ∣ i x → E ^ m ∣ x`, an
additive map `f : B →+ B` commuting with multiplication by elements of a submonoid `T` containing
`E` preserves `ξ ^ m`-divisibility of `i`-images. -/
theorem pow_dvd_map_of_pow_dvd {B D : Type*} [Semiring B] [CommSemiring D]
    (i : B →+* D) {E : B} {ξ : D} (hξE : ξ ∣ i E)
    (hE_dvd : ∀ (m : ℕ) (x : B), ξ ^ m ∣ i x → E ^ m ∣ x)
    (T : Submonoid B) (hE : E ∈ T) (f : B →+ B) (hf : ∀ t ∈ T, ∀ x : B, f (t * x) = t * f x)
    {m : ℕ} {x : B} (hx : ξ ^ m ∣ i x) :
    ξ ^ m ∣ i (f x) := by
  obtain ⟨u, hu⟩ := hE_dvd m x hx
  have hfu : f x = E ^ m * f u := by rw [hu, hf _ (pow_mem hE m)]
  rw [hfu, map_mul, map_pow]
  exact (pow_dvd_pow_of_dvd hξE m).mul_right _

section DVRAccess

variable {B D : Type*} [CommRing B] [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]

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
  have hf_sum : f (∑ l ∈ s, t l * y l) = ∑ l ∈ s, t l * f (y l) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun l hl ↦ hf _ (ht l hl).left (y l)
  exact (h_iff fun l ↦ f (y l)).mp <| hf_sum ▸
    pow_dvd_map_of_pow_dvd i hξE hE_dvd T hE f hf ((h_iff y).mpr hm)

/-- Under the hypotheses of `sum_mul_dvd_sum_mul_of_forall_pow_dvd`, if `a : D` is approximated by
`i '' T` modulo every power of `ξ` and `i x = a * i y`, then `i (f x) = a * i (f y)`. -/
theorem map_eq_mul_of_forall_pow_dvd (i : B →+* D) {E : B} {ξ : D} (hξ : Irreducible ξ)
    (hξE : ξ ∣ i E) (hE_dvd : ∀ (m : ℕ) (x : B), ξ ^ m ∣ i x → E ^ m ∣ x)
    (T : Submonoid B) (hE : E ∈ T) (f : B →+ B) (hf : ∀ t ∈ T, ∀ x : B, f (t * x) = t * f x)
    {a : D} (ha : ∀ m : ℕ, ∃ t ∈ T, ξ ^ m ∣ i t - a) {x y : B} (hxy : i x = a * i y) :
    i (f x) = a * i (f y) := by
  let coeff : Bool → D := fun b ↦ if b then 1 else a
  let val : Bool → B := fun b ↦ if b then x else -y
  have hdvd := sum_mul_dvd_sum_mul_of_forall_pow_dvd i hξ hξE hE_dvd T hE f hf
    Finset.univ coeff (fun m b _ ↦ by
      cases b
      · simpa [coeff] using ha m
      · exact ⟨1, T.one_mem, by simp [coeff]⟩) val
  have hlhs : ∑ b : Bool, coeff b * i (val b) = i x - a * i y := by
    simp [coeff, val, sub_eq_add_neg]
  have hrhs : ∑ b : Bool, coeff b * i (f (val b)) = i (f x) - a * i (f y) := by
    simp [coeff, val, sub_eq_add_neg]
  have hsub : i x - a * i y ∣ i (f x) - a * i (f y) := by rwa [hlhs, hrhs] at hdvd
  rw [hxy, sub_self, zero_dvd_iff, sub_eq_zero] at hsub
  exact hsub

end DVRAccess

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
