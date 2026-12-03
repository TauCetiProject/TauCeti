/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Algebraic ratio descent across discrete valuation rings

Commutative-algebraic toolkit for descending algebraic ratios across a discrete valuation ring and
submonoids with modular approximations, used for Fontaine's fixed-ratio theorem over `B_max` and
`B_dR⁺`.

## Main results

* `TauCeti.isUnit_of_isIntegral_eq_mul`: unit reflection for a nonzero integral element `x = z * v`.
* `TauCeti.mul_eq_of_isIntegral_of_mul_eq_add_mul`,
  `TauCeti.ne_zero_and_mul_eq_of_isIntegral_of_mul_eq_add_mul`: constant-term proportionality from
  `γ₀ = a * γ₁` and `p * γₗ = wₗ + z * uₗ`.
* `TauCeti.dvd_sum_mul_of_forall_pow_dvd`, `TauCeti.map_eq_mul_of_forall_pow_dvd`: submonoid-linear
  endomorphisms preserve DVR divisibility and proportionality under modular approximation.
* `TauCeti.exists_pow_smul_eq_smul_of_mul_eq`: clearing a nonzero DVR factor from `b = α * b'`
  and `α * w₁ = w₀`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Crystalline/FixedRatios.lean` (`isUnit_of_isIntegral_eq_mul`,
`mul_wittFq_eq_of_pow_mul_eq`, `exists_wittFq_mul_eq_of_eq_mul`,
`Lift.Chart.IsChartOf.dvd_extendToBPlus`, `Lift.Chart.IsChartOf.extendedCoord_eq_mul_of_eq_mul`,
and `Period.exists_pow_mul_eq_wittFq_mul_of_mul_eq`), generalized to arbitrary commutative rings
and discrete valuation rings.
-/

public section

namespace TauCeti

section IntegralRatio

variable {K R L : Type*} [Field K] [CommRing R] [Field L]
  [Algebra K R] [Algebra R L] [Algebra K L] [IsScalarTower K R L] [FaithfulSMul R L]

/-- If a nonzero element `x` integral over a field `K ⊆ R` factors as `algebraMap R L z * v`
with `z : R` and `v : L` integral over `R`, then `z` is a unit of `R`. -/
theorem isUnit_of_isIntegral_eq_mul {x v : L} {z : R}
    (hx : IsIntegral K x) (hx₀ : x ≠ 0) (hv : IsIntegral R v)
    (hx_eq : x = algebraMap R L z * v) : IsUnit z := by
  have : FaithfulSMul R (integralClosure R L) := .tower_bot R _ L
  refine .of_map (algebraMap R (integralClosure R L)) z
    (.of_mul_eq_one ⟨x⁻¹ * v, hx.inv.tower_top.mul hv⟩ (Subtype.ext ?_))
  simpa [mul_left_comm, inv_mul_eq_one₀ hx₀] using hx_eq

/-- If `γ₀ = a * γ₁` in `L` and `p * γₗ = wₗ + z * uₗ` (`l = 0, 1`), with `a, w₀, w₁` integral
over `K ⊆ R` and `z` not a unit of `R`, then `a * w₁ = w₀`. -/
theorem mul_eq_of_isIntegral_of_mul_eq_add_mul {a w₀ w₁ : L} {p z γ₀ γ₁ u₀ u₁ : R}
    (ha : IsIntegral K a) (hw₀ : IsIntegral K w₀) (hw₁ : IsIntegral K w₁) (hz : ¬ IsUnit z)
    (hγ : algebraMap R L γ₀ = a * algebraMap R L γ₁)
    (h₀ : algebraMap R L (p * γ₀) = w₀ + algebraMap R L (z * u₀))
    (h₁ : algebraMap R L (p * γ₁) = w₁ + algebraMap R L (z * u₁)) :
    a * w₁ = w₀ := by
  by_contra h_ne
  have h_eq : a * w₁ - w₀ = algebraMap R L z * (algebraMap R L u₀ - algebraMap R L u₁ * a) := by
    have hp : algebraMap R L (p * γ₀) = a * algebraMap R L (p * γ₁) := by
      rw [map_mul, map_mul, hγ]; ring
    rw [h₀, h₁, map_mul, map_mul] at hp
    linear_combination -hp
  exact hz (isUnit_of_isIntegral_eq_mul ((ha.mul hw₁).sub hw₀) (sub_ne_zero.mpr h_ne)
    (isIntegral_algebraMap.sub (isIntegral_algebraMap.mul ha.tower_top)) h_eq)

/-- Under the hypotheses of `mul_eq_of_isIntegral_of_mul_eq_add_mul` with `w₀, w₁` from a ring `W`,
if `p` is a unit of `R` and `z` does not divide both `γ₀` and `γ₁`, then `w₁ ≠ 0` and
`a * w₁ = w₀` in `L`. -/
theorem ne_zero_and_mul_eq_of_isIntegral_of_mul_eq_add_mul {W : Type*} [CommRing W]
    [Algebra W R] [Algebra W L] [IsScalarTower W R L]
    {a : L} {w₀ w₁ : W} {p z γ₀ γ₁ u₀ u₁ : R}
    (ha : IsIntegral K a)
    (hw₀ : IsIntegral K (algebraMap W L w₀)) (hw₁ : IsIntegral K (algebraMap W L w₁))
    (hp : IsUnit p) (h_not_dvd : ¬ (z ∣ γ₀ ∧ z ∣ γ₁))
    (hγ : algebraMap R L γ₀ = a * algebraMap R L γ₁)
    (h₀ : p * γ₀ = algebraMap W R w₀ + z * u₀)
    (h₁ : p * γ₁ = algebraMap W R w₁ + z * u₁) :
    w₁ ≠ 0 ∧ a * algebraMap W L w₁ = algebraMap W L w₀ := by
  have h_aw : a * algebraMap W L w₁ = algebraMap W L w₀ :=
    mul_eq_of_isIntegral_of_mul_eq_add_mul ha hw₀ hw₁ (fun hu ↦ h_not_dvd ⟨hu.dvd, hu.dvd⟩) hγ
      (by simpa [IsScalarTower.algebraMap_apply W R L] using congrArg (algebraMap R L) h₀)
      (by simpa [IsScalarTower.algebraMap_apply W R L] using congrArg (algebraMap R L) h₁)
  refine ⟨fun hw₁_zero ↦ h_not_dvd ?_, h_aw⟩
  have hw₀_L : algebraMap W L w₀ = 0 := by simpa [hw₁_zero] using h_aw.symm
  have hw₀_R : algebraMap W R w₀ = 0 :=
    FaithfulSMul.algebraMap_injective R L
      (by rw [← IsScalarTower.algebraMap_apply, hw₀_L, map_zero])
  rw [hw₀_R, zero_add] at h₀
  rw [hw₁_zero, map_zero, zero_add] at h₁
  exact ⟨hp.dvd_mul_left.mp ⟨u₀, h₀⟩, hp.dvd_mul_left.mp ⟨u₁, h₁⟩⟩

end IntegralRatio

section DVRAccess

variable {B D : Type*} [CommRing B] [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]

/-- For a homomorphism `i : B →+* D` into a DVR `D` with uniformizer `ξ`, an additive map
`f : B →+ B` linear over a submonoid `T` containing `E` (with `ξ ∣ i E` and
`ξ ^ m ∣ i x → E ^ m ∣ x`) satisfies `∑ l ∈ s, a l * i (y l) ∣ ∑ l ∈ s, a l * i (f (y l))`
whenever each `a l` is approximated by `i '' T` modulo every power of `ξ`. -/
theorem dvd_sum_mul_of_forall_pow_dvd {ι : Type*} (i : B →+* D) {E : B} {ξ : D}
    (hξ : Irreducible ξ) (hξE : ξ ∣ i E) (hE_dvd : ∀ (m : ℕ) (x : B), ξ ^ m ∣ i x → E ^ m ∣ x)
    (T : Submonoid B) (hE : E ∈ T) (f : B →+ B) (hf : ∀ t ∈ T, ∀ x : B, f (t * x) = t * f x)
    (s : Finset ι) (a : ι → D) (ha : ∀ m : ℕ, ∀ l ∈ s, ∃ t ∈ T, ξ ^ m ∣ i t - a l) (y : ι → B) :
    ∑ l ∈ s, a l * i (y l) ∣ ∑ l ∈ s, a l * i (f (y l)) := by
  rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, ← ENat.forall_natCast_le_iff_le]
  intro m hm
  rw [← hξ.addVal_pow m, IsDiscreteValuationRing.addVal_le_iff_dvd] at hm ⊢
  have hex : ∀ l : ι, ∃ t : B, l ∈ s → t ∈ T ∧ ξ ^ m ∣ i t - a l := fun l ↦ by
    by_cases hl : l ∈ s
    · obtain ⟨t, htT, ht⟩ := ha m l hl; exact ⟨t, fun _ ↦ ⟨htT, ht⟩⟩
    · exact ⟨1, fun h ↦ absurd h hl⟩
  choose t ht using hex
  have h_iff (z : ι → B) : ξ ^ m ∣ i (∑ l ∈ s, t l * z l) ↔ ξ ^ m ∣ ∑ l ∈ s, a l * i (z l) := by
    have h_sub : ξ ^ m ∣ ∑ l ∈ s, (i (t l) - a l) * i (z l) :=
      Finset.dvd_sum fun l hl ↦ (ht l hl).right.mul_right _
    simpa [map_sum, map_mul] using
      dvd_iff_dvd_of_dvd_sub (by simpa [sub_mul, Finset.sum_sub_distrib] using h_sub)
  obtain ⟨u, hu⟩ := hE_dvd m _ ((h_iff y).mpr hm)
  have hf_eq : ∑ l ∈ s, t l * f (y l) = E ^ m * f u := by
    have h := congrArg f hu
    rw [map_sum, hf _ (pow_mem hE m)] at h
    simpa [Finset.sum_congr rfl fun l hl ↦ hf _ (ht l hl).left (y l)] using h
  refine (h_iff fun l ↦ f (y l)).mp ?_
  rw [hf_eq, map_mul, map_pow]
  exact (pow_dvd_pow_of_dvd hξE m).mul_right _

/-- Under the hypotheses of `dvd_sum_mul_of_forall_pow_dvd`, if `a : D` is approximated by `i '' T`
modulo every power of `ξ` and `i x = a * i y`, then `i (f x) = a * i (f y)`. -/
theorem map_eq_mul_of_forall_pow_dvd (i : B →+* D) {E : B} {ξ : D} (hξ : Irreducible ξ)
    (hξE : ξ ∣ i E) (hE_dvd : ∀ (m : ℕ) (x : B), ξ ^ m ∣ i x → E ^ m ∣ x)
    (T : Submonoid B) (hE : E ∈ T) (f : B →+ B) (hf : ∀ t ∈ T, ∀ x : B, f (t * x) = t * f x)
    {a : D} (ha : ∀ m : ℕ, ∃ t ∈ T, ξ ^ m ∣ i t - a) {x y : B} (hxy : i x = a * i y) :
    i (f x) = a * i (f y) := by
  rw [← sub_eq_zero, ← zero_dvd_iff, ← IsDiscreteValuationRing.addVal_le_iff_dvd,
    ← ENat.forall_natCast_le_iff_le]
  intro m _
  rw [← hξ.addVal_pow m, IsDiscreteValuationRing.addVal_le_iff_dvd]
  obtain ⟨t, htT, ht⟩ := ha m
  have hxty : ξ ^ m ∣ i (x - t * y) := by
    rw [map_sub, map_mul, hxy, ← sub_mul]
    exact (dvd_neg.mpr ht).mul_right _ |> fun h ↦ by simpa [neg_sub] using h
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
  have hα : algebraMap W L (ϖ ^ r) * α = algebraMap W L (↑u⁻¹ * w₀) := by
    calc algebraMap W L (ϖ ^ r) * α
        = (algebraMap W L (↑u⁻¹ : W) * algebraMap W L (↑u : W)) * (algebraMap W L (ϖ ^ r) * α) := by
          rw [← map_mul, u.inv_mul, map_one, one_mul]
      _ = algebraMap W L (↑u⁻¹ : W) * (α * algebraMap W L (↑u * ϖ ^ r)) := by
          rw [map_mul]; ring
      _ = algebraMap W L (↑u⁻¹ * w₀) := by rw [h_mul, map_mul]
  refine ⟨r, ↑u⁻¹ * w₀, FaithfulSMul.algebraMap_injective B L ?_⟩
  calc algebraMap B L (ϖ ^ r • b)
      = algebraMap W L (ϖ ^ r) * (α * algebraMap B L b') := by
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, hab]
    _ = algebraMap W L (↑u⁻¹ * w₀) * algebraMap B L b' := by rw [← mul_assoc, hα]
    _ = algebraMap B L ((↑u⁻¹ * w₀) • b') := by
        rw [Algebra.smul_def, map_mul (algebraMap B L), ← IsScalarTower.algebraMap_apply]

end TauCeti
