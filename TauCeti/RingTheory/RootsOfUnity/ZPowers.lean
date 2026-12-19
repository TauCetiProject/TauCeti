/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Int.GCD

/-!
# Lifting power relations modulo a cyclic subgroup

Bézout's identity inverts a power coprime to the order of a root of unity.
-/

public section

namespace TauCeti

private theorem coprime_bezout {a : ℤ} {r : ℕ} (hcop : Nat.Coprime a.natAbs r) :
    (1 : ℤ) = a * Int.gcdA a r + (r : ℤ) * Int.gcdB a r := by
  have := Int.gcd_eq_gcd_ab a r
  have : Int.gcd a r = 1 := by simpa [Int.gcd] using hcop
  omega

/-- Integral powers of an `r`-th root of unity are still `r`-th roots. -/
theorem rootsOfUnity_zpow_pow_eq_one {𝕜 : Type*} [CommRing 𝕜] {r : ℕ+}
    (η : rootsOfUnity (r : ℕ) 𝕜) (a : ℤ) : ((η : 𝕜ˣ) ^ a) ^ (r : ℕ) = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    (mem_rootsOfUnity (r : ℕ) _).mp η.property, one_zpow]

private theorem zpow_gcdA_zpow {G : Type*} [Group G] {x : G} {a : ℤ} {r : ℕ}
    (h : Nat.Coprime a.natAbs r) (hx : x ^ r = 1) : (x ^ Int.gcdA a r) ^ a = x := by
  rw [← zpow_mul, mul_comm]
  calc
    _ = x ^ (a * Int.gcdA a r + (r : ℤ) * Int.gcdB a r) := by
      rw [zpow_add, zpow_mul x (r : ℤ), zpow_natCast, hx, one_zpow, mul_one]
    _ = x := by rw [← coprime_bezout h, zpow_one]

variable {𝕜 : Type*} [CommRing 𝕜]

/-- A power relation modulo a cyclic subgroup lifts up to an `r`-th root of unity. -/
theorem exists_rootsOfUnity_zpow_of_pow_mem_zpowers (r : ℕ+) {q p : 𝕜ˣ}
    (hp : p ^ (r : ℕ) = q) {a : ℤ} (hcop : Nat.Coprime a.natAbs (r : ℕ))
    {c₁ c₂ : 𝕜ˣ} (hc : c₂ ^ (r : ℕ) * (c₁ ^ (r : ℕ))⁻¹ ∈ Subgroup.zpowers q) :
    ∃ (η : rootsOfUnity (r : ℕ) 𝕜) (k : ℤ), c₂ = c₁ * p ^ k * (η : 𝕜ˣ) ^ a := by
  obtain ⟨k, hk⟩ := hc
  dsimp only at hk
  let ζ : rootsOfUnity (r : ℕ) 𝕜 :=
    ⟨c₂ * c₁⁻¹ * p ^ (-k), (mem_rootsOfUnity (r : ℕ) _).mpr <| by
      rw [mul_pow, mul_pow, inv_pow, ← zpow_natCast (p ^ (-k)), ← zpow_mul, mul_comm (-k),
        zpow_mul, zpow_natCast, hp, zpow_neg, hk]
      simp [mul_assoc, mul_left_comm]⟩
  refine ⟨ζ ^ Int.gcdA a (r : ℕ), k, ?_⟩
  have hηa : ((ζ ^ Int.gcdA a (r : ℕ) : rootsOfUnity (r : ℕ) 𝕜) : 𝕜ˣ) ^ a = (ζ : 𝕜ˣ) :=
    zpow_gcdA_zpow hcop ((mem_rootsOfUnity _ _).mp ζ.property)
  rw [hηa]; dsimp only [ζ]
  rw [zpow_neg, mul_comm c₂ c₁⁻¹, mul_assoc, mul_left_comm (p ^ k), ← mul_assoc c₁,
    mul_inv_cancel]
  simp

/-- For an infinite-order generator the root of unity in the lift is unique. -/
theorem rootsOfUnity_eq_of_mem_zpowers_of_coprime (r : ℕ+) {q p : 𝕜ˣ} (hp : p ^ (r : ℕ) = q)
    (hq : ¬ IsOfFinOrder q) {a : ℤ} (hcop : Nat.Coprime a.natAbs (r : ℕ))
    {c₁ c₂ : 𝕜ˣ} {η₁ η₂ : rootsOfUnity (r : ℕ) 𝕜}
    (h₁ : c₂ * (c₁ * (η₁ : 𝕜ˣ) ^ a)⁻¹ ∈ Subgroup.zpowers p)
    (h₂ : c₂ * (c₁ * (η₂ : 𝕜ˣ) ^ a)⁻¹ ∈ Subgroup.zpowers p) : η₁ = η₂ := by
  obtain ⟨k₁, hk₁⟩ := h₁; obtain ⟨k₂, hk₂⟩ := h₂
  dsimp only at hk₁ hk₂
  have hrel : (η₂ : 𝕜ˣ) ^ a * ((η₁ : 𝕜ˣ) ^ a)⁻¹ = p ^ (k₁ - k₂) := by
    rw [zpow_sub, hk₁, hk₂]
    simp only [mul_inv, inv_inv]
    calc (η₂ : 𝕜ˣ) ^ a * ((η₁ : 𝕜ˣ) ^ a)⁻¹
        = (c₂ * c₂⁻¹) * (c₁ * c₁⁻¹) * ((η₂ : 𝕜ˣ) ^ a * ((η₁ : 𝕜ˣ) ^ a)⁻¹) := by simp
      _ = _ := by simp only [mul_assoc, mul_left_comm, mul_comm]
  have hpowr : q ^ (k₁ - k₂) = 1 := by
    have h1 := congrArg (· ^ (r : ℕ)) hrel
    rw [mul_pow, inv_pow, ← zpow_natCast (p ^ (k₁ - k₂)), ← zpow_mul, mul_comm (k₁ - k₂),
      zpow_mul, zpow_natCast, hp, rootsOfUnity_zpow_pow_eq_one η₁ a,
      rootsOfUnity_zpow_pow_eq_one η₂ a, inv_one, mul_one] at h1
    exact h1.symm
  have hk : k₁ - k₂ = 0 := injective_zpow_iff_not_isOfFinOrder.mpr hq
    (hpowr.trans (zpow_zero q).symm)
  rw [hk, zpow_zero] at hrel
  have hinj (η : rootsOfUnity (r : ℕ) 𝕜) :
      ((η : 𝕜ˣ) ^ a) ^ Int.gcdA a (r : ℕ) = (η : 𝕜ˣ) := by
    rw [← zpow_mul, mul_comm, zpow_mul]
    exact zpow_gcdA_zpow hcop ((mem_rootsOfUnity _ _).mp η.property)
  exact Subtype.ext ((hinj η₁).symm.trans <|
    (congrArg (· ^ Int.gcdA a (r : ℕ)) (eq_of_mul_inv_eq_one hrel).symm).trans (hinj η₂))

end TauCeti
