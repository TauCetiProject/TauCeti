/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.Algebra.Group.Coprime
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Int.GCD

/-!
# Lifting power relations modulo a cyclic subgroup

Bézout's identity inverts a power coprime to the order of a root of unity.
-/

public section

namespace TauCeti

variable {𝕜 : Type*} [CommRing 𝕜]

/-- Raising an integral power commutes with the given natural power. -/
theorem zpow_pow_eq_of_pow_eq {G : Type*} [Group G] {p q : G} {r : ℕ}
    (hp : p ^ r = q) (k : ℤ) : (p ^ k) ^ r = q ^ k := by
  rw [← zpow_natCast, zpow_comm, zpow_natCast, hp]

private theorem isCoprime_natCast_of_natAbs {a : ℤ} {n : ℕ} (h : Nat.Coprime a.natAbs n) :
    IsCoprime a (n : ℤ) :=
  Int.isCoprime_iff_nat_coprime.mpr (by simpa using h)

/-- A power relation modulo a cyclic subgroup lifts up to an `r`-th root of unity. -/
theorem exists_rootsOfUnity_zpow_of_pow_mem_zpowers (r : ℕ+) {q p : 𝕜ˣ}
    (hp : p ^ (r : ℕ) = q) {a : ℤ} (hcop : Nat.Coprime a.natAbs (r : ℕ))
    {c₁ c₂ : 𝕜ˣ} (hc : c₂ ^ (r : ℕ) * (c₁ ^ (r : ℕ))⁻¹ ∈ Subgroup.zpowers q) :
    ∃ (η : rootsOfUnity (r : ℕ) 𝕜) (k : ℤ), c₂ = c₁ * p ^ k * (η : 𝕜ˣ) ^ a := by
  obtain ⟨k, hk⟩ := hc
  dsimp only at hk
  let ζ : rootsOfUnity (r : ℕ) 𝕜 :=
    ⟨c₂ * c₁⁻¹ * p ^ (-k), (mem_rootsOfUnity (r : ℕ) _).mpr <| by
      rw [mul_pow, mul_pow, inv_pow, zpow_pow_eq_of_pow_eq hp, zpow_neg, hk]
      simp [mul_assoc, mul_left_comm]⟩
  have hI := isCoprime_natCast_of_natAbs hcop
  obtain ⟨v, hv⟩ := hI.exists_zpow_zpow_eq_of_zpow_eq_one (G := 𝕜ˣ)
  refine ⟨ζ ^ v, k, ?_⟩
  have hηa : ((ζ ^ v : rootsOfUnity (r : ℕ) 𝕜) : 𝕜ˣ) ^ a = (ζ : 𝕜ˣ) := by
    rw [Subgroup.coe_zpow, ← zpow_mul, mul_comm, zpow_mul]
    exact hv _ (by rw [zpow_natCast]; exact ζ.property)
  rw [hηa]; dsimp only [ζ]
  rw [zpow_neg, mul_comm c₂ c₁⁻¹, mul_assoc, mul_left_comm (p ^ k), ← mul_assoc c₁,
    mul_inv_cancel]
  simp

/-- For an infinite-order generator the root of unity in the lift is unique. -/
theorem rootsOfUnity_eq_of_coprime_of_mem_zpowers (r : ℕ+) {q p : 𝕜ˣ} (hp : p ^ (r : ℕ) = q)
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
    rw [mul_pow, inv_pow, zpow_pow_eq_of_pow_eq hp,
      (mem_rootsOfUnity _ _).mp (zpow_mem η₁.property a),
      (mem_rootsOfUnity _ _).mp (zpow_mem η₂.property a), inv_one, mul_one] at h1
    exact h1.symm
  have hk : k₁ - k₂ = 0 := injective_zpow_iff_not_isOfFinOrder.mpr hq
    (hpowr.trans (zpow_zero q).symm)
  rw [hk, zpow_zero] at hrel
  have hI := isCoprime_natCast_of_natAbs hcop
  exact Subtype.ext (hI.eq_of_zpow_eq_zpow (eq_of_mul_inv_eq_one hrel).symm
    (by rw [zpow_natCast, zpow_natCast, (mem_rootsOfUnity _ _).mp η₁.property,
      (mem_rootsOfUnity _ _).mp η₂.property]))

end TauCeti
