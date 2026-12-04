/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Finiteness.Nilpotent
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.Ring

/-!
# Bounded denominators under a specialization map

Given an A-algebra B, a ring homomorphism θ : B →+* K killing ξ : B, a finite A-module
M with O : M →ₗ[A] B, and e : B associated to ξ ^ m, we establish uniform denominator
bounds for elements z : B with e * z ∈ Set.range O.

## Main results

* TauCeti.exists_pow_smul_mem_of_forall_exists: uniform power clearing on a finite module.
* TauCeti.exists_mul_range_comp_algebraMap: core denominator-clearing identity under θ.
* TauCeti.exists_ne_zero_map_mul_mem_range: nonzero multiplier κ : B into θ ∘ algebraMap.
* TauCeti.exists_ne_zero_norm_map_mul_le_of_tower: two-step tower A → B⁺ → B norm bound.
* TauCeti.exists_ne_zero_norm_map_mul_le_tensorProduct: specialization to TensorProduct O₀ A R.

## Provenance

Adapted and generalized from New.Period.exists_norm_thetaBdR_mul_le in
src/Lib/PadicHodge/Limit/TraceLimit.lean of grh-lean
(https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti

section UniformClearing

variable {A M B : Type*} [CommRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
  [AddCommGroup B] [Module A B]

/-- If every O y on a finite A-module M is carried into a submodule N by some power of
π : A, then a single power π ^ c works uniformly for all y : M. -/
theorem exists_pow_smul_mem_of_forall_exists (O : M →ₗ[A] B) (N : Submodule A B) (π : A)
    (h : ∀ y : M, ∃ l : ℕ, π ^ l • O y ∈ N) : ∃ c : ℕ, ∀ y : M, π ^ c • O y ∈ N := by
  have hnil : IsNilpotent (algebraMap A (Module.End A (M ⧸ N.comap O)) π) := by
    refine Module.End.isNilpotent_iff_of_finite.mpr fun q ↦
      Submodule.Quotient.induction_on _ q fun y ↦ ?_
    obtain ⟨l, hl⟩ := h y
    refine ⟨l, ?_⟩
    rw [← map_pow, Module.algebraMap_end_apply, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, map_smul]
    exact hl
  obtain ⟨c, hc⟩ := hnil
  refine ⟨c, fun y ↦ ?_⟩
  have hy : (algebraMap A (Module.End A (M ⧸ N.comap O)) π ^ c) (Submodule.Quotient.mk y) = 0 := by
    rw [hc, LinearMap.zero_apply]
  rw [← map_pow, Module.algebraMap_end_apply, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, map_smul] at hy
  exact hy

end UniformClearing

section Core

variable {A B K M : Type*} [CommRing A] [CommRing B] [Algebra A B] [CommRing K]
  [AddCommGroup M] [Module A M] [Module.Finite A M]

/-- Core bounded-denominator identity under θ : B →+* K with θ ξ = 0: given O : M →ₗ[A] B,
Associated (ξ ^ m) e, pointwise π-power approximation modulo A + ξ ^ (m + 1) B, and
π ^ k-absorption of ξ ^ m-quotients, there exist c : ℕ and δ : Bˣ with ξ ^ m * δ = e
such that θ (π ^ k * (δ * π ^ c) * z) lies in Set.range (θ ∘ algebraMap A B). -/
theorem exists_mul_range_comp_algebraMap (θ : B →+* K) (O : M →ₗ[A] B)
    {ξ e : B} (hθξ : θ ξ = 0) (π : A) {m k : ℕ} (he : Associated (ξ ^ m) e)
    (h_approx : ∀ y : M, ∃ l : ℕ, ∃ a : A, ∃ v : B,
      π ^ l • O y = algebraMap A B a + ξ ^ (m + 1) * v)
    (h_absorb : ∀ (a : A) (q : B), algebraMap A B a = ξ ^ m * q →
      ∃ a' : A, algebraMap A B (π ^ k) * q = algebraMap A B a') :
    ∃ (c : ℕ) (δ : Bˣ), ξ ^ m * (δ : B) = e ∧
      ∀ {z : B} {y : M}, O y = e * z →
        ∃ a : A, θ (algebraMap A B (π ^ k) * ((δ : B) * algebraMap A B (π ^ c)) * z) =
          θ (algebraMap A B a) := by
  let N : Submodule A B :=
    (Algebra.linearMap A B).range ⊔ (LinearMap.mulLeft A (ξ ^ (m + 1))).range
  obtain ⟨c, hc⟩ := exists_pow_smul_mem_of_forall_exists O N π fun y ↦ by
    obtain ⟨l, a, v, hl⟩ := h_approx y
    exact ⟨l, hl ▸ Submodule.add_mem_sup ⟨a, rfl⟩ ⟨v, rfl⟩⟩
  obtain ⟨δ, hδ⟩ := he
  refine ⟨c, δ, hδ, fun {z y} hy ↦ ?_⟩
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨v, rfl⟩, hav⟩ := Submodule.mem_sup.mp (hc y)
  have hq : algebraMap A B a = ξ ^ m * ((δ : B) * (algebraMap A B (π ^ c) * z) - ξ * v) := by
    rw [Algebra.linearMap_apply, LinearMap.mulLeft_apply, hy, Algebra.smul_def, ← hδ] at hav
    rw [eq_sub_of_add_eq hav]; ring
  obtain ⟨a', ha'⟩ := h_absorb a _ hq
  refine ⟨a', ?_⟩
  have hθ := congrArg θ ha'
  simp only [map_mul, map_sub, hθξ, zero_mul, sub_zero, mul_assoc] at hθ ⊢
  exact hθ

/-- Existence of κ : B with θ κ ≠ 0 sending every z with O y = e * z into
Set.range (θ ∘ algebraMap A B). -/
theorem exists_ne_zero_map_mul_mem_range [NoZeroDivisors K] [Nontrivial K]
    (θ : B →+* K) (O : M →ₗ[A] B) {ξ e : B} (hθξ : θ ξ = 0) {π : A}
    (hπ : θ (algebraMap A B π) ≠ 0) {m k : ℕ} (he : Associated (ξ ^ m) e)
    (h_approx : ∀ y : M, ∃ l : ℕ, ∃ a : A, ∃ v : B,
      π ^ l • O y = algebraMap A B a + ξ ^ (m + 1) * v)
    (h_absorb : ∀ (a : A) (q : B), algebraMap A B a = ξ ^ m * q →
      ∃ a' : A, algebraMap A B (π ^ k) * q = algebraMap A B a') :
    ∃ κ : B, θ κ ≠ 0 ∧ ∀ {z : B} {y : M}, O y = e * z →
      ∃ a : A, θ (κ * z) = θ (algebraMap A B a) := by
  obtain ⟨c, δ, _, hmem⟩ := exists_mul_range_comp_algebraMap θ O hθξ π he h_approx h_absorb
  refine ⟨algebraMap A B (π ^ k) * ((δ : B) * algebraMap A B (π ^ c)), ?_, hmem⟩
  simp only [map_mul, map_pow]
  exact mul_ne_zero (pow_ne_zero k hπ)
    (mul_ne_zero (δ.map θ.toMonoidHom).ne_zero (pow_ne_zero c hπ))

end Core

section TowerAndNorm

variable {A BPlus B K M : Type*} [CommRing A] [CommRing BPlus] [CommRing B]
  [Algebra A BPlus] [Algebra BPlus B] [Algebra A B] [IsScalarTower A BPlus B]
  [SeminormedCommRing K] [NoZeroDivisors K] [Nontrivial K]
  [AddCommGroup M] [Module A M] [Module.Finite A M]

/-- Two-step tower norm bound (A_max → B⁺ → B_dR⁺ → ℂ_p): descending ξ ^ m-divisibility from
B to BPlus via regularity of ξ in B yields κ : B with θ κ ≠ 0 and ‖θ (κ * z)‖ ≤ 1. -/
theorem exists_ne_zero_norm_map_mul_le_of_tower (θ : B →+* K) (O : M →ₗ[A] B)
    {ξ : BPlus} (hξ_reg : IsRegular (algebraMap BPlus B ξ)) (hθξ : θ (algebraMap BPlus B ξ) = 0)
    {π : A} (hπ : θ (algebraMap A B π) ≠ 0) {m k : ℕ} {e : B}
    (he : Associated ((algebraMap BPlus B ξ) ^ m) e)
    (h_approx : ∀ y : M, ∃ l : ℕ, ∃ a : A, ∃ v : B,
      π ^ l • O y = algebraMap A B a + (algebraMap BPlus B ξ) ^ (m + 1) * v)
    (h_dvd : ∀ a : A, (algebraMap BPlus B ξ) ^ m ∣ algebraMap A B a → ξ ^ m ∣ algebraMap A BPlus a)
    (h_absorb : ∀ (a : A) (a' : BPlus), algebraMap A BPlus a = ξ ^ m * a' →
      ∃ a'' : A, algebraMap A BPlus (π ^ k) * a' = algebraMap A BPlus a'')
    (hA : ∀ a : A, ‖θ (algebraMap A B a)‖ ≤ 1) :
    ∃ κ : B, θ κ ≠ 0 ∧ ∀ {z : B} {y : M}, O y = e * z → ‖θ (κ * z)‖ ≤ 1 := by
  obtain ⟨κ, hκ, hmem⟩ := exists_ne_zero_map_mul_mem_range θ O hθξ hπ he h_approx fun a q hq ↦ by
    obtain ⟨a', ha'⟩ := h_dvd a ⟨q, hq⟩
    have hq_eq : algebraMap BPlus B a' = q := (hξ_reg.pow m).left (by
      dsimp only
      rw [← map_pow, ← map_mul, ← ha', ← IsScalarTower.algebraMap_apply A BPlus B, hq, map_pow])
    obtain ⟨a'', ha''⟩ := h_absorb a a' ha'
    refine ⟨a'', ?_⟩
    rw [← hq_eq, IsScalarTower.algebraMap_apply A BPlus B (π ^ k), ← map_mul, ha'',
      ← IsScalarTower.algebraMap_apply A BPlus B]
  exact ⟨κ, hκ, fun hy ↦ by obtain ⟨a, ha⟩ := hmem hy; exact ha ▸ hA a⟩

/-- Tensor-product specialization of exists_ne_zero_norm_map_mul_le_of_tower for a finite
O₀-module R and O : TensorProduct O₀ A R →ₗ[A] B. -/
theorem exists_ne_zero_norm_map_mul_le_tensorProduct {O₀ R : Type*} [CommRing O₀] [Algebra O₀ A]
    [AddCommGroup R] [Module O₀ R] [Module.Finite O₀ R]
    (θ : B →+* K) (O : TensorProduct O₀ A R →ₗ[A] B)
    {ξ : BPlus} (hξ_reg : IsRegular (algebraMap BPlus B ξ)) (hθξ : θ (algebraMap BPlus B ξ) = 0)
    {π : A} (hπ : θ (algebraMap A B π) ≠ 0) {m k : ℕ} {e : B}
    (he : Associated ((algebraMap BPlus B ξ) ^ m) e)
    (h_approx : ∀ y : TensorProduct O₀ A R, ∃ l : ℕ, ∃ a : A, ∃ v : B,
      π ^ l • O y = algebraMap A B a + (algebraMap BPlus B ξ) ^ (m + 1) * v)
    (h_dvd : ∀ a : A, (algebraMap BPlus B ξ) ^ m ∣ algebraMap A B a → ξ ^ m ∣ algebraMap A BPlus a)
    (h_absorb : ∀ (a : A) (a' : BPlus), algebraMap A BPlus a = ξ ^ m * a' →
      ∃ a'' : A, algebraMap A BPlus (π ^ k) * a' = algebraMap A BPlus a'')
    (hA : ∀ a : A, ‖θ (algebraMap A B a)‖ ≤ 1) :
    ∃ κ : B, θ κ ≠ 0 ∧ ∀ {z : B} {y : TensorProduct O₀ A R}, O y = e * z → ‖θ (κ * z)‖ ≤ 1 :=
  exists_ne_zero_norm_map_mul_le_of_tower θ O hξ_reg hθξ hπ he h_approx h_dvd h_absorb hA

end TowerAndNorm

end TauCeti
