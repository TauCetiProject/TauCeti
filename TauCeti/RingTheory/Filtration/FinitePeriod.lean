/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Filtration

/-!
# Endomorphisms of invertible finite period and the ideal-adic filtration

If `T ^ n = 1`, the geometric sum of `T` annihilates the image of `T - 1`. When `T` is the
identity modulo an ideal `I`, `n - (1 + T + ⋯ + T ^ (n - 1))` raises the `I`-adic filtration.
On the image of `T - 1` this endomorphism is multiplication by `n`, so if `n` is invertible,
the image belongs to every step of the filtration. In particular any scalar-valued evaluation
over a Noetherian local ring is fixed by `T` if `T` is the identity modulo the maximal ideal.
-/

public section

open LinearMap

universe u v

namespace Module.End

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- In a finite-period endomorphism congruent to the identity modulo an ideal, the discrepancy
lies in every step of the ideal-adic filtration if the period is a unit. -/
theorem sub_mem_pow_smul_top_of_pow_eq_one (I : Ideal R) (T : Module.End R M) {n : ℕ}
    (hn : IsUnit (n : R)) (hper : T ^ n = 1)
    (hmod : ∀ x, T x - x ∈ I • (⊤ : Submodule R M)) (x : M) (k : ℕ) :
    T x - x ∈ I ^ k • (⊤ : Submodule R M) := by
  let S : Module.End R M := ∑ i ∈ Finset.range n, T ^ i
  let D : Module.End R M := (n : R) • 1 - S
  have hS : S * (T - 1) = 0 := by
    change (∑ i ∈ Finset.range n, T ^ i) * (T - 1) = 0
    rw [geom_sum_mul, hper, sub_self]
  have hpow (i : ℕ) (y : M) : (T ^ i) y - y ∈ I • (⊤ : Submodule R M) := by
    induction i with
    | zero => simp
    | succ i hi =>
      rw [pow_succ', mul_apply_eq_comp, ← sub_add_sub_cancel (T ((T ^ i) y)) ((T ^ i) y) y]
      exact Submodule.add_mem _ (hmod _) hi
  have hD (y : M) : D y ∈ I • (⊤ : Submodule R M) := by
    have heq : D y = ∑ i ∈ Finset.range n, (y - (T ^ i) y) := by
      simp [D, S, Finset.sum_sub_distrib, nsmul_eq_mul, Nat.cast_smul_eq_nsmul]
    rw [heq]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    simpa only [neg_sub] using Submodule.neg_mem _ (hpow i y)
  have hDy : D (T x - x) = (n : R) • (T x - x) := by
    have hsx := congrArg (fun F : Module.End R M ↦ F x) hS
    change S ((T - 1) x) = 0 at hsx
    change S (T x - x) = 0 at hsx
    simp [D, hsx]
  induction k with
  | zero => simp
  | succ k hk =>
    have hmap : (I ^ k • (⊤ : Submodule R M)).map D ≤ I ^ (k + 1) • ⊤ := by
      rw [Submodule.map_smul'', pow_succ, ← Ideal.smul_eq_mul, Submodule.smul_assoc]
      exact smul_le_smul_left (I ^ k) (Submodule.map_le_iff_le_comap.mpr fun y _ ↦ hD y)
    have hmem := hmap (Submodule.mem_map_of_mem hk)
    rw [hDy] at hmem
    obtain ⟨u, hu⟩ := hn
    have hcancel := Submodule.smul_mem (I ^ (k + 1) • (⊤ : Submodule R M)) (↑u⁻¹ : R) hmem
    rwa [← mul_smul, ← hu, Units.inv_mul, one_smul] at hcancel

variable [IsLocalRing R] [IsNoetherianRing R]

/-- An endomorphism of invertible period that is the identity modulo the maximal ideal is
invisible to scalar-valued linear evaluations. The module carrying the endomorphism may be
infinitely generated. -/
theorem comp_eq_of_pow_eq_one_of_sub_mem_maximalIdeal_smul_top
    (T : Module.End R M) {n : ℕ} (hn : IsUnit (n : R)) (hper : T ^ n = 1)
    (hmod : ∀ x, T x - x ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M))
    (e : M →ₗ[R] R) : e.comp T = e := by
  ext x
  let I := IsLocalRing.maximalIdeal R
  have hx : e (T x - x) ∈ ⨅ k : ℕ, I ^ k := by
    refine Ideal.mem_iInf.mpr fun k ↦ ?_
    have hk : T x - x ∈ I ^ k • (⊤ : Submodule R M) :=
      sub_mem_pow_smul_top_of_pow_eq_one I T hn hper hmod x k
    have hk' := Submodule.smul_top_le_comap_smul_top (I ^ k) e hk
    change e (T x - x) ∈ I ^ k • (⊤ : Submodule R R) at hk'
    rwa [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one] at hk'
  rw [I.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal.isMaximal R).ne_top] at hx
  simpa only [comp_apply, map_sub, Submodule.mem_bot, sub_eq_zero] using hx

end Module.End
