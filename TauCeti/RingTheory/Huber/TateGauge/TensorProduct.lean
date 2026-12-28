/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.Huber.TateGauge.Basic

/-!
# Tate gauges on tensor products

The Tate gauge of a subring `A₀` and a unit `ϖ` is a ring seminorm (`TauCeti.Huber.tateSeminorm`)
when `ϖ` lies in `A₀` and a power of `ϖ` moves each element of the ring into `A₀`. For a tensor
product of algebras, this file reduces the second condition to the two factors.

## Main results

* `TauCeti.Huber.exists_zpow_mul_mem_tensorProduct`: if `ϖ` lies in `A₀`, and powers of `ϖ` move
  each `b ⊗ₜ 1` and each `1 ⊗ₜ c` into `A₀`, then a power of `ϖ` moves each element of `B ⊗[R] C`
  into `A₀`.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §2.4 and Remark 2.4.4, for the gauge.
-/

public section

open scoped TensorProduct

namespace TauCeti.Huber

variable {R B C : Type*} [CommSemiring R] [CommRing B] [CommSemiring C] [Algebra R B] [Algebra R C]
  {A₀ : Subring (B ⊗[R] C)} {ϖ : (B ⊗[R] C)ˣ}

/-- Let `ϖ ∈ A₀`. If powers of `ϖ` move each `b ⊗ₜ 1` and each `1 ⊗ₜ c` into `A₀`, then a power of
`ϖ` moves each element of the tensor product into `A₀`. -/
theorem exists_zpow_mul_mem_tensorProduct (hϖ : (ϖ : B ⊗[R] C) ∈ A₀)
    (hB : ∀ b : B, ∃ n : ℤ, ((ϖ ^ n : (B ⊗[R] C)ˣ) : B ⊗[R] C) * (b ⊗ₜ 1) ∈ A₀)
    (hC : ∀ c : C, ∃ n : ℤ, ((ϖ ^ n : (B ⊗[R] C)ˣ) : B ⊗[R] C) * (1 ⊗ₜ c) ∈ A₀)
    (x : B ⊗[R] C) : ∃ n : ℤ, ((ϖ ^ n : (B ⊗[R] C)ˣ) : B ⊗[R] C) * x ∈ A₀ := by
  induction x with
  | tmul b c =>
    obtain ⟨m, hm⟩ := hB b
    obtain ⟨n, hn⟩ := hC c
    have hbc : b ⊗ₜ[R] c = (b ⊗ₜ[R] (1 : C)) * ((1 : B) ⊗ₜ[R] c) := by simp
    refine ⟨m + n, ?_⟩
    rw [hbc, zpow_add, Units.val_mul, mul_mul_mul_comm]
    exact mul_mem hm hn
  | add x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨-min (-m) (-n), ?_⟩
    rw [mul_add]
    exact add_mem (zpow_neg_mul_mem_of_le hϖ (min_le_left _ _) (by rwa [neg_neg]))
      (zpow_neg_mul_mem_of_le hϖ (min_le_right _ _) (by rwa [neg_neg]))

end TauCeti.Huber
