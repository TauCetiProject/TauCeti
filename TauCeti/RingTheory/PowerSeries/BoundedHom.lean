/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import TauCeti.RingTheory.Huber.Bounded
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.RingTheory.PowerSeries.Adic.Hom

/-!
# Bounded homomorphisms out of power series

A uniformly norm-bounded ring homomorphism from a power-series ring that sends the variable
inside the open unit ball is determined by its values on constants and the variable.
The same conclusion holds for maps to a ring with Hausdorff additive group topology
if both ranges are bounded in the sense of Huber and the common image of the variable
is topologically nilpotent.

## Main results

* `RingHom.ext_powerSeries_of_bounded` treats uniformly norm-bounded maps.
* `RingHom.ext_powerSeries_of_isBounded` treats maps with bounded ranges without a norm.

## References

* The bounded-range argument uses `RingHom.powerSeries_sub_eq_pow_mul_shift`.
* AI assistance: OpenAI Codex (gpt-6.2-sol, medium).
-/

public section

open PowerSeries Filter Topology

namespace RingHom

/-- Uniformly bounded homomorphisms out of a power-series ring agree if they agree on constants
and send the variable to the same element of norm less than one. -/
theorem ext_powerSeries_of_bounded {R K : Type*} [Semiring R] [NormedRing K]
    (φ ψ : R⟦X⟧ →+* K) (hφ : ∃ M : ℝ, ∀ f, ‖φ f‖ ≤ M)
    (hψ : ∃ M : ℝ, ∀ f, ‖ψ f‖ ≤ M) (hC : ∀ r, φ (C r) = ψ (C r))
    (hX : φ X = ψ X) (hq : ‖φ X‖ < 1) : φ = ψ := by
  obtain ⟨M, hM⟩ := hφ
  obtain ⟨N, hN⟩ := hψ
  ext f
  have hbound (n : ℕ) : ‖φ f - ψ f‖ ≤ ‖φ X‖ ^ (n + 1) * (M + N) := by
    rw [powerSeries_sub_eq_pow_mul_shift hC hX f (n + 1)]
    exact (norm_mul_le _ _).trans (mul_le_mul
      (norm_pow_le' _ (Nat.succ_pos n)) ((norm_sub_le _ _).trans (add_le_add (hM _) (hN _)))
      (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
  have hz := squeeze_zero (fun _ ↦ norm_nonneg (φ f - ψ f)) hbound
    (by simpa using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq).comp
        (tendsto_add_atTop_nat 1)).mul_const (M + N))
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hz))

/-- Two homomorphisms from a power series ring into a ring with Hausdorff additive group
topology agree if their ranges are bounded, they agree on constants and on `X`, and the
common image of `X` is topologically nilpotent. -/
theorem ext_powerSeries_of_isBounded {R B : Type*} [Semiring R] [Ring B]
    [TopologicalSpace B] [IsTopologicalAddGroup B] [T2Space B] (p q : R⟦X⟧ →+* B)
    (hp : TauCeti.Huber.IsBounded (Set.range p)) (hq : TauCeti.Huber.IsBounded (Set.range q))
    (hC : ∀ r, p (C r) = q (C r)) (hX : p X = q X)
    (ht : IsTopologicallyNilpotent (p X)) : p = q := by
  apply RingHom.ext
  intro b
  let tail (n : ℕ) : R⟦X⟧ := PowerSeries.mk fun i ↦ coeff (i + n) b
  have h₁ := hp.tendsto_mul (a := fun n : ℕ ↦ p X ^ n) (b := fun n ↦ p (tail n))
    (l := atTop) ht (Eventually.of_forall fun n ↦ Set.mem_range_self (tail n))
  have h₂ := hq.tendsto_mul (a := fun n : ℕ ↦ p X ^ n) (b := fun n ↦ q (tail n))
    (l := atTop) ht (Eventually.of_forall fun n ↦ Set.mem_range_self (tail n))
  have heq (n : ℕ) : p b - q b = p X ^ n * p (tail n) - p X ^ n * q (tail n) := by
    rw [← mul_sub]
    exact RingHom.powerSeries_sub_eq_pow_mul_shift hC hX b n
  apply sub_eq_zero.mp
  have hz : Tendsto (fun n ↦ p X ^ n * p (tail n) - p X ^ n * q (tail n)) atTop (𝓝 0) := by
    simpa only [sub_zero] using h₁.sub h₂
  exact tendsto_nhds_unique_of_forall tendsto_const_nhds hz heq

end RingHom
