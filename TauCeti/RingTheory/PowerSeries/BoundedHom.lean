/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.RingTheory.PowerSeries.Adic.Hom

/-!
# Bounded homomorphisms out of power series

A uniformly norm-bounded ring homomorphism from a power-series ring that sends the variable
inside the open unit ball is determined by its values on constants and the variable.
-/

public section

open PowerSeries Filter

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

end RingHom
