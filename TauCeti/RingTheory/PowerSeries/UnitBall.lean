/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Analysis.Normed.Ring.UnitBall

/-!
# Power series over the closed unit ball

Let `K` be an ultrametric normed field, with closed unit ball `K⁰ = Subring.unitClosedBall K`.
A power series over `K` whose coefficients are close to those of a power series `M` over `K⁰`
lifts to `K⁰`, congruently to `M`.

## Main results

* `TauCeti.exists_map_eq_and_C_dvd_sub_of_norm_coeff_le`: if every coefficient of `F - M` has
  norm at most `‖π‖`, with `π ∈ K⁰`, then `F` lifts to `G` over `K⁰` with `C π ∣ G - M`.

## Provenance

* Extracted from the coefficient calculation of
  `New.CMLattice.exists_seriesToCp_eq_exponentSeries_of_ramified` in
  `grh/src/New/Derivatives/FormalGroup/Exponent.lean` of
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207)
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
* Ports the approach of @sqrt-of-2,
  [Tau Ceti PR #49061](https://github.com/TauCetiProject/TauCeti/pull/49061).
-/

public section

open PowerSeries

namespace TauCeti

/-- **Lifting an approximation to the closed unit ball.** If every coefficient of `F - M.map ι`
has norm at most `‖π‖`, where `ι` is the inclusion of the closed unit ball of `K` and `π` lies in
it, then `F` lifts to a power series `G` over the closed unit ball with `C π ∣ G - M`. -/
theorem exists_map_eq_and_C_dvd_sub_of_norm_coeff_le {K : Type*} [NormedField K]
    [IsUltrametricDist K]
    {π : Subring.unitClosedBall K} {M : (Subring.unitClosedBall K)⟦X⟧} {F : K⟦X⟧}
    (h : ∀ n, ‖coeff n (F - M.map (Subring.unitClosedBall K).subtype)‖ ≤ ‖(π : K)‖) :
    ∃ G : (Subring.unitClosedBall K)⟦X⟧, G.map (Subring.unitClosedBall K).subtype = F ∧
      C π ∣ G - M := by
  rcases eq_or_ne (π : K) 0 with hπ | hπ
  · refine ⟨M, ext fun n ↦ ?_, by simp⟩
    have hn := h n
    rw [hπ, norm_zero, norm_le_zero_iff, map_sub, sub_eq_zero] at hn
    exact hn.symm
  -- Lift the quotient of the error by `π`, so the correction is visibly a multiple of `C π`.
  let E := (π : K)⁻¹ • (F - M.map (Subring.unitClosedBall K).subtype)
  have hE (n : ℕ) : coeff n E ∈ Subring.unitClosedBall K := by
    rw [Subring.mem_unitClosedBall, coeff_smul, smul_eq_mul, norm_mul, norm_inv, inv_mul_eq_div,
      div_le_one (norm_pos_iff.mpr hπ)]
    exact h n
  let Q := E.toSubring (Subring.unitClosedBall K) hE
  refine ⟨M + C π * Q, ?_, ⟨Q, by rw [add_comm M, add_sub_cancel_right]⟩⟩
  simp only [Q, map_add, map_mul, map_C, map_toSubring]
  simp [E, ← smul_eq_C_mul, smul_smul, hπ]

end TauCeti
