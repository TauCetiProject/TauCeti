/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Regular.RegularSequence

import TauCeti.RingTheory.PowerSeries.Dvd
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.Regular.PrimePair
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Regular sequences of power series

Let `R` be a commutative ring. Since `R⟦X⟧ ⧸ (X)` is `R`, a sequence `X, f₁, …, fₙ` in `R⟦X⟧` is
weakly regular if and only if the constant coefficients of `f₁, …, fₙ` form a weakly regular
sequence in `R` (`PowerSeries.isWeaklyRegular_X_cons_iff`). For example, `(X, p)` is a weakly
regular pair in `ℤ_p⟦X⟧`.

For pairs beginning with a constant series, weak regularity of `[p, constantCoeff f]` in `R`
implies weak regularity of `[C p, f]` in `R⟦X⟧` (`PowerSeries.isWeaklyRegular_C_of_constantCoeff`).
-/

public section

namespace PowerSeries

open Ideal RingTheory.Sequence

variable {R : Type*} [CommRing R]

/-- The sequence `X, f₁, …, fₙ` is weakly regular in `R⟦X⟧` if and only if the constant coefficients
of `f₁, …, fₙ` form a weakly regular sequence in `R`. -/
theorem isWeaklyRegular_X_cons_iff {rs : List R⟦X⟧} :
    IsWeaklyRegular R⟦X⟧ (X :: rs) ↔ IsWeaklyRegular R (rs.map constantCoeff) := by
  have hX : IsSMulRegular R⟦X⟧ (X : R⟦X⟧) := X_mul_injective
  let e := (quotientSpanXAlgEquiv R R).toRingEquiv
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.of_ringEquiv_symm e
  rw [TauCeti.isWeaklyRegular_cons_iff_isWeaklyRegular_quotient, and_iff_right hX,
    e.toSemilinearEquiv.isWeaklyRegular_congr']
  simp [e, Function.comp_def]

variable {f : R⟦X⟧} {p ξ : R}

/-- A series with regular constant coefficient forms a weakly regular pair with `X`. -/
theorem isWeaklyRegular_X_of_constantCoeff (hf : IsSMulRegular R (constantCoeff f)) :
    IsWeaklyRegular R⟦X⟧ [X, f] := by
  rw [isWeaklyRegular_X_cons_iff, List.map_singleton, isWeaklyRegular_singleton_iff]
  exact hf

/-- If `[p, constantCoeff f]` is weakly regular in `R`, then `[C p, f]` is weakly regular
in `R⟦X⟧`. -/
theorem isWeaklyRegular_C_of_constantCoeff (hf : constantCoeff f = ξ)
    (h : IsWeaklyRegular R [p, ξ]) : IsWeaklyRegular R⟦X⟧ [C p, f] := by
  refine isWeaklyRegular_pair_of_dvd_mul_left
    (isSMulRegular_C_iff.mpr ((isWeaklyRegular_cons_iff R p [ξ]).mp h).1) fun g hg ↦ ?_
  rw [C_dvd_iff_map_mk_eq_zero, map_mul] at hg
  rw [C_dvd_iff_map_mk_eq_zero]
  have hξ : IsSMulRegular (R ⧸ span {p}) ξ := by
    have hr := h.isSMulRegular_quotient_pow_smul_top_left 1
    rwa [pow_one, smul_eq_mul, mul_top] at hr
  have hr : IsRegular (constantCoeff (map (Ideal.Quotient.mk (span {p})) f)) := by
    rw [constantCoeff_map, hf, ← isLeftRegular_iff_isRegular, isLeftRegular_iff,
      ← Ideal.Quotient.algebraMap_eq, isSMulRegular_algebraMap_iff]
    exact hξ
  exact (isRegular_of_isRegular_constantCoeff hr).left.isSMulRegular.right_eq_zero_of_smul hg

end PowerSeries
