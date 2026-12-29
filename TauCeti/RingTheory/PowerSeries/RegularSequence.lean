/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Regular.RegularSequence

import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# The variable of a power series ring followed by constants as a regular sequence

Let `R` be a commutative ring. Since `R⟦X⟧ ⧸ (X)` is `R`, a sequence `X, r₁, …, rₙ` in `R⟦X⟧` with
constants `rᵢ ∈ R` is weakly regular if and only if `r₁, …, rₙ` is weakly regular in `R`, and the
ideal `(X, c)` is proper if and only if `c` is not a unit of `R`. For example, `(X, p)` is a weakly
regular pair generating a proper ideal of `ℤ_p⟦X⟧`.

## Main results

* `PowerSeries.isWeaklyRegular_X_cons_map_C_iff`: weak regularity of `X, r₁, …, rₙ`.
* `PowerSeries.span_X_C_eq_top_iff`: `(X, c)` is the unit ideal if and only if `c` is a unit.
-/

public section

namespace PowerSeries

open RingTheory.Sequence

variable {R : Type*} [CommRing R]

/-- The sequence `X, r₁, …, rₙ` is weakly regular in `R⟦X⟧` if and only if `r₁, …, rₙ` is weakly
regular in `R`. -/
theorem isWeaklyRegular_X_cons_map_C_iff {rs : List R} :
    IsWeaklyRegular R⟦X⟧ (X :: rs.map C) ↔ IsWeaklyRegular R rs := by
  have hX : IsSMulRegular R⟦X⟧ (X : R⟦X⟧) := X_mul_injective
  let e := (quotientSpanXAlgEquiv R R).toRingEquiv
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.of_ringEquiv_symm e
  rw [TauCeti.isWeaklyRegular_cons_iff_isWeaklyRegular_quotient, and_iff_right hX,
    e.toSemilinearEquiv.isWeaklyRegular_congr']
  simp [e, Function.comp_def]

/-- The ideal `(X, c)` of `R⟦X⟧`, for a constant `c`, is the unit ideal if and only if `c` is a unit
of `R`. -/
theorem span_X_C_eq_top_iff {c : R} : Ideal.span {X, C c} = ⊤ ↔ IsUnit c := by
  refine ⟨fun h ↦ ?_, fun h ↦ Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) (h.map C)⟩
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 ((Ideal.eq_top_iff_one _).1 h)
  exact .of_mul_eq_one_right (constantCoeff b) (by simpa using congrArg constantCoeff hab)

end PowerSeries
