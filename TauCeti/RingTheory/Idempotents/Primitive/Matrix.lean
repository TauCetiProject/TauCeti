/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.Averaging
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Idempotent matrices of trace one are primitive

Over a field of characteristic zero the trace of an idempotent matrix is its rank
(`Matrix.IsIdempotentElem.trace_eq_rank`). The trace is additive, so in a decomposition
`e = e₁ + e₂` of an idempotent matrix of trace one into orthogonal idempotents the ranks of `e₁`
and `e₂` add up to one, and one of the two summands has rank zero. Hence such an `e` is a
primitive idempotent of the matrix ring, and of every subring containing it
(`TauCeti.IsPrimitiveIdempotent.of_map`). The averaging matrix `J / n`, with `J` the all-ones
matrix, is an idempotent of trace one (`TauCeti.Matrix.isIdempotentElem_averaging`,
`TauCeti.Matrix.trace_averaging`), and it is the example that identifies the first primitive
idempotent of an association scheme.

The characteristic matters: over `ZMod 2` the identity matrix of size `3` has trace one, and it
is the sum of the orthogonal idempotents `diag(1, 0, 0)` and `diag(0, 1, 1)`.

## Main results

* `Matrix.IsIdempotentElem.isPrimitiveIdempotent_of_trace_eq_one`: over a field of characteristic
  zero, an idempotent matrix of trace one is primitive.
* `TauCeti.Matrix.isPrimitiveIdempotent_averaging`: in characteristic zero, the averaging matrix
  `J / n` is a primitive idempotent.
-/

public section

namespace Matrix

/-- **An idempotent matrix of trace one is primitive**, over a field of characteristic zero: in a
decomposition into two orthogonal idempotents the ranks add up to the trace `1`, so one of the
summands is zero. -/
theorem IsIdempotentElem.isPrimitiveIdempotent_of_trace_eq_one {ι K : Type*} [Fintype ι]
    [DecidableEq ι] [Field K] [CharZero K] {e : Matrix ι ι K} (he : IsIdempotentElem e)
    (htr : e.trace = 1) :
    TauCeti.IsPrimitiveIdempotent e where
  isIdempotentElem := he
  ne_zero h := by simp [h] at htr
  eq_zero_or_eq_zero_of_add {e₁ e₂} h₁ h₂ _ _ hsum := by
    have hrank : ((e₁.rank + e₂.rank : ℕ) : K) = 1 := by
      rw [Nat.cast_add, ← IsIdempotentElem.trace_eq_rank h₁, ← IsIdempotentElem.trace_eq_rank h₂,
        ← trace_add, hsum, htr]
    rcases Nat.add_eq_one_iff.1 (Nat.cast_eq_one.1 hrank) with ⟨h0, -⟩ | ⟨-, h0⟩
    · left
      rw [← IsIdempotentElem.trace_eq_zero_iff h₁, IsIdempotentElem.trace_eq_rank h₁, h0,
        Nat.cast_zero]
    · right
      rw [← IsIdempotentElem.trace_eq_zero_iff h₂, IsIdempotentElem.trace_eq_rank h₂, h0,
        Nat.cast_zero]

end Matrix

/-! ### The averaging matrix `J / n` -/

namespace TauCeti.Matrix

variable (K ι : Type*) [Field K] [Fintype ι]

/-- **The averaging matrix `J / n` is primitive**, over a field of characteristic zero and on a
nonempty index type: it is an idempotent of trace one. -/
theorem isPrimitiveIdempotent_averaging [DecidableEq ι] [CharZero K] [Nonempty ι] :
    IsPrimitiveIdempotent (averaging K ι) :=
  Matrix.IsIdempotentElem.isPrimitiveIdempotent_of_trace_eq_one (isIdempotentElem_averaging K ι)
    (trace_averaging K ι)

end TauCeti.Matrix
