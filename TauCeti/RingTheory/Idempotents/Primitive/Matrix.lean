/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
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
matrix, is the example that identifies the first primitive idempotent of an association scheme.

The characteristic matters: over `ZMod 2` the identity matrix of size `3` has trace one, and it
is the sum of the orthogonal idempotents `diag(1, 0, 0)` and `diag(0, 1, 1)`.

## Main results

* `Matrix.IsIdempotentElem.isPrimitiveIdempotent_of_trace_eq_one`: over a field of characteristic
  zero, an idempotent matrix of trace one is primitive.
* `Matrix.allOnes_mul_allOnes`, `Matrix.isIdempotentElem_inv_card_smul_allOnes`,
  `Matrix.trace_inv_card_smul_allOnes`: `J * J = n • J`, so `J / n` is an idempotent, of trace
  one when `n` is invertible.
* `Matrix.isPrimitiveIdempotent_inv_card_smul_allOnes`: hence, in characteristic zero, `J / n` is
  a primitive idempotent.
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

/-! ### The averaging matrix `J / n` -/

/-- The square of the all-ones matrix `J` on `n` indices is `n • J`. -/
theorem allOnes_mul_allOnes {ι α : Type*} [Fintype ι] [NonAssocSemiring α] :
    (of fun _ _ => (1 : α) : Matrix ι ι α) * of (fun _ _ => 1) =
      (Fintype.card ι : α) • of fun _ _ => 1 := by
  ext x y
  simp [Matrix.mul_apply]

variable {ι K : Type*} [Fintype ι] [Field K]

/-- The averaging matrix `J / n` is idempotent. When `n` vanishes in `K` it is `0`, as `0⁻¹ = 0`. -/
theorem isIdempotentElem_inv_card_smul_allOnes :
    IsIdempotentElem ((Fintype.card ι : K)⁻¹ • of fun _ _ => (1 : K) : Matrix ι ι K) := by
  by_cases hι : (Fintype.card ι : K) = 0
  · simp [hι, IsIdempotentElem]
  rw [IsIdempotentElem, smul_mul_smul_comm, allOnes_mul_allOnes, smul_smul, mul_assoc,
    inv_mul_cancel₀ hι, mul_one]

/-- The averaging matrix `J / n` has trace one when the number `n` of indices is invertible. -/
theorem trace_inv_card_smul_allOnes (hι : (Fintype.card ι : K) ≠ 0) :
    ((Fintype.card ι : K)⁻¹ • of fun _ _ => (1 : K) : Matrix ι ι K).trace = 1 := by
  simp [trace, hι]

/-- **The averaging matrix `J / n` is primitive**, over a field of characteristic zero and on a
nonempty index type: it is an idempotent of trace one. -/
theorem isPrimitiveIdempotent_inv_card_smul_allOnes [DecidableEq ι] [CharZero K] [Nonempty ι] :
    TauCeti.IsPrimitiveIdempotent
      ((Fintype.card ι : K)⁻¹ • of fun _ _ => (1 : K) : Matrix ι ι K) :=
  have hι : (Fintype.card ι : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  IsIdempotentElem.isPrimitiveIdempotent_of_trace_eq_one
    isIdempotentElem_inv_card_smul_allOnes (trace_inv_card_smul_allOnes hι)

end Matrix
