/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import TauCeti.RingTheory.Trace.Regular
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# The regular trace of a matrix algebra

Let `S` be an algebra over a commutative ring `R`, free as an `R`-module, and `n` a finite type.
Left multiplication by a matrix `X` on `Matrix n n S` acts in the same way on each of the `card n`
columns, and the trace of its action on a column `n → S` only sees the diagonal entries of `X`.
Hence the regular trace of `X` over `R` is `card n` times the sum of the regular traces of the
diagonal entries `X i i` on `S`. For `S = R` this is `card n • tr X`, not the trace of `X`: the
regular trace of `M_n(ℚ)` takes the value `n` on a diagonal matrix unit and `n²` on `1`.

The resulting formula for the regular trace form computes the regular discriminant of a matrix
order `M_n(O)` from that of `O`.

## Main results

* `Algebra.trace_lmul_matrix`: the regular trace of `X` is `card n • ∑ i, tr (L_{X i i})`.
* `Algebra.regularTraceForm_matrix_apply`: the regular trace form of `Matrix n n S` pairs `X` and
  `Y` to `card n • ∑ i, ∑ j, tr (L_{X i j * Y j i})`.
-/

public section

open LinearMap Matrix Module

namespace Algebra

variable (R : Type*) {S : Type*} {n : Type*} [Fintype n] [DecidableEq n]

section Semiring

variable [CommSemiring R] [Semiring S] [Algebra R S]

/-- **The regular trace of a matrix algebra.** For an algebra `S` free over `R`, the trace over `R`
of left multiplication by `X` on `Matrix n n S` is `card n` times the sum of the regular traces of
the diagonal entries of `X`. If `S` is not finite over `R` both sides vanish. -/
theorem trace_lmul_matrix [Module.Free R S] (X : Matrix n n S) :
    LinearMap.trace R (Matrix n n S) (lmul R (Matrix n n S) X) =
      Fintype.card n • ∑ i, LinearMap.trace R S (lmul R S (X i i)) := by
  by_cases hS : Module.Finite R S
  · let b := Module.Free.chooseBasis R S
    have hrepr (M : Matrix n n S) (i j : n) (k : Module.Free.ChooseBasisIndex R S) :
        (b.matrix n n).repr M (i, j, k) = b.repr (M i j) k := by
      simp [Basis.matrix]
    rw [LinearMap.trace_eq_matrix_trace R (b.matrix n n)]
    simp_rw [LinearMap.trace_eq_matrix_trace R b]
    simp only [Matrix.trace, diag_apply, LinearMap.toMatrix_apply, hrepr, Basis.matrix_apply,
      Fintype.sum_prod_type]
    simp [Finset.card_univ, Finset.mul_sum]
  · rcases isEmpty_or_nonempty n with hn | ⟨⟨i⟩⟩
    · simp [Subsingleton.elim (lmul R (Matrix n n S) X) 0]
    · have hM : ¬Module.Finite R (Matrix n n S) := fun _ ↦
        hS (.of_surjective (Matrix.entryLinearMap R S i i) fun s ↦ ⟨Matrix.single i i s, by simp⟩)
      simp [TauCeti.LinearMap.trace_eq_zero_of_not_finite hS,
        TauCeti.LinearMap.trace_eq_zero_of_not_finite hM]

end Semiring

variable [CommRing R] [Ring S] [Algebra R S]

/-- The regular trace form of `Matrix n n S`, for `S` free over `R`, pairs `X` and `Y` to `card n`
times the sum over `i` and `j` of the regular trace form of `S` at `X i j` and `Y j i`. -/
theorem regularTraceForm_matrix_apply [Module.Free R S] (X Y : Matrix n n S) :
    regularTraceForm R (Matrix n n S) X Y =
      Fintype.card n • ∑ i, ∑ j, regularTraceForm R S (X i j) (Y j i) := by
  rw [regularTraceForm_apply, trace_lmul_matrix]
  simp [Matrix.mul_apply, map_sum]

end Algebra
