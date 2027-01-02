/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Ideal
public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration
public import TauCeti.RingTheory.FilteredAlgebra.Basic
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.Matrix.IdealEntries
import TauCeti.RingTheory.FilteredAlgebra.Idempotent

/-!
# Filtrations of matrix rings

A decreasing multiplicative filtration `F` of a semiring `A` by two-sided ideals induces one of the
matrix semiring `Matrix n n A`, whose step `k` consists of the matrices with all entries in `Fᵏ`. It
is complete and separated when `F` is. So idempotent matrices lift from `A ⧸ Fᵐ` to `A`, for
`m ≠ 0`, when `A` is complete and separated for `F`.

## Main definitions

* `TauCeti.AlgFiltration.matrix F n`: the filtration of `Matrix n n A` by the entries.

## Main results

* `TauCeti.AlgFiltration.isCompleteFiltration_matrix`: the matrix filtration of a complete
  separated filtration is complete and separated.
* `TauCeti.AlgFiltration.surjOn_isIdempotentElem_mapMatrix`: idempotent matrices lift along a
  surjective ring homomorphism whose kernel is a step `Fᵐ`, `m ≠ 0`, of a complete filtration.
-/

public section

namespace TauCeti.AlgFiltration

variable {A : Type*} (n : Type*) [Fintype n] [DecidableEq n]

section Semiring

variable [Semiring A] (F : AlgFiltration A)

/-- The filtration of a matrix semiring by the filtration orders of the entries: step `k` consists
of the matrices with all entries in step `k` of `F`. -/
def matrix : AlgFiltration (Matrix n n A) where
  ideal k := (F.ideal k).matrix n
  isTwoSided _ := ⟨fun Q hM ↦ Matrix.mul_apply_mem_right hM Q⟩
  antitone _ _ h := Ideal.matrix_monotone n (F.antitone h)
  ideal_zero := by simp
  mul_mem hM hN i j := F.ideal_mul_le _ _ (Matrix.mul_apply_mem_mul hM hN i j)

/-- The steps of the matrix filtration are the ideals of matrices with entries in the steps of the
given filtration. -/
@[simp]
theorem matrix_ideal (k : ℕ) : (F.matrix n).ideal k = (F.ideal k).matrix n :=
  (rfl)

end Semiring

variable [Ring A] {F : AlgFiltration A}

/-- **Matrix rings over complete rings are complete.** If `A` is complete and separated for the
filtration `F`, then `Matrix n n A` is complete and separated for the entrywise filtration. -/
theorem isCompleteFiltration_matrix (hF : IsCompleteFiltration F.ideal) :
    IsCompleteFiltration (F.matrix n).ideal where
  antitone := (F.matrix n).antitone
  eq_zero_of_forall_mem M hM := Matrix.ext fun i j ↦
    hF.eq_zero_of_forall_mem _ fun k ↦ by simpa using hM k i j
  exists_limit M hM := by
    choose L hL using fun i j ↦ hF.exists_limit (fun k ↦ M k i j) fun k ↦ by simpa using hM k i j
    exact ⟨Matrix.of L, fun k ↦ by simpa using fun i j ↦ hL i j k⟩

/-- **Idempotent matrices lift over a complete filtered ring.** If `A` is complete and separated for
the filtration `F`, and `f` is a surjective ring homomorphism out of `A` with kernel `Fᵐ`, `m ≠ 0`,
then every idempotent matrix over the target is the image of an idempotent matrix over `A`. -/
theorem surjOn_isIdempotentElem_mapMatrix (hF : IsCompleteFiltration F.ideal) {m : ℕ} (hm : m ≠ 0)
    {B : Type*} [Ring B] {f : A →+* B} (hf : Function.Surjective f)
    (hker : RingHom.ker f = F.ideal m) :
    Set.SurjOn (f.mapMatrix : Matrix n n A →+* Matrix n n B) {e | IsIdempotentElem e}
      {e | IsIdempotentElem e} := by
  refine surjOn_isIdempotentElem (isCompleteFiltration_matrix n hF) hm (Matrix.map_surjective hf) ?_
  ext M
  rw [matrix_ideal, Ideal.mem_matrix, ← hker, RingHom.mem_ker, RingHom.mapMatrix_apply]
  exact (Matrix.forall_mem_ker_iff_map_eq_zero (f := f) (D := M)).symm

end TauCeti.AlgFiltration
