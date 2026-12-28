/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Regular.Flat
import TauCeti.Algebra.Polynomial.Div

/-!
# Regular sequences in polynomial rings

Over a nontrivial commutative ring `R`, the one-element list `[X]` is a regular sequence in
`R[X]` (`Polynomial.isRegular_singleton_X`): `X` is a nonzerodivisor, and it is not a unit, so
`R[X] ⧸ (X)` is nonzero.

A monic polynomial `f` and a nonzerodivisor `r` of `R` form a weakly regular sequence in `R[X]`, for
any commutative ring `R`. Hence, if an `R`-algebra `D` is flat over `R[X]` by `X ↦ q`, then `r` is a
nonzerodivisor modulo `f(q)` (`Polynomial.Monic.isSMulRegular_quotient_span_aeval_of_flat`).
-/

public section

namespace Polynomial

open RingTheory.Sequence

variable {R : Type*} [CommRing R]

/-- `[X]` is a regular sequence in `R[X]`: `X` is a nonzerodivisor and not a unit. -/
theorem isRegular_singleton_X [Nontrivial R] : IsRegular R[X] [(X : R[X])] := by
  rw [isRegular_iff, isWeaklyRegular_singleton_iff]
  refine ⟨isRegular_X.left.isSMulRegular, ?_⟩
  -- `R[X] ⧸ (X)` is nonzero because `X` is not a unit.
  simpa [eq_comm, Ideal.span_singleton_eq_top] using not_isUnit_X

/-- A monic polynomial `f` and a nonzerodivisor `r` of `R` form a weakly regular sequence in
`R[X]`. -/
theorem Monic.isWeaklyRegular_pair_C {f : R[X]} (hf : f.Monic) {r : R} (hr : IsLeftRegular r) :
    IsWeaklyRegular R[X] [f, C r] := by
  refine (isWeaklyRegular_iff_fin _ _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · refine (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).2 fun g hg ↦ ?_
    simpa [hf.mul_right_eq_zero_iff] using hg
  · refine (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).2 fun g hg ↦ ?_
    have hg' : f ∣ C r * g := by simpa [Ideal.mem_span_singleton] using hg
    simpa [Ideal.mem_span_singleton] using hf.dvd_of_dvd_C_mul dvd_rfl hr hg'

/-- If the `R`-algebra `D` is flat over `R[X]` by `X ↦ q` and `f` is monic, then every
nonzerodivisor of `R` is a nonzerodivisor modulo `f(q)`. -/
theorem Monic.isSMulRegular_quotient_span_aeval_of_flat {D : Type*} [CommRing D] [Algebra R D]
    {q : D} (hq : (aeval q : R[X] →ₐ[R] D).toRingHom.Flat) {f : R[X]} (hf : f.Monic) {r : R}
    (hr : IsLeftRegular r) :
    IsSMulRegular (D ⧸ Ideal.span {aeval q f}) (algebraMap R D r) := by
  algebraize [(aeval q : R[X] →ₐ[R] D).toRingHom]
  have h : IsWeaklyRegular D [aeval q f, algebraMap R D r] := by
    simpa [RingHom.algebraMap_toAlgebra] using (hf.isWeaklyRegular_pair_C hr).of_flat (S := D)
  refine (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).2 fun y hy ↦ ?_
  have hy' := (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).1 (h.regular_mod_prev 1 (by simp)) y
  simpa using hy' (by simpa using hy)

end Polynomial
