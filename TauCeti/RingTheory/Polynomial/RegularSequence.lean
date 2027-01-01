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
import TauCeti.RingTheory.Regular.PrimePair
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Regular sequences in polynomial rings

Over a nontrivial commutative ring `R`, the one-element list `[X]` is a regular sequence in
`R[X]` (`Polynomial.isRegular_singleton_X`): `X` is a nonzerodivisor, and it is not a unit, so
`R[X] ⧸ (X)` is nonzero.

For any commutative ring `R`, if an `R`-algebra `D` is flat over `R[X]` by `X ↦ q` and `f` is a
monic polynomial, then every nonzerodivisor of `R` is a nonzerodivisor modulo `f(q)`
(`Polynomial.Monic.isSMulRegular_quotient_span_aeval_of_flat`).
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

/-- If the `R`-algebra `D` is flat over `R[X]` by `X ↦ q` and `f` is monic, then every
nonzerodivisor of `R` is a nonzerodivisor modulo `f(q)`. -/
theorem Monic.isSMulRegular_quotient_span_aeval_of_flat {D : Type*} [CommRing D] [Algebra R D]
    {q : D} (hq : (aeval q : R[X] →ₐ[R] D).toRingHom.Flat) {f : R[X]} (hf : f.Monic) {r : R}
    (hr : IsLeftRegular r) :
    IsSMulRegular (D ⧸ Ideal.span {aeval q f}) (algebraMap R D r) := by
  -- Flatness carries the weakly regular sequence `[f, r]` of `R[X]` to `D`.
  have hreg : IsWeaklyRegular R[X] [f, C r] := isWeaklyRegular_pair_of_dvd_mul_left
    hf.isRegular.left.isSMulRegular fun _ ↦ hf.dvd_of_dvd_C_mul dvd_rfl hr
  algebraize [(aeval q : R[X] →ₐ[R] D).toRingHom]
  have h : IsWeaklyRegular D [aeval q f, algebraMap R D r] := by
    simpa [RingHom.algebraMap_toAlgebra] using hreg.of_flat (S := D)
  rw [← Ideal.ofList_singleton]
  -- `[f(q), r].take 1` and `[f(q), r][1]` reduce to `[f(q)]` and `r`.
  exact h.isSMulRegular_quotient_ofList_take_getElem (j := 1) (by simp)

end Polynomial
