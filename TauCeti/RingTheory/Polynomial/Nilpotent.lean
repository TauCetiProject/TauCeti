/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import TauCeti.Algebra.Polynomial.Identities

/-!
# Nilpotent polynomials

Over any semiring, `IsNilpotent.C_mul_X` gives nilpotence of `C x * X` when
`x` is nilpotent. This gives the generator of a polynomial exponential path.

A polynomial over a commutative ring is nilpotent exactly when all of its coefficients are
(`Polynomial.isNilpotent_iff`). So the polynomial ring over a reduced commutative ring is reduced
(`Polynomial.instIsReduced`).

For a polynomial `f` and commuting elements `a` and `b` of an algebra with `a - b` nilpotent,
`f(a) - f(b)` is nilpotent (`Commute.isNilpotent_aeval_sub_of_isNilpotent_sub`). In particular
`f(s u)` is nilpotent whenever `f(s) = 0` and `u` is unipotent and commutes with `s`
(`Commute.isNilpotent_aeval_mul`).
-/

public section

namespace Polynomial

/-- **The polynomial ring over a reduced ring is reduced.** Every coefficient of a nilpotent
polynomial is nilpotent, hence zero. -/
instance instIsReduced {R : Type*} [CommRing R] [IsReduced R] : IsReduced R[X] :=
  ⟨fun _ hp ↦ by
    ext n
    simpa using (Polynomial.isNilpotent_iff.mp hp n).eq_zero⟩

end Polynomial

open Polynomial

/-- Multiplication by the indeterminate preserves nilpotence of a constant. -/
theorem IsNilpotent.C_mul_X {R : Type*} [Semiring R] {x : R} (hx : IsNilpotent x) :
    IsNilpotent (C x * X) := by
  simpa only [pow_one] using isNilpotent_C_mul_pow_X_of_isNilpotent 1 hx

/-- For commuting elements `a` and `b` of an algebra with `a - b` nilpotent, `f(a) - f(b)` is
nilpotent. This is `Polynomial.isNilpotent_aeval_sub_of_isNilpotent_sub` for an algebra that need
not be commutative. -/
theorem Commute.isNilpotent_aeval_sub_of_isNilpotent_sub {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {a b : A} (h : Commute a b) (f : R[X]) (hab : IsNilpotent (a - b)) :
    IsNilpotent (aeval a f - aeval b f) := by
  have hb : Commute b (a - b) := h.symm.sub_right (Commute.refl b)
  obtain ⟨c, -, hc, hf⟩ := f.exists_aeval_add_eq_of_commute hb
  rw [add_sub_cancel] at hf
  rw [hf, add_sub_cancel_left]
  -- The cofactor `f′(b) + c (a - b)` commutes with the nilpotent element `a - b`.
  refine Commute.isNilpotent_mul_left (.add_left ?_ (hc.mul_left (.refl _))) hab
  exact (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (aeval_mem_adjoin_singleton R b) hb.symm).symm

/-- If `s` is a root of a polynomial `f` and `u` is a unipotent element commuting with `s`, then
`f(s u)` is nilpotent. -/
theorem Commute.isNilpotent_aeval_mul {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {f : R[X]} {s u : A} (hsu : Commute s u) (hfs : aeval s f = 0) (hu : IsNilpotent (u - 1)) :
    IsNilpotent (aeval (s * u) f) := by
  have h := ((Commute.refl s).mul_left hsu.symm).isNilpotent_aeval_sub_of_isNilpotent_sub f <| by
    rw [← mul_sub_one]
    exact (hsu.sub_right (.one_right s)).isNilpotent_mul_left hu
  rwa [hfs, sub_zero] at h
