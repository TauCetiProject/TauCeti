/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
import Mathlib.RingTheory.Artinian.Module
import TauCeti.Algebra.Ring.IsFormallyReal
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed

/-!
# Finite formally real algebras over a real closed field

Let `R` be a real closed field, such as `ℝ`. A finite-dimensional commutative `R`-algebra that is
formally real is a product of copies of `R`.

## Main results

* `IsFormallyReal.nonempty_algEquiv_pi`: a finite-dimensional commutative formally real algebra
  over a real closed field `R` is isomorphic to `R ^ m`, with one factor for each maximal ideal.

## References

* M. Laurent, *Revisiting two theorems of Curto and Fialkow on moment matrices*, Proc. Amer. Math.
  Soc. 133 (2005), 2965–2976, Note added in proof (p. 2974), for the quotient of a real polynomial
  ring by a zero-dimensional real radical ideal: all complex zeros of such an ideal are real.
-/

public section

open scoped TauCeti.RealClosure

variable (R A : Type*) [Field R] [IsRealClosed R] [CommRing A] [Algebra R A]

/-- A finite-dimensional commutative formally real algebra over a real closed field `R` is a
product of copies of `R`, one for each maximal ideal. -/
theorem IsFormallyReal.nonempty_algEquiv_pi [Module.Finite R A] [IsFormallyReal A] :
    Nonempty (A ≃ₐ[R] (MaximalSpectrum A → R)) := by
  classical
  have : IsArtinianRing A := IsArtinianRing.of_finite R A
  let e := (IsArtinianRing.equivPi A).restrictScalars R
  -- a square root of `-1` in one residue field lifts to `x` with `x ^ 2 + y ^ 2 = 0`, `y ≠ 0`
  have h (m : MaximalSpectrum A) : Nonempty ((A ⧸ m.asIdeal) ≃ₐ[R] R) := by
    let := Ideal.Quotient.field m.asIdeal
    refine (TauCeti.RealClosure.nonempty_algEquiv_or (R := R) (A ⧸ m.asIdeal)).resolve_right ?_
    rintro ⟨f⟩
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : QuadraticAlgebra R (-1) 0) two_pos
    let x := e.symm (Pi.single m (f.symm c))
    let y := e.symm (Pi.single m 1)
    have hxy : y * y + x * x = 0 := by
      rw [← map_mul, ← map_mul, ← map_add, ← Pi.single_mul, ← Pi.single_mul, ← Pi.single_add,
        ← map_mul, ← sq c, hc]
      simp
    have hy := IsFormallyReal.eq_zero_of_mul_self_add (IsSumSq.mul_self x) hxy
    simp [y] at hy
  exact ⟨e.trans (AlgEquiv.piCongrRight fun m ↦ (h m).some)⟩
