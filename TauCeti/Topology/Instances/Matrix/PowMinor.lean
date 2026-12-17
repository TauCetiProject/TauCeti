/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.Rank.PowMinor
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Continuity of power minors

Each power minor `Matrix.powMinor y m a` is a polynomial in the entries of `y`
(`Matrix.eval_powMinor_mvPolynomialX`), so it depends continuously on a continuous matrix-valued
function, and the common zero set of the power minors of a given order is closed.

## Main results

* `Continuous.matrix_powMinor`: each power minor of a continuous matrix-valued map is continuous.
* `Matrix.isClosed_setOf_forall_powMinor_eq_zero`: the set where all power minors of order `m`
  of a continuous matrix-valued map vanish is closed.
-/

public section

/-- Each power minor `(f x).powMinor m a` of a continuous matrix-valued `f` is continuous: it is
a polynomial in the entries. -/
@[continuity, fun_prop]
theorem Continuous.matrix_powMinor {X N R : Type*} [TopologicalSpace X] [Fintype N] [DecidableEq N]
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {f : X → Matrix N N R}
    (hf : Continuous f) (m : ℕ) (a : Fin m → N × N) : Continuous fun x ↦ (f x).powMinor m a := by
  have h (y : Matrix N N R) := (Matrix.eval_powMinor_mvPolynomialX y m a).symm
  simp only [h]
  exact (MvPolynomial.continuous_eval _).comp (continuous_pi fun p ↦ hf.matrix_elem p.1 p.2)

/-- For a continuous matrix-valued `f` into a `T1` topological ring, the set of `x` where all
power minors `(f x).powMinor m a` of order `m` vanish is closed. -/
theorem Matrix.isClosed_setOf_forall_powMinor_eq_zero {X N R : Type*} [TopologicalSpace X]
    [Fintype N] [DecidableEq N] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [T1Space R] {f : X → Matrix N N R} (hf : Continuous f) (m : ℕ) :
    IsClosed {x | ∀ a, (f x).powMinor m a = 0} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a ↦ isClosed_singleton.preimage (hf.matrix_powMinor m a)
