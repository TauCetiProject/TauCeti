/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
import TauCeti.LinearAlgebra.Charpoly.Nilpotent

/-!
# Nilpotent elements after adjoining a root

Let `R` be a reduced commutative ring and `S` a monic polynomial of degree `d` over `R`. Then
`AdjoinRoot S` is free of rank `d` over `R`, and every nilpotent element `a` of it satisfies
`a ^ d = 0`. In terms of polynomials: if a polynomial `Q`, whose leading coefficient is a unit,
divides some power of `A`, then it divides `A ^ deg Q`.

Reducedness cannot be dropped: over `ℚ[ε]` with `ε ^ 2 = 0`, the polynomial `X - ε` divides `X ^ 2`
but not `X`.

## Main results

* `AdjoinRoot.pow_natDegree_eq_zero_of_isNilpotent`: the statement on nilpotent elements.
* `Polynomial.dvd_pow_natDegree_of_dvd_pow`: the statement on divisibility.
-/

public section

open Polynomial

variable {R : Type*} [CommRing R] [IsReduced R]

/-- For a monic polynomial `S` over a reduced ring, the power with exponent `S.natDegree` of every
nilpotent element of `AdjoinRoot S` is zero. -/
theorem AdjoinRoot.pow_natDegree_eq_zero_of_isNilpotent {S : R[X]} (hS : S.Monic)
    {a : AdjoinRoot S} (ha : IsNilpotent a) : a ^ S.natDegree = 0 := by
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R (AdjoinRoot S)
    exact Subsingleton.elim _ _
  have : Module.Free R (AdjoinRoot S) := hS.free_adjoinRoot
  have : Module.Finite R (AdjoinRoot S) := hS.finite_adjoinRoot
  simpa [(AdjoinRoot.powerBasis' hS).finrank] using ha.pow_finrank_eq_zero R

/-- Over a reduced ring, if the leading coefficient of `Q` is a unit and `Q` divides some power of
`A`, then `Q` divides `A ^ Q.natDegree`. -/
theorem Polynomial.dvd_pow_natDegree_of_dvd_pow {Q A : R[X]} (hQ : IsUnit Q.leadingCoeff) {m : ℕ}
    (h : Q ∣ A ^ m) : Q ∣ A ^ Q.natDegree := by
  -- Normalize `Q` to a monic polynomial `S`.
  set S : R[X] := hQ.unit⁻¹ • Q
  have hS : S.Monic := monic_of_isUnit_leadingCoeff_inv_smul hQ
  have hdvd (B : R[X]) : S ∣ B ↔ Q ∣ B := by
    have hSQ : S = C (↑hQ.unit⁻¹ : R) * Q := by
      rw [← smul_eq_C_mul, ← Units.smul_def]
    rw [hSQ, (isUnit_C.2 hQ.unit⁻¹.isUnit).mul_left_dvd]
  have hdeg : S.natDegree = Q.natDegree := natDegree_smul_of_smul_regular Q (.all hQ.unit⁻¹)
  have h0 := AdjoinRoot.pow_natDegree_eq_zero_of_isNilpotent hS (a := AdjoinRoot.mk S A)
    ⟨m, by rwa [← map_pow, AdjoinRoot.mk_eq_zero, hdvd]⟩
  rwa [← map_pow, AdjoinRoot.mk_eq_zero, hdvd, hdeg] at h0
