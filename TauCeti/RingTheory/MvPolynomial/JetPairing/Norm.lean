/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Ultrametric bounds for the jet pairing

In an ultrametric ring, only the largest term of the jet pairing matters for a norm bound.
Thus only the polynomial's support needs to be tested, and the factorial weight can be
incorporated into the bound on each series coefficient.
-/

public section

open scoped NNReal

namespace MvPolynomial

/-- In an ultrametric ring, coefficient bounds on the support of the polynomial and on the
corresponding factorial-weighted coefficients of the series give a bound on their jet pairing. -/
theorem norm_jetPairing_le {σ R : Type*} [SeminormedCommRing R] [IsUltrametricDist R]
    (P : MvPolynomial σ R) (F : MvPowerSeries σ R) {A B : ℝ≥0}
    (hP : ∀ d ∈ P.support, ‖P.coeff d‖ ≤ A)
    (hF : ∀ d ∈ P.support, ‖(d.prod fun _ k ↦ k.factorial) • MvPowerSeries.coeff d F‖ ≤ B) :
    ‖jetPairing P F‖ ≤ (A : ℝ) * B := by
  classical
  rw [jetPairing_eq_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun d hd ↦ ?_
  have hcast : ((d.prod fun _ k ↦ k.factorial : ℕ) : R) =
      d.prod fun _ k ↦ (k.factorial : R) :=
    map_finsuppProd (Nat.castRingHom R) d (fun _ k ↦ k.factorial)
  rw [mul_assoc, ← hcast, ← nsmul_eq_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul (hP d hd) (hF d hd) (norm_nonneg _) A.coe_nonneg)

end MvPolynomial
