/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
public import TauCeti.RingTheory.PowerSeries.Jet.Basic
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow
import TauCeti.RingTheory.QCalculus.FormalProduct

/-!
# Jets of finite q-products

At a positive power of `X`, the self q-Pochhammer product stabilizes in each power-series jet.
The Gaussian factorial identity then gives an inverse for this product in the jet.
A separate fixed-lower-index formula only requires the complementary index to grow.
-/

public section

open Finset PowerSeries

namespace TauCeti

/-- For a positive power of `X`, the self q-Pochhammer product has the same `D`-jet
at every length at least `D`. -/
theorem jet_qPochhammer_X_pow_eq {R : Type*} [CommRing R] {d D N : ℕ}
    (hd : 0 < d) (hN : D ≤ N) :
    jet R D (qPochhammer (X ^ d) (X ^ d) N) = jet R D (qPochhammer (X ^ d) (X ^ d) D) := by
  simp only [qPochhammer_self, map_prod, map_sub, map_one, ← pow_mul]
  symm
  refine prod_subset (range_mono hN) fun i _ hi ↦ ?_
  rw [jet_X_pow_eq_zero_of_le (by
    have hiD : D ≤ i := by simpa using hi
    nlinarith), sub_zero]

/-- The Gaussian coefficient at a positive power of `X` inverts the self q-Pochhammer
product in the `D`-jet when `r ≤ m` and both `r` and `m - r` are at least `D`. -/
theorem jet_gaussianBinomial_mul_qPochhammer {R : Type*} [CommRing R]
    {d D m r : ℕ} (hd : 0 < d) (hr : D ≤ r) (hrm : D ≤ m - r) (hrm' : r ≤ m) :
    jet R D (gaussianBinomial (X ^ d) m r) * jet R D (qPochhammer (X ^ d) (X ^ d) D) = 1 := by
  have h := congrArg (jet R D)
    (gaussianBinomial_mul_qPochhammer_mul_qPochhammer (X ^ d : R⟦X⟧) hrm')
  simp only [map_mul] at h
  rw [jet_qPochhammer_X_pow_eq hd hr, jet_qPochhammer_X_pow_eq hd hrm,
    jet_qPochhammer_X_pow_eq hd (hr.trans hrm')] at h
  have hu : IsUnit (qPochhammer (X ^ d) (X ^ d) D : R⟦X⟧) := by
    rw [isUnit_qPochhammer_self_iff]
    intro i _
    rw [← pow_mul]
    exact isUnit_one_sub_X_pow (by positivity)
  exact (hu.map (jet R D)).mul_right_cancel (h.trans (one_mul _).symm)

/-- The Gaussian coefficient with fixed lower index `k` inverts the length-`k` product
in all jets of precision at most `d * (m + 1)`, where `m` is the complementary index.
This bound also covers the zero jet when `d = 0`.

Adapted from the [Axiom Math fixed-index Gaussian stabilization
proof](https://github.com/AxiomMath/RogersRamanujan-artifacts/blob/c85c657fdcf7f523b0686f815bf6d92da370f36e/jacobi-triple-product/solution.lean#L429-L507),
by applying the native denominator-free product identity in a jet. -/
theorem jet_gaussianBinomial_add_mul_qPochhammer {R : Type*} [CommRing R]
    {d D m k : ℕ} (hD : D ≤ d * (m + 1)) :
    jet R D (gaussianBinomial (X ^ d) (k + m) k) *
      jet R D (qPochhammer (X ^ d) (X ^ d) k) = 1 := by
  rw [← map_mul, gaussianBinomial_mul_qPochhammer, map_prod]
  refine prod_eq_one fun i hi ↦ ?_
  have h : m + 1 ≤ k + m - i := by
    have := mem_range.mp hi
    omega
  rw [map_sub, map_one, ← pow_mul,
    jet_X_pow_eq_zero_of_le (hD.trans (Nat.mul_le_mul_left d h)), sub_zero]

/-- With lower index `k` fixed, the Gaussian coefficient at `X` agrees with the inverse of
the length-`k` self q-Pochhammer product in jets of precision at most `m + 1`. -/
theorem jet_gaussianBinomial_eq_jet_invOfUnit {R : Type*} [CommRing R]
    {D m k : ℕ} (hD : D ≤ m + 1) :
    jet R D (gaussianBinomial X (k + m) k) =
      jet R D (invOfUnit (qPochhammer X X k) 1) := by
  have hG := jet_gaussianBinomial_add_mul_qPochhammer (R := R) (d := 1)
    (k := k) (m := m) (D := D) (by simpa using hD)
  have hP := congrArg (jet R D) (qPochhammer_X_X_mul_invOfUnit (R := R) k)
  simp only [pow_one] at hG
  simp only [map_mul, map_one] at hP
  rw [← mul_one (jet R D (gaussianBinomial X (k + m) k)), ← hP,
    ← mul_assoc, hG, one_mul]

end TauCeti
