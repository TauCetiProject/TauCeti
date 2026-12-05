/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
public import TauCeti.RingTheory.PowerSeries.Jet
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow

/-!
# Jets of finite q-products

At a positive power of `X`, the self q-Pochhammer product stabilizes in each power-series jet.
The Gaussian factorial identity then gives an inverse for this product in the jet.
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

end TauCeti
