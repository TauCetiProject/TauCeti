/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.GaussNorm

/-!
# Bounds on coefficients of a power series over an ultrametric ring

A product or power preserves integrality of an initial segment of coefficients. This
uses the bounded-degree coefficient estimates for multivariate series.
-/

public section

namespace PowerSeries

variable {K : Type*} [SeminormedCommRing K] [NormOneClass K] [IsUltrametricDist K]

omit [NormOneClass K] in
/-- A product coefficient is integral if both factors are integral through its degree. -/
theorem norm_coeff_mul_le_one_of_le {f g : K⟦X⟧} {n : ℕ}
    (hf : ∀ j ≤ n, ‖coeff j f‖ ≤ 1) (hg : ∀ j ≤ n, ‖coeff j g‖ ≤ 1) :
    ‖coeff n (f * g)‖ ≤ 1 := by
  let m := Finsupp.single () n
  have hlift {u : K⟦X⟧} (hu : ∀ j ≤ n, ‖coeff j u‖ ≤ 1) (j : Unit →₀ ℕ) (hj : j ≤ m) :
      ‖MvPowerSeries.coeff j u‖ * j.prod (fun _ k ↦ (1 : ℝ) ^ k) ≤ 1 := by
    have h : j () ≤ n := by simpa [m] using hj ()
    have he : Finsupp.single () (j ()) = j := (Finsupp.unique_single j).symm
    simpa [coeff, Finsupp.prod, he] using hu (j ()) h
  simpa [m, coeff, Finsupp.prod] using
    (MvPowerSeries.norm_coeff_mul_mul_prod_le (c := fun _ : Unit ↦ (1 : ℝ))
      (fun _ ↦ zero_le_one) (hlift hf) (hlift hg))

/-- The coefficients of a power stay integral through the degree at which the input is integral. -/
theorem norm_coeff_pow_le_one_of_le {f : K⟦X⟧} {n : ℕ}
    (hf : ∀ j ≤ n, ‖coeff j f‖ ≤ 1) (r : ℕ) : ‖coeff n (f ^ r)‖ ≤ 1 := by
  let m := Finsupp.single () n
  simpa [m, coeff, Finsupp.prod] using
    (MvPowerSeries.norm_coeff_pow_mul_prod_le (c := fun _ : Unit ↦ (1 : ℝ)) (n := m)
      (g := f) (ρ := 1) (fun _ ↦ zero_le_one) (fun j hj ↦ by
        have h : j () ≤ n := by simpa [m] using hj ()
        have he : Finsupp.single () (j ()) = j := (Finsupp.unique_single j).symm
        simpa [coeff, Finsupp.prod, he] using hf (j ()) h) r)

end PowerSeries
