/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Linear independence from constant coefficients

A family in `A⟦X⟧` with `R`-linearly independent constant coefficients is linearly independent
over `R⟦X⟧`. In particular Taylor expansion of independent scalars in an extension field gives
series that are still independent over the power series ring of the base field.
-/

public section

namespace PowerSeries

/-- Linear independence of the constant coefficients lifts to linear independence over
the ring of power series. -/
theorem _root_.LinearIndependent.powerSeries_of_constantCoeff
    {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] {p : ι → A⟦X⟧}
    (hp : LinearIndependent R fun i ↦ constantCoeff (p i)) :
    LinearIndependent R⟦X⟧ p := by
  rw [linearIndependent_iff']
  intro s f hf
  have h (n : ℕ) : ∀ i ∈ s, coeff n (f i) = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      apply linearIndependent_iff'.1 hp s (fun i ↦ coeff n (f i))
      calc
        _ = ∑ i ∈ s, coeff n (f i • p i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hlow : lowerConvolution (p i)
              (fun m ↦ coeff m (map (algebraMap R A) (f i))) n = 0 := by
            rw [lowerConvolution_eq_sum]
            refine Finset.sum_eq_zero fun m hm ↦ ?_
            rw [coeff_map, ih m (Finset.mem_range.mp hm) i hi, map_zero, mul_zero]
          rw [Algebra.smul_def, Algebra.smul_def, algebraMap_apply'', mul_comm _ (p i),
            coeff_mul_eq_coeff_zero_mul_add_lowerConvolution, hlow]
          simp [mul_comm]
        _ = 0 := by rw [← map_sum, hf, map_zero]
  intro i hi
  ext n
  rw [h n i hi, map_zero]

end PowerSeries
