/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.GaussNorm
public import Mathlib.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Module.LinearIndependent

/-!
# Descent of Gauss bounds along a field extension

For a finite family of series over a complete field, a linear combination with independent
coefficients in an extension field has bounded weighted coefficients exactly when each series
does. This is the coefficient estimate in the base change of bounded generic solutions
(N. Tsuzuki, *Minimal slope conjecture of F-isocrystals*, Proposition 3.14). The extension
itself can be infinite-dimensional.
-/

public section

namespace PowerSeries

variable {F L : Type*} {r : ℝ}

/-- A coefficient map preserving the values used in Gauss bounds preserves and reflects
those bounds. -/
theorem hasGaussNorm_map_iff {R S : Type*} [Semiring R] [Semiring S]
    (f : R⟦X⟧) (φ : R →+* S) {v : R → ℝ} {w : S → ℝ} (hφ : ∀ a, w (φ a) = v a) :
    (map φ f).HasGaussNorm w r ↔ f.HasGaussNorm v r := by
  simp only [HasGaussNorm, coeff_map, hφ]

/-- An isometric scalar map preserves and reflects Gauss bounds. -/
@[simp]
theorem hasGaussNorm_map_algebraMap_iff [NormedField F] [SeminormedRing L] [NormOneClass L]
    [NormedAlgebra F L] (f : F⟦X⟧) :
    (map (algebraMap F L) f).HasGaussNorm norm r ↔ f.HasGaussNorm norm r :=
  f.hasGaussNorm_map_iff _ (norm_algebraMap' L)

/-- For independent scalars over a complete field, a Gauss bound for the linear combination
is equivalent to a Gauss bound for each original series at the same radius. -/
theorem _root_.LinearIndependent.hasGaussNorm_sum_smul_map_iff
    [NontriviallyNormedField F] [CompleteSpace F]
    [NormedRing L] [NormedAlgebra F L] {ι : Type*} [Fintype ι]
    {b : ι → L} (hb : LinearIndependent F b) (f : ι → F⟦X⟧) (hr : 0 ≤ r) :
    (∑ i, b i • map (algebraMap F L) (f i)).HasGaussNorm norm r ↔
      ∀ i, (f i).HasGaussNorm norm r := by
  have hcoeff (n : ℕ) : coeff n (∑ i, b i • map (algebraMap F L) (f i)) =
      ∑ i, coeff n (f i) • b i := by
    simp only [map_sum, coeff_smul, coeff_map, smul_eq_mul]
    simp only [Algebra.smul_def, ← Algebra.commutes]
  constructor
  · rintro ⟨C, hC⟩ i
    obtain ⟨K, hK, h⟩ := (hb.linearIndepOn Set.univ).exists_norm_le_mul_norm_sum_smul
    refine ⟨K * C, Set.forall_mem_range.2 fun n ↦ ?_⟩
    let a := fun j ↦ coeff n (f j)
    have ha := (norm_le_pi_norm a i).trans (h a (by simp))
    have hn := hC (Set.mem_range_self n)
    rw [hcoeff] at hn
    exact (mul_le_mul_of_nonneg_right ha (pow_nonneg hr n)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn hK)
  · intro h
    refine ⟨∑ i, gaussNorm norm r (f i) * ‖b i‖, Set.forall_mem_range.2 fun n ↦ ?_⟩
    rw [hcoeff]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr n)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_smul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_gaussNorm norm r _ (h i) n) (norm_nonneg _)

end PowerSeries
