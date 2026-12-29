/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.RingTheory.PowerSeries.PiTopology
import TauCeti.RingTheory.PowerSeries.PiTopology.Norm
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.Topology.Algebra.UniformRing

/-!
# Infinite products of rescaled power series over a normed ring

A power series `F` with constant coefficient one and `F(X) = Z(r X) F(r X)` is the limit of the
partial products of `∏_{i ≥ 1} Z(rⁱ X)`, when the powers of `r` tend to zero
(`PowerSeries.WithPiTopology.tendsto_prod_range_rescale_pow`). Over a normed commutative ring, if
`‖r‖ < 1`, the product converges unconditionally. The ring need not be complete: the product
converges absolutely over the completion, and its value `F` has coefficients in the ring. This is
kept apart from the general file on the coefficientwise topology because it needs norms.

## Main results

* `PowerSeries.WithPiTopology.hasProd_rescale_pow`: `F(X) = ∏_{i ≥ 1} Z(rⁱ X)`.
-/

public section

open Finset
open scoped Topology PowerSeries.WithPiTopology

namespace PowerSeries.WithPiTopology

/-- **Infinite products from a scaling equation, unconditional convergence.** Let `‖r‖ < 1` in a
seminormed commutative ring. If `F` has constant coefficient one and `F(X) = Z(r X) F(r X)`, then
`F(X) = ∏_{i ≥ 1} Z(rⁱ X)`, the product converging unconditionally for the coefficientwise
topology. -/
theorem hasProd_rescale_pow {R : Type*} [SeminormedCommRing R] {r : R} {F Z : R⟦X⟧}
    (hr : ‖r‖ < 1) (hF : constantCoeff F = 1) (h : F = rescale r Z * rescale r F) :
    HasProd (fun i : ℕ ↦ rescale (r ^ (i + 1)) Z) F := by
  have hZ : constantCoeff Z = 1 := by simpa [hF] using (congrArg constantCoeff h).symm
  -- The coefficients of `Z(rⁱ X) - 1` are dominated by geometric series.
  have hsum (n : ℕ) : Summable fun i : ℕ ↦ ‖coeff n (rescale (r ^ (i + 1)) Z - 1)‖ := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hZ]
    · refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
        (((summable_nat_add_iff 1).mpr
          (summable_geometric_of_lt_one (norm_nonneg r) hr)).mul_right ‖coeff n Z‖)
      rw [map_sub, coeff_rescale, coeff_one, ite_eq_right hn, sub_zero]
      refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [← pow_mul]
      exact (norm_pow_le' r (by positivity)).trans
        (pow_le_pow_of_le_one (norm_nonneg r) hr.le (Nat.le_mul_of_pos_right _ (by positivity)))
  -- Both sides may be compared over the completion, where the product converges.
  let φ : R →+* UniformSpace.Completion R := UniformSpace.Completion.coeRingHom
  have hcoe : ⇑φ = ((↑) : R → UniformSpace.Completion R) :=
    funext UniformSpace.Completion.coeRingHom_apply
  have hφ : Topology.IsInducing φ :=
    hcoe ▸ (UniformSpace.Completion.isUniformInducing_coe R).isInducing
  have hnorm (x : R) : ‖φ x‖ = ‖x‖ := by rw [hcoe, UniformSpace.Completion.norm_coe]
  rw [← (isInducing_map hφ).hasProd_iff]
  have hmult : Multipliable (PowerSeries.map φ ∘ fun i : ℕ ↦ rescale (r ^ (i + 1)) Z) := by
    have := multipliable_one_add_of_summable_norm_coeff
      (f := fun i : ℕ ↦ PowerSeries.map φ (rescale (r ^ (i + 1)) Z - 1)) fun n ↦
        (hsum n).congr fun i ↦ by rw [coeff_map, hnorm]
    simpa [Function.comp_def] using this
  have hlim := ((continuous_map hφ.continuous).tendsto F).comp
    (tendsto_prod_range_rescale_pow (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr) hF h)
  have heq := tendsto_nhds_unique hmult.hasProd.tendsto_prod_nat
    (by simpa only [Function.comp_def, map_prod] using hlim)
  exact heq ▸ hmult.hasProd

end PowerSeries.WithPiTopology
