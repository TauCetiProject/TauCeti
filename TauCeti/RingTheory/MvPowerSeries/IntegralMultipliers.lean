/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Integral multipliers for rescaled products

If a product of one-variable rescalings has an inverse expressed integrally in a formal
coordinate, the product along a family of linear forms has an inverse expressed integrally
in the substituted coordinates. One can put that inverse, and a prescribed integral series
in one of those coordinates, into just one factor of the rescaled product. The resulting
product identity allows coefficient bounds for the prescribed series to be transferred to
products of theta jets.

## Main results

* `PowerSeries.exists_integral_multipliers_prod_rescale`: from an integral inverse `u` of
  `∏ᵢ θ.rescale (δ i)` in the coordinate `y`, an integral multiplier in one factor turns the
  product of the rescaled `∏ⱼ (θ ∘ μ j) ^ m j` into any prescribed integral series `g` in the
  coordinate `y ∘ μ j₀`.

## Provenance

* This is the cancellation step in `New.CMLattice.leastValLE_of_unit_coefficients` in
  [lsernau/grh-lean, `New/Derivatives/Sharpness/LeastValuation.lean`][short-proof].
* Ports the approach of @sqrt-of-2,
  [Tau Ceti PR #48428](https://github.com/TauCetiProject/TauCeti/pull/48428).

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Derivatives/Sharpness/LeastValuation.lean
-/

public section

open Finset

namespace MvPowerSeries

/-- Let `u` over `O` satisfy `u(y) · ∏ᵢ θ.rescale (δ i) = 1`, and let each `μ j` be a linear
form (its support has degree `1`). Then for every `g` over `O` there are multivariate series
`H : I → MvPowerSeries J O` with `H i = 1` for `i ≠ i₀` such that
`∏ᵢ H i (y ∘ μ) · rescale (δ i) (∏ⱼ θ(μ j) ^ m j) = g (y (μ j₀))`. -/
theorem _root_.PowerSeries.exists_integral_multipliers_prod_rescale {O R J I σ : Type*}
    [CommRing O] [CommRing R] [Algebra O R] [Fintype J] [Fintype I]
    (θ y : PowerSeries R) (u g : PowerSeries O) (hy : PowerSeries.HasSubst y)
    (δ : I → R) (μ : J → MvPowerSeries σ R) (m : J → ℕ) (i₀ : I) (j₀ : J)
    (hμ : ∀ j, ∀ d ∈ Function.support (μ j), d.degree = 1)
    (hu : PowerSeries.substAlgHom hy u * (∏ i, θ.rescale (δ i)) = 1) :
    ∃ H : I → MvPowerSeries J O, (∀ i ≠ i₀, H i = 1) ∧
      (∏ i, subst (fun j ↦ y.subst (μ j)) (H i) *
          rescale (Function.const σ (δ i)) (∏ j, (θ.subst (μ j)) ^ m j)) =
        g.subst (y.subst (μ j₀)) := by
  classical
  have hs (j : J) : PowerSeries.HasSubst (μ j) := .of_constantCoeff_zero
    ((μ j).constantCoeff_eq_zero_of_degree_ne_zero fun d hd ↦ by simp [hμ j d hd])
  let P : J → MvPowerSeries σ R := fun j ↦ y.subst (μ j)
  have hP : HasSubst P := hasSubst_of_constantCoeff_nilpotent fun j ↦
    have hj : PowerSeries.HasSubst (P j) := by
      simpa only [P, PowerSeries.coe_substAlgHom] using hy.comp (hs j)
    (PowerSeries.hasSubst_iff.mp hj).const_coeff ()
  let V : MvPowerSeries J O := ∏ j, (u.subst (X j)) ^ m j
  let G : MvPowerSeries J O := g.subst (X j₀)
  refine ⟨fun i ↦ if i = i₀ then G * V else 1, fun i hi ↦ ite_eq_right hi, ?_⟩
  have heval (f : PowerSeries O) (j : J) :
      subst P (f.subst (X j : MvPowerSeries J O)) = f.subst (P j) := by
    rw [subst_powerSeriesSubst hP (PowerSeries.HasSubst.X j), subst_X hP]
  -- Commute the two products after moving each scalar rescaling through each linear form.
  have hprod :
      (∏ i, rescale (Function.const σ (δ i)) (∏ j, (θ.subst (μ j)) ^ m j)) =
        ∏ j, (∏ i, (θ.rescale (δ i)).subst (μ j)) ^ m j := by
    have h (i : I) (j : J) :=
      PowerSeries.subst_rescale_of_degree_eq_one (δ i) (μ j) (hμ j) θ
    simp_rw [← Finset.prod_pow]
    rw [← Finset.prod_comm]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [← rescaleAlgHom_apply, map_prod]
    simp only [map_pow, rescaleAlgHom_apply, ← h]
  rw [prod_mul_distrib, hprod]
  have hsingle : (∏ i, subst P (if i = i₀ then G * V else 1)) = subst P (G * V) := by
    have hone : subst P (1 : MvPowerSeries J O) = 1 := by
      rw [← substAlgHom_apply hP, map_one]
    rw [prod_eq_single i₀ (fun i _ hi ↦ by simp [hi, hone]) (by simp)]
    simp
  have hcancel (j : J) : u.subst (P j) * ∏ i, (θ.rescale (δ i)).subst (μ j) = 1 := by
    simpa only [map_mul, map_prod, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_comp_subst_apply hy (hs j), P] using
      congrArg (PowerSeries.substAlgHom (hs j)) hu
  have hV : substAlgHom hP V = ∏ j, u.subst (P j) ^ m j := by
    simp only [V, map_prod, map_pow, substAlgHom_apply, heval]
  have hG : substAlgHom hP G = g.subst (P j₀) := by
    simp only [G, substAlgHom_apply, heval]
  -- Regroup factor by factor; each `j` contributes `(u(P j) · ∏ᵢ θ(δ i μ j)) ^ m j = 1`.
  rw [hsingle, ← substAlgHom_apply hP, map_mul, mul_assoc, hV, hG, ← prod_mul_distrib,
    prod_eq_one fun j _ ↦ by rw [← mul_pow, hcancel, one_pow], mul_one]

end MvPowerSeries
