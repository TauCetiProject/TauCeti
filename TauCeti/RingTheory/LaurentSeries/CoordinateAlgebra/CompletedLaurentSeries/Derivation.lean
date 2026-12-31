/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.CompletedLaurentSeries.Basic

/-!
# Coefficientwise derivations of completed Laurent series

Let `A = lim_N A_N` be the coordinate algebra of `ι`-tuples of Laurent series over `k`, and let
`TauCeti.LaurentCoordinateAlgebra.CompletedLaurentSeries ι k` be the ring of completed Laurent
series `∑ⱼ aⱼ tʲ` over `A`.

A continuous derivation `δ` of `A` over `k` acts on completed Laurent series through the
coefficients, `∑ⱼ aⱼ tʲ ↦ ∑ⱼ δ(aⱼ) tʲ`. This is a derivation which commutes with `d/dt` and kills
the Laurent series over `k`. The main example is the Hamiltonian derivation `{f, ·}` of a continuous
Poisson bracket on `A`, whose value at the series `∑ⱼ aⱼ tʲ` is the generating series of the
brackets `{f, aⱼ}`. The action is continuous for the topology of the completed Laurent series
(`TauCeti.LaurentCoordinateAlgebra.CompletedLaurentSeries.continuous_mapDerivation`).

## Main definitions

* `TauCeti.LaurentCoordinateAlgebra.CompletedLaurentSeries.mapDerivation`: the action of a
  continuous derivation of `A` on the coefficients.

## Main results

* `TauCeti.LaurentCoordinateAlgebra.CompletedLaurentSeries.mapDerivation_derivative`: the action on
  the coefficients commutes with `d/dt`.
-/

public section

noncomputable section

open Filter Topology
open scoped LaurentSeries

namespace TauCeti.LaurentCoordinateAlgebra.CompletedLaurentSeries

variable {ι k : Type*} [CommRing k]

local notation "𝒜" => LaurentCoordinateAlgebra ι k
local notation "ℱ" => CompletedLaurentSeries ι k

variable (δ : Derivation k (LaurentCoordinateAlgebra ι k) (LaurentCoordinateAlgebra ι k))
  (hδ : Continuous δ)

/-- **The action of a continuous derivation on the coefficients** of completed Laurent series:
the derivation `∑ⱼ aⱼ tʲ ↦ ∑ⱼ δ(aⱼ) tʲ`. -/
def mapDerivation : Derivation k ℱ ℱ :=
  have hδ₀ (x : ℱ) : Tendsto (fun j ↦ δ (coeff j x)) atBot (𝓝 0) :=
    map_zero δ ▸ (hδ.tendsto 0).comp (tendsto_coeff_atBot x)
  .mk'
    { toFun x := ofCoeff (fun j ↦ δ (coeff j x)) (hδ₀ x)
      map_add' x y := ext fun j ↦ by simp only [map_add, coeff_ofCoeff]
      map_smul' r x := ext fun j ↦ by
        simp only [LinearMap.map_smul_of_tower, Derivation.map_smul, coeff_ofCoeff,
          RingHom.id_apply] }
    fun x y ↦ ext fun n ↦ by
      -- apply `δ` to the convolution series and use the Leibniz rule in every term
      have hx := hasSum_coeff_mul x (ofCoeff _ (hδ₀ y)) n
      have hy := hasSum_coeff_mul (ofCoeff _ (hδ₀ x)) y n
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_ofCoeff, map_add, smul_eq_mul, mul_comm y]
      exact ((hasSum_coeff_mul x y n).map δ hδ).unique <|
        (hx.add hy).congr_fun fun j ↦ by simp [mul_comm]

/-- The coefficients are the images of the coefficients. -/
@[simp]
theorem coeff_mapDerivation (j : ℤ) (x : ℱ) :
    coeff j (mapDerivation δ hδ x) = δ (coeff j x) :=
  coeff_ofCoeff _ _ j

/-- The action of a derivation on the coefficients commutes with `d/dt`. -/
@[simp]
theorem mapDerivation_derivative (x : ℱ) :
    mapDerivation δ hδ (derivative ι k x) = derivative ι k (mapDerivation δ hδ x) := by
  ext j
  simp

/-- The Laurent series over `k` have constant coefficients, which are killed by every derivation. -/
@[simp]
theorem mapDerivation_ofLaurentSeries (f : k⸨X⸩) :
    mapDerivation δ hδ (ofLaurentSeries ι k f) = 0 := by
  ext j
  simp

/-- On constant series the action on the coefficients is the given derivation. -/
@[simp]
theorem mapDerivation_algebraMap (a : 𝒜) :
    mapDerivation δ hδ (algebraMap 𝒜 ℱ a) = algebraMap 𝒜 ℱ (δ a) := by
  ext j
  rw [coeff_mapDerivation, coeff_algebraMap, coeff_algebraMap, apply_ite δ, map_zero]

end TauCeti.LaurentCoordinateAlgebra.CompletedLaurentSeries
