/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.CovariantExtDeriv
public import TauCeti.RingTheory.Connection.Integrable.Basic

import Mathlib.Algebra.Lie.OfAssociative
import TauCeti.LinearAlgebra.ExteriorAlgebra.ModuleValued

/-!
# The Bianchi identity and the structure equation

Let `∇` be a connection on an `A`-module `M`, relative to a derivation `d : A → Ω` with an exterior
derivative on `⋀Ω`. Its curvature `K : M → M ⊗ ⋀²Ω` is a two-form with values in `End M`. This file
proves the **Bianchi identity**: the exterior covariant derivative of `K`, a three-form with values
in `End M`, vanishes (`TauCeti.ModuleConnection.homExtDeriv_curvature`). Equivalently
`d∇ (K ∧ x) = K ∧ d∇ x` for every `M`-valued form `x`, and this holds because both sides are
`d∇ (d∇ (d∇ x))`. It is stated for every module; when `M` is finitely generated and projective it
says that the curvature, as an element of `End M ⊗ ⋀Ω`, is closed for the exterior derivative of the
connection on `End M` (`TauCeti.ModuleConnection.extDeriv_hom_curvature`).

The curvatures of two connections are related by the **structure equation**: twisting `∇` by a
one-form `θ` with values in `End M` changes the curvature by `d∇ θ + θ ∧ θ`
(`TauCeti.ModuleConnection.curvature_addLinearMap`). So the integrable connections on `M`, relative
to a given integrable one, are the solutions of the Maurer–Cartan equation `d∇ θ + θ ∧ θ = 0`.

For connections with values in Kähler differentials there is a bracket form of the Bianchi identity:
for the curvature `K(X, Y) = ⁅∇_X, ∇_Y⁆ - ∇_⁅X, Y⁆` evaluated on derivations, the cyclic sum of
`⁅∇_X, K(Y, Z)⁆ - K(⁅X, Y⁆, Z)` is zero
(`TauCeti.ModuleConnection.lie_evalDerivation_evalCurvature_cyclic`).

## Main results

* `TauCeti.ModuleConnection.homExtDeriv_curvature`: the Bianchi identity.
* `TauCeti.ModuleConnection.extDeriv_extendMulRight_curvature`: `d∇` commutes with the wedge product
  with the curvature.
* `TauCeti.ModuleConnection.extDeriv_hom_curvature`: the Bianchi identity in `End M ⊗ ⋀Ω`.
* `TauCeti.ModuleConnection.curvature_addLinearMap`: the structure equation.
* `TauCeti.ModuleConnection.IsIntegrable.isIntegrable_addLinearMap_iff`: the Maurer–Cartan equation.
* `TauCeti.ModuleConnection.lie_evalDerivation_evalCurvature_cyclic`: the Bianchi identity for the
  curvature evaluated on derivations.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS 39 (1970),
  (1.0). <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

open TensorProduct
open LinearMap (extendMulRight)
open CliffordAlgebra (involute)

namespace TauCeti.ModuleConnection

section ExtDeriv

variable {R A Ω M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω] [IsScalarTower R A Ω]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  {d : Derivation R A Ω} {D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω}

/-! ### The Bianchi identity -/

/-- **The Bianchi identity** `d∇ K = 0`: the exterior covariant derivative of the curvature of a
connection, a three-form with values in `End M`, is zero. -/
@[simp]
theorem homExtDeriv_curvature (c : ModuleConnection d M) (hD : d.IsExtDeriv D) :
    c.homExtDeriv c hD (c.curvature hD) = 0 := by
  have h : (involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor M ∘ₗ c.curvature hD =
      c.curvature hD := by
    ext m
    simp [ExteriorAlgebra.involute_lTensor_of_mem_range
      (c.curvature_mem_range_lTensor_exteriorPower hD m)]
  ext m
  -- Both terms of `d∇ K` at `m` are `d∇ (d∇ (∇m))`.
  rw [homExtDeriv_apply, h, ← extDeriv_extDeriv, curvature_apply, sub_self, LinearMap.zero_apply]

/-- The exterior derivative of a connection commutes with the wedge product with its curvature:
`d∇ (K ∧ x) = K ∧ d∇ x` for every `M`-valued form `x`. -/
theorem extDeriv_extendMulRight_curvature (c : ModuleConnection d M) (hD : d.IsExtDeriv D)
    (x : M ⊗[A] ExteriorAlgebra A Ω) :
    c.extDeriv hD (extendMulRight (c.curvature hD) x) =
      extendMulRight (c.curvature hD) (c.extDeriv hD x) := by
  rw [← extDeriv_extDeriv, ← extDeriv_extDeriv]

/-- **The Bianchi identity for a finitely generated projective module**: the curvature, as an
element of `End M ⊗ ⋀Ω`, is closed for the exterior derivative of the connection `c.hom c` on
`End M`. -/
theorem extDeriv_hom_curvature [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection d M) (hD : d.IsExtDeriv D) :
    (c.hom c).extDeriv hD
      ((rTensorHomEquivHomRTensor A M M (ExteriorAlgebra A Ω)).symm (c.curvature hD)) = 0 := by
  apply (rTensorHomEquivHomRTensor A M M (ExteriorAlgebra A Ω)).injective
  rw [rTensorHomEquivHomRTensor_apply, rTensorHomToHomRTensor_extDeriv_hom,
    ← rTensorHomEquivHomRTensor_apply, LinearEquiv.apply_symm_apply, homExtDeriv_curvature,
    map_zero]

/-! ### The structure equation -/

/-- **The structure equation**: twisting a connection by a one-form `θ` with values in `End M`
changes its curvature by `d∇ θ + θ ∧ θ`. -/
theorem curvature_addLinearMap (c : ModuleConnection d M) (hD : d.IsExtDeriv D)
    (θ : M →ₗ[A] M ⊗[A] Ω) :
    (c.addLinearMap θ).curvature hD = c.curvature hD +
      (c.homExtDeriv c hD ((ExteriorAlgebra.ι A).lTensor M ∘ₗ θ) +
        extendMulRight ((ExteriorAlgebra.ι A).lTensor M ∘ₗ θ) ∘ₗ
          (ExteriorAlgebra.ι A).lTensor M ∘ₗ θ) := by
  have h : (involute (Q := (0 : QuadraticForm A Ω))).toLinearMap.lTensor M ∘ₗ
      (ExteriorAlgebra.ι A).lTensor M ∘ₗ θ = -((ExteriorAlgebra.ι A).lTensor M ∘ₗ θ) :=
    LinearMap.ext fun m ↦ ExteriorAlgebra.involute_lTensor_ι_lTensor (θ m)
  ext m
  simp only [curvature_apply, extDeriv_addLinearMap, addLinearMap_apply, map_add,
    LinearMap.add_apply, homExtDeriv_apply, h, map_neg, LinearMap.neg_apply, LinearMap.comp_apply]
  abel

/-- **The Maurer–Cartan equation**: the twist of an integrable connection by a one-form `θ` with
values in `End M` is integrable exactly when `d∇ θ + θ ∧ θ = 0`. -/
theorem IsIntegrable.isIntegrable_addLinearMap_iff {c : ModuleConnection d M}
    {hD : d.IsExtDeriv D} (hc : c.IsIntegrable hD) (θ : M →ₗ[A] M ⊗[A] Ω) :
    (c.addLinearMap θ).IsIntegrable hD ↔
      c.homExtDeriv c hD ((ExteriorAlgebra.ι A).lTensor M ∘ₗ θ) +
        extendMulRight ((ExteriorAlgebra.ι A).lTensor M ∘ₗ θ) ∘ₗ
          (ExteriorAlgebra.ι A).lTensor M ∘ₗ θ = 0 := by
  rw [isIntegrable_iff_curvature_eq_zero] at hc ⊢
  rw [curvature_addLinearMap, hc, zero_add]

end ExtDeriv

/-! ### The curvature evaluated on derivations -/

section Kaehler

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The Bianchi identity for the curvature evaluated on derivations** `X`, `Y`, `Z`: the cyclic
sum of `⁅∇_X, K(Y, Z)⁆` equals the cyclic sum of `K(⁅X, Y⁆, Z)`, as `R`-linear
endomorphisms of `M`. -/
theorem lie_evalDerivation_evalCurvature_cyclic (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (X Y Z : Derivation R A A) :
    ⁅c.evalDerivation X, (c.evalCurvature Y Z).restrictScalars R⁆ +
        ⁅c.evalDerivation Y, (c.evalCurvature Z X).restrictScalars R⁆ +
          ⁅c.evalDerivation Z, (c.evalCurvature X Y).restrictScalars R⁆ =
      (c.evalCurvature ⁅X, Y⁆ Z + c.evalCurvature ⁅Y, Z⁆ X +
        c.evalCurvature ⁅Z, X⁆ Y).restrictScalars R := by
  -- After Katz's formula this is the Jacobi identity for `∇_X, ∇_Y, ∇_Z` and for `X, Y, Z`.
  have h := congrArg c.evalDerivation (lie_jacobi X Y Z)
  have h' := lie_jacobi (c.evalDerivation X) (c.evalDerivation Y) (c.evalDerivation Z)
  simp only [map_add, map_zero] at h
  simp only [LinearMap.restrictScalars_add, restrictScalars_evalCurvature, lie_sub]
  rw [← lie_skew (c.evalDerivation ⁅X, Y⁆), ← lie_skew (c.evalDerivation ⁅Y, Z⁆),
    ← lie_skew (c.evalDerivation ⁅Z, X⁆), ← lie_skew ⁅X, Y⁆ Z, ← lie_skew ⁅Y, Z⁆ X,
    ← lie_skew ⁅Z, X⁆ Y]
  simp only [map_neg]
  linear_combination (norm := abel) h' - h

end Kaehler

end TauCeti.ModuleConnection
