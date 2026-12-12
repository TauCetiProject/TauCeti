/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import TauCeti.Geometry.Sphere.LinearIsometry
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The one-point compactification of `ℝ^k` as a sphere with a prescribed basepoint

The unit sphere `S^k ⊆ ℝ^(k+1)` is homeomorphic to the one-point compactification of `ℝ^k`
(Mathlib's `onePointEquivSphereOfFinrankEq`), with `∞` going to a point of the sphere that is
determined by that construction. Composing with a linear isometry of `ℝ^(k+1)` moving this point,
which exists because the linear isometry group acts transitively on the unit sphere, sends `∞` to
any prescribed basepoint.

Through this homeomorphism, a linear automorphism `A` of `ℝ^k`, extended to the one-point
compactification, becomes a homeomorphism of `S^k` fixing the basepoint
(`ContinuousLinearEquiv.onePointSphereHomeomorph`).

## Main declarations

* `TauCeti.onePointHomeomorphSphere`: `OnePoint (Fin k → ℝ) ≃ₜ S^k` sending `∞` to a basepoint.
* `TauCeti.onePointHomeomorphSphere_infty`: it sends `∞` to the prescribed basepoint.
* `TauCeti.onePointSphereChart`: the chart `ℝ^k → S^k` of the complement of the basepoint, an
  open embedding (`TauCeti.isOpenEmbedding_onePointSphereChart`) onto the complement of the
  basepoint (`TauCeti.range_onePointSphereChart`).
* `TauCeti.onePointHomeomorphTopCatSphere`: the stereographic homeomorphism of the Riemann sphere
  `OnePoint ℂ` with the standard `2`-sphere `TopCat.sphere 2`.
* `ContinuousLinearEquiv.onePointSphereHomeomorph A s₀`: the homeomorphism of `S^k` induced by a
  linear automorphism `A` of `ℝ^k` through `OnePoint (Fin k → ℝ) ≃ₜ S^k`.
-/

public section

noncomputable section

open Metric OnePoint

namespace TauCeti

variable (k : ℕ)

/-- Mathlib's homeomorphism of the one-point compactification of `ℝ^k` with the unit sphere
`S^k ⊆ ℝ^(k+1)`. -/
private def onePointHomeomorphSphereAux :
    OnePoint (Fin k → ℝ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
  onePointEquivSphereOfFinrankEq (V := Fin k → ℝ) (ι := Fin (k + 1)) (by simp)

/-- The unit sphere `S^k ⊆ ℝ^(k+1)` is the one-point compactification of `ℝ^k` with `∞` at any
prescribed basepoint `s₀`: Mathlib's homeomorphism `onePointEquivSphereOfFinrankEq`, followed by a
linear isometry of `ℝ^(k+1)` moving the image of `∞` to `s₀`. -/
def onePointHomeomorphSphere (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    OnePoint (Fin k → ℝ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
  (onePointHomeomorphSphereAux k).trans
    (LinearIsometryEquiv.unitSphereIsometryEquiv
      (MulAction.exists_smul_eq (EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin (k + 1))) (onePointHomeomorphSphereAux k ∞) s₀).choose).toHomeomorph

/-- The homeomorphism sends `∞` to the prescribed basepoint. -/
@[simp]
theorem onePointHomeomorphSphere_infty (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    onePointHomeomorphSphere k s₀ ∞ = s₀ := by
  rw [onePointHomeomorphSphere, Homeomorph.trans_apply]
  exact (LinearIsometryEquiv.unitSphereIsometryEquiv_apply_eq_smul _ _).trans
    (MulAction.exists_smul_eq (EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (k + 1))) (onePointHomeomorphSphereAux k ∞) s₀).choose_spec

/-- The **chart `ℝ^k → S^k` of the complement of the basepoint** `s₀`: the inclusion of `ℝ^k` into
its one-point compactification, followed by the homeomorphism `onePointHomeomorphSphere k s₀`
sending `∞` to `s₀`. -/
def onePointSphereChart (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    C(Fin k → ℝ, sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  (onePointHomeomorphSphere k s₀).toContinuousMap.comp
    ⟨((↑) : (Fin k → ℝ) → OnePoint (Fin k → ℝ)), continuous_coe⟩

@[simp]
theorem onePointSphereChart_apply (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (v : Fin k → ℝ) : onePointSphereChart k s₀ v = onePointHomeomorphSphere k s₀ v :=
  (rfl)

/-- The chart `ℝ^k → S^k` of the complement of the basepoint is an open embedding. -/
theorem isOpenEmbedding_onePointSphereChart
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    Topology.IsOpenEmbedding (onePointSphereChart k s₀) :=
  (onePointHomeomorphSphere k s₀).isOpenEmbedding.comp isOpenEmbedding_coe

/-- The chart `ℝ^k → S^k` of the complement of the basepoint `s₀` has range exactly the
complement of `s₀`. -/
@[simp]
theorem range_onePointSphereChart (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    Set.range (onePointSphereChart k s₀) = {s₀}ᶜ := by
  conv_rhs => rw [← onePointHomeomorphSphere_infty k s₀]
  rw [← Set.image_singleton, ← (onePointHomeomorphSphere k s₀).image_compl, compl_infty,
    ← Set.range_comp]
  rfl

/-- The chart `ℝ^k → S^k` of the complement of the basepoint `s₀` never takes the value `s₀`. -/
theorem onePointSphereChart_ne (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (v : Fin k → ℝ) : onePointSphereChart k s₀ v ≠ s₀ := by
  simpa using Set.mem_range_self (f := onePointSphereChart k s₀) v

/-- The stereographic homeomorphism of the Riemann sphere with the standard `2`-sphere
`TopCat.sphere 2`, the unit sphere of `ℝ³`. -/
def onePointHomeomorphTopCatSphere : OnePoint ℂ ≃ₜ TopCat.sphere.{0} 2 :=
  (onePointEquivSphereOfFinrankEq (by simp)).trans Homeomorph.ulift.symm

/-- The point of the unit sphere of `ℝ³` underlying the image of `x` under the stereographic
homeomorphism `S² ≃ₜ TopCat.sphere 2` is its image under Mathlib's
`onePointEquivSphereOfFinrankEq`. -/
@[simp]
theorem onePointHomeomorphTopCatSphere_apply_down (x : OnePoint ℂ) :
    ULift.down (α := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (onePointHomeomorphTopCatSphere x) =
      onePointEquivSphereOfFinrankEq (by simp) x :=
  (rfl)

/-- The inverse of the stereographic homeomorphism `S² ≃ₜ TopCat.sphere 2` sends a point of the
unit sphere of `ℝ³` to its preimage under Mathlib's `onePointEquivSphereOfFinrankEq`. -/
@[simp]
theorem onePointHomeomorphTopCatSphere_symm_apply_up
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    onePointHomeomorphTopCatSphere.symm (ULift.up y) =
      (onePointEquivSphereOfFinrankEq (by simp)).symm y :=
  (rfl)

end TauCeti

namespace ContinuousLinearEquiv

variable {k : ℕ}

/-- The **homeomorphism of the sphere induced by a linear automorphism** `A` of `ℝ^k`: the
extension of `A` to the one-point compactification `OnePoint ℝ^k`, read on the sphere `S^k`
through the homeomorphism `TauCeti.onePointHomeomorphSphere k s₀` sending `∞` to `s₀`. It fixes
`s₀` (`ContinuousLinearEquiv.onePointSphereHomeomorph_self`). -/
def onePointSphereHomeomorph (A : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ))
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
  (TauCeti.onePointHomeomorphSphere k s₀).symm.trans
    (A.toHomeomorph.onePointCongr.trans (TauCeti.onePointHomeomorphSphere k s₀))

/-- Read through `OnePoint ℝ^k ≃ₜ S^k`, the homeomorphism of the sphere induced by `A` is the
extension of `A` to the one-point compactification. -/
@[simp]
theorem onePointSphereHomeomorph_onePointHomeomorphSphere (A : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ))
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (x : OnePoint (Fin k → ℝ)) :
    A.onePointSphereHomeomorph s₀ (TauCeti.onePointHomeomorphSphere k s₀ x) =
      TauCeti.onePointHomeomorphSphere k s₀ (OnePoint.map A x) := by
  simp [onePointSphereHomeomorph]

/-- The homeomorphism of the sphere induced by `A` fixes the basepoint `s₀`, the image of `∞`. -/
@[simp]
theorem onePointSphereHomeomorph_self (A : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ))
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    A.onePointSphereHomeomorph s₀ s₀ = s₀ := by
  simpa using A.onePointSphereHomeomorph_onePointHomeomorphSphere s₀ ∞

/-- The inverse of the homeomorphism of the sphere induced by `A` is the one induced by `A⁻¹`. -/
@[simp]
theorem onePointSphereHomeomorph_symm (A : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ))
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    (A.onePointSphereHomeomorph s₀).symm = A.symm.onePointSphereHomeomorph s₀ := by
  ext1 y
  obtain ⟨x, rfl⟩ := (TauCeti.onePointHomeomorphSphere k s₀).surjective y
  rw [Homeomorph.symm_apply_eq, onePointSphereHomeomorph_onePointHomeomorphSphere,
    onePointSphereHomeomorph_onePointHomeomorphSphere]
  induction x using OnePoint.rec with
  | infty => rfl
  | coe v => simp

/-- On the sphere `S⁰`, the homeomorphism induced by an automorphism of the point `ℝ⁰` is the
identity. -/
theorem onePointSphereHomeomorph_of_fin_zero (A : (Fin 0 → ℝ) ≃L[ℝ] (Fin 0 → ℝ))
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) :
    A.onePointSphereHomeomorph s₀ = Homeomorph.refl _ := by
  ext1 y
  obtain ⟨x, rfl⟩ := (TauCeti.onePointHomeomorphSphere 0 s₀).surjective y
  -- On the point `ℝ⁰`, the automorphism `A` fixes every vector.
  have hA : (OnePoint.map A x : OnePoint (Fin 0 → ℝ)) = x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe v => simp [Subsingleton.elim (A v) v]
  simp [hA]

end ContinuousLinearEquiv
