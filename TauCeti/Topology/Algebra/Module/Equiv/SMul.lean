/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import TauCeti.Algebra.Module.Equiv.Basic

/-!
# Rescaling continuous linear equivalences

A continuous linear equivalence `T : E ≃L[𝕜] F` over a semifield can be multiplied by a nonzero
scalar `d`; the result is again a continuous linear equivalence, whose inverse is `d⁻¹ • T⁻¹`.
The construction uses Mathlib's `ContinuousLinearEquiv.ofContinuousLinearMap`.

Dually, multiplying a continuous linear map by a nonzero scalar `c` is composing it with the
scalar equivalence `ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)`, so results about
composition with equivalences apply to scalar multiples. As a continuous linear map, the scalar
equivalence of a group element `g` is `g • id`, and its inverse is `g⁻¹ • id`
(`ContinuousLinearEquiv.coe_smulLeft`, `ContinuousLinearEquiv.coe_smulLeft_symm`), for any group
acting as `smulLeft` requires; pointwise, the inverse acts as `g⁻¹`
(`ContinuousLinearEquiv.smulLeft_symm_apply`). More generally, the inverse of any continuous linear
equivalence acting as `x ↦ c • x` acts as `x ↦ c⁻¹ • x`
(`ContinuousLinearEquiv.symm_apply_of_eq_smul`). Over a commutative ring acting on a free module,
the scalar equivalence of a unit `u` has determinant `u ^ rank`
(`ContinuousLinearEquiv.det_coe_smulLeft`).

For the plain linear equivalence `LinearEquiv.smulOfUnit a` of a unit `a` of a topological ring
acting continuously on `M`, the inverse evaluated at a fixed vector depends continuously on `a`
in the topology of the units (`LinearEquiv.continuous_smulOfUnit_symm_apply`).
-/

public section

namespace ContinuousLinearEquiv

variable {𝕜 E F : Type*} [Semifield 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousConstSMul 𝕜 E]
  [ContinuousConstSMul 𝕜 F]

/-- Rescaling a continuous linear equivalence by a nonzero scalar `d` gives a continuous linear
equivalence, whose inverse is the inverse rescaled by `d⁻¹`. -/
theorem exists_coe_eq_smul (T : E ≃L[𝕜] F) {d : 𝕜} (hd : d ≠ 0) :
    ∃ U : E ≃L[𝕜] F, (U : E →L[𝕜] F) = d • (T : E →L[𝕜] F) ∧
      (U.symm : F →L[𝕜] E) = d⁻¹ • (T.symm : F →L[𝕜] E) :=
  ⟨.ofContinuousLinearMap (d • (T : E →L[𝕜] F)) (d⁻¹ • (T.symm : F →L[𝕜] E))
    (by simp [smul_smul, hd]) (by simp [smul_smul, hd]), by simp, by simp⟩

section Dilation

variable {R 𝕜 M : Type*} [Semiring R] [DivisionSemiring 𝕜] [AddCommMonoid M] [Module R M]
  [Module 𝕜 M] [TopologicalSpace M]

/-- The inverse of the dilation `x ↦ c x` is the dilation by `c⁻¹`. If `c = 0`, then `M` is
trivial. -/
theorem symm_apply_of_eq_smul {e : M ≃L[R] M} {c : 𝕜} (he : ∀ x, e x = c • x) (x : M) :
    e.symm x = c⁻¹ • x := by
  rcases eq_or_ne c 0 with rfl | hc
  · have hx : x = 0 := by simpa using he (e.symm x)
    rw [hx, map_zero, smul_zero]
  · rw [e.symm_apply_eq, he, smul_inv_smul₀ hc]

end Dilation

end ContinuousLinearEquiv

namespace ContinuousLinearMap

variable {𝕜 M M₂ : Type*} [Semifield 𝕜]
  [TopologicalSpace M] [AddCommMonoid M] [Module 𝕜 M]
  [TopologicalSpace M₂] [AddCommMonoid M₂] [Module 𝕜 M₂] [ContinuousConstSMul 𝕜 M₂]

/-- Multiplying by a nonzero scalar is composing with the corresponding scalar equivalence. -/
theorem smul_eq_smulLeft_comp {c : 𝕜} (hc : c ≠ 0) (f : M →L[𝕜] M₂) :
    c • f = (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc) : M₂ ≃L[𝕜] M₂) ∘L f := by
  ext; simp

end ContinuousLinearMap

namespace ContinuousLinearEquiv

variable {R M G : Type*} [Semiring R] [TopologicalSpace M] [AddCommMonoid M] [Module R M]
  [Group G] [DistribMulAction G M] [ContinuousConstSMul G M] [SMulCommClass G R M]

/-- The scalar equivalence `smulLeft g` of a group element `g` is `g • id` as a continuous linear
map. The action of `G` on continuous linear maps uses `SMulCommClass.symm`. -/
theorem coe_smulLeft (g : G) :
    haveI := SMulCommClass.symm G R M
    ((smulLeft g : M ≃L[R] M) : M →L[R] M) = g • ContinuousLinearMap.id R M := by
  ext v
  rw [coe_coe, smulLeft_apply_apply, _root_.smul_apply, ContinuousLinearMap.id_apply]

/-- The inverse of the scalar equivalence `smulLeft g` acts as `g⁻¹`. -/
@[simp]
theorem smulLeft_symm_apply (g : G) (v : M) : (smulLeft g : M ≃L[R] M).symm v = g⁻¹ • v := by
  rw [symm_apply_eq, smulLeft_apply_apply, smul_inv_smul]

/-- The inverse of the scalar equivalence `smulLeft g` is `g⁻¹ • id` as a continuous linear map. -/
theorem coe_smulLeft_symm (g : G) :
    haveI := SMulCommClass.symm G R M
    (((smulLeft g : M ≃L[R] M).symm : M ≃L[R] M) : M →L[R] M) =
      g⁻¹ • ContinuousLinearMap.id R M := by
  ext v
  rw [_root_.smul_apply, ContinuousLinearMap.id_apply, coe_coe, smulLeft_symm_apply]

end ContinuousLinearEquiv

namespace ContinuousLinearEquiv

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [TopologicalSpace M] [ContinuousConstSMul R M]

/-- The scalar equivalence `smulLeft u` of a unit `u` of a commutative ring acting on a free
module has determinant `u ^ rank`. -/
theorem det_coe_smulLeft (u : Rˣ) :
    LinearMap.det ((smulLeft u : M ≃L[R] M) : M →ₗ[R] M) = (u : R) ^ Module.finrank R M := by
  have h : ((smulLeft u : M ≃L[R] M) : M →ₗ[R] M) = (u : R) • LinearMap.id :=
    LinearMap.ext fun v ↦ by simp [Units.smul_def]
  rw [h, LinearMap.det_smul, LinearMap.det_id, mul_one]

end ContinuousLinearEquiv

namespace LinearEquiv

variable {R M : Type*} [CommSemiring R] [TopologicalSpace R] [AddCommMonoid M] [Module R M]
  [TopologicalSpace M] [ContinuousSMul R M]

/-- The inverse of multiplication by a unit `a`, evaluated at a fixed vector `y`, depends
continuously on `a`: it is `a⁻¹ • y`, and inversion is continuous on the units. -/
theorem continuous_smulOfUnit_symm_apply (y : M) :
    Continuous fun a : Rˣ ↦ (smulOfUnit a : M ≃ₗ[R] M).symm y := by
  simp_rw [smulOfUnit_symm_apply]
  exact Units.continuous_coe_inv.smul continuous_const

end LinearEquiv
