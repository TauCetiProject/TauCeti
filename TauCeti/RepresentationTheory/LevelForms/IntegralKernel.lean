/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import TauCeti.RepresentationTheory.LevelForms.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Vector-valued kernels for level forms

Riesz representation converts equivariant scalar tests into a vector-valued level form.
One can integrate such kernels in the source variable without losing the target level law.
Pairing the integral against a target form in the stabilizer-weighted class sum gives the
Petersson pairing with the class-sum descent.

This is the kernel and pairing step of `New.DescentPair.vectorKernelForm` and
`New.DescentPair.inner_thetaLift` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`,
`grh/src/New/Determinant/Norms/{VectorKernel,AdjointThetaLift}.lean`.
-/

public noncomputable section

open MeasureTheory MulOpposite TauCeti
open scoped InnerProductSpace

namespace Representation

variable {𝕜 G M : Type*} [RCLike 𝕜] [Group G] {J Γ : Subgroup G}
  [NormedAddCommGroup M]

section Dual

variable [InnerProductSpace 𝕜 M] [CompleteSpace M] {ρ : Representation 𝕜 Jᵐᵒᵖ M}

/-- The vector-valued level form representing a family of continuous linear tests.
The right covariance of the tests is contragredient to the coefficient action. -/
def levelFormsOfDual (ρ : Representation 𝕜 Jᵐᵒᵖ M) {Γ : Subgroup G}
    (hρ : ∀ u : J, Isometry (ρ (op u))) (L : G → M →L[𝕜] 𝕜)
    (hleft : ∀ γ ∈ Γ, ∀ g, L (γ * g) = L g)
    (hright : ∀ (u : J) g v, L (g * u) (ρ (op u) v) = L g v) : ρ.levelForms Γ := by
  refine ⟨fun g ↦ (InnerProductSpace.toDual 𝕜 M).symm (L g), mem_levelForms_iff.mpr ⟨?_, ?_⟩⟩
  · intro γ hγ g
    rw [hleft γ hγ g]
  · intro u g
    apply ext_inner_right 𝕜
    intro v
    let A₀ := LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.asGroupHom (op u))
    obtain ⟨w, hw⟩ := A₀.surjective v
    simp only [A₀, LinearMap.GeneralLinearGroup.coe_toLinearEquiv, asGroupHom_apply] at hw
    rw [← hw]
    let A : M →ₗᵢ[𝕜] M := ⟨ρ (op u), (hρ u).norm_map_of_map_zero (map_zero _)⟩
    exact (InnerProductSpace.toDual_symm_apply.trans (hright u g w)).trans
      (InnerProductSpace.toDual_symm_apply.symm.trans (A.inner_map_map _ _).symm)

/-- The scalar test is recovered by pairing with its representing level form. -/
@[simp] theorem inner_levelFormsOfDual_apply
    (hρ : ∀ u : J, Isometry (ρ (op u))) (L : G → M →L[𝕜] 𝕜)
    (hleft : ∀ γ ∈ Γ, ∀ g, L (γ * g) = L g)
    (hright : ∀ (u : J) g v, L (g * u) (ρ (op u) v) = L g v) (g : G) (v : M) :
    ⟪(ρ.levelFormsOfDual hρ L hleft hright : G → M) g, v⟫_𝕜 = L g v :=
  InnerProductSpace.toDual_symm_apply

/-- The representing form is uniquely determined by the scalar tests at all points. -/
theorem eq_levelFormsOfDual_iff
    (hρ : ∀ u : J, Isometry (ρ (op u))) (L : G → M →L[𝕜] 𝕜)
    (hleft : ∀ γ ∈ Γ, ∀ g, L (γ * g) = L g)
    (hright : ∀ (u : J) g v, L (g * u) (ρ (op u) v) = L g v) (F : ρ.levelForms Γ) :
    F = ρ.levelFormsOfDual hρ L hleft hright ↔ ∀ g v, ⟪(F : G → M) g, v⟫_𝕜 = L g v := by
  constructor
  · rintro rfl g v
    simp
  · intro h
    apply Subtype.ext
    exact funext fun g ↦ ext_inner_right 𝕜 fun v ↦ by simpa using h g v

end Dual

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [NormedSpace ℝ M]

section Integral

variable [NormedSpace 𝕜 M] {ρ : Representation 𝕜 Jᵐᵒᵖ M}

/-- Pointwise Bochner integration of level forms with continuous coefficient action preserves the
level laws. No integrability assumption is needed: the integrands at two points related by the
right action differ by a continuous linear equivalence, even in the nonintegrable case. -/
def levelFormsIntegral (ρ : Representation 𝕜 Jᵐᵒᵖ M) {Γ : Subgroup G}
    (hρ : ∀ u : J, Continuous (ρ (op u))) (μ : Measure X) (K : X → ρ.levelForms Γ) :
    ρ.levelForms Γ := by
  refine ⟨fun g ↦ ∫ x, (K x : G → M) g ∂μ, mem_levelForms_iff.mpr ⟨?_, ?_⟩⟩
  · intro γ hγ g
    simp only [levelForms_apply_mul_left (K _) hγ]
  · intro u g
    simp only [levelForms_apply_mul_right]
    let A := LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.asGroupHom (op u))
    have hA : (A : M → M) = ρ (op u) := by
      simp only [A, LinearMap.GeneralLinearGroup.coe_toLinearEquiv, asGroupHom_apply]
    have hAinv : (A.symm : M → M) = ρ (op u⁻¹) := by
      have he : LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.asGroupHom (op u⁻¹)) = A.symm := by
        rw [op_inv, map_inv, LinearMap.GeneralLinearGroup.toLinearEquiv_inv]
        rfl
      rw [← he, LinearMap.GeneralLinearGroup.coe_toLinearEquiv, asGroupHom_apply]
    have hc : Continuous (A : M → M) := hA.symm ▸ hρ u
    have hc' : Continuous (A.symm : M → M) := hAinv.symm ▸ hρ u⁻¹
    let A' : M ≃L[𝕜] M := ⟨A, hc, hc'⟩
    have hA' : (A' : M → M) = ρ (op u) := hA
    rw [← hA']
    exact A'.integral_comp_comm (fun x ↦ (K x : G → M) g)

/-- Evaluation of the pointwise integral is the integral of the evaluations. -/
@[simp] theorem levelFormsIntegral_apply
    (hρ : ∀ u : J, Continuous (ρ (op u))) (K : X → ρ.levelForms Γ) (g : G) :
    (ρ.levelFormsIntegral hρ μ K : G → M) g = ∫ x, (K x : G → M) g ∂μ := (rfl)

end Integral

variable [InnerProductSpace 𝕜 M] {ρ : Representation 𝕜 Jᵐᵒᵖ M}

/-- Pairing an integrated kernel with a level form gives the integral of the descent, with the
same stabilizer weights on both sides. Integrability is only required at the class representatives.
Taking `K x = f x • θ x` gives the adjoint pairing for a scalar source function `f`. -/
theorem doubleCosetClassSum_inner_levelFormsIntegral [CompleteSpace M]
    [Finite (DoubleCoset.Quotient (Γ : Set G) J)]
    (hρ : ∀ u : J, Continuous (ρ (op u))) (K : X → ρ.levelForms Γ) (F : ρ.levelForms Γ)
    (hK : ∀ q : DoubleCoset.Quotient (Γ : Set G) J,
      Integrable (fun x ↦ (K x : G → M) q.out) μ) :
    doubleCosetClassSum Γ J (fun g ↦ ⟪(ρ.levelFormsIntegral hρ μ K : G → M) g,
      (F : G → M) g⟫_𝕜) =
      ∫ x, doubleCosetClassSum Γ J (fun g ↦ ⟪(K x : G → M) g, (F : G → M) g⟫_𝕜) ∂μ := by
  classical
  let := Fintype.ofFinite (DoubleCoset.Quotient (Γ : Set G) J)
  simp only [doubleCosetClassSum_def, finsum_eq_sum_of_fintype, levelFormsIntegral_apply]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [integral_smul]
    exact congrArg (_ • ·) ((innerSLFlip 𝕜 ((F : G → M) q.out)).integral_comp_commSL
      RCLike.conj_smul (hK q)).symm
  · intro q _
    exact ((innerSLFlip 𝕜 ((F : G → M) q.out)).integrable_comp (hK q)).smul
      (𝕜 := ℚ) _

end Representation
