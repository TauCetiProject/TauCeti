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

/-!
# Vector-valued kernels for level forms

Riesz representation turns a family of continuous linear tests `L g : M →L[𝕜] 𝕜` that is
left `Γ`-invariant and right covariant into a vector-valued level form
(`Representation.levelFormsOfDual`). Level forms can be integrated in an auxiliary variable
without losing the level laws (`Representation.levelFormsIntegral`), and the stabilizer-weighted
class-sum pairing of such an integral with a level form is the integral of the pairings
(`Representation.doubleCosetClassSum_inner_levelFormsIntegral`).

These are the kernel and pairing steps of `New.DescentPair.vectorKernelForm` and
`New.DescentPair.inner_thetaLift` in `grh/src/New/Determinant/Norms/VectorKernel.lean` and
`grh/src/New/Determinant/Norms/AdjointThetaLift.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC), as adapted in TauCetiProject/TauCeti#50310 by sqrt-of-2.
-/

public noncomputable section

open MeasureTheory MulOpposite TauCeti
open scoped InnerProductSpace

namespace Representation

variable {𝕜 G M : Type*} [RCLike 𝕜] [Group G] {J Γ : Subgroup G}
  [NormedAddCommGroup M]

section Dual

variable [InnerProductSpace 𝕜 M] [CompleteSpace M] {ρ : Representation 𝕜 Jᵐᵒᵖ M}

/-- The vector-valued level form whose value at `g` is the Riesz representative of the
continuous linear test `L g`. The tests are left `Γ`-invariant, and their right covariance
`L (g * u) (ρ (op u) v) = L g v` is contragredient to the isometric coefficient action. -/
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
    let A : M →ₗᵢ[𝕜] M := ⟨ρ (op u), (hρ u).norm_map_of_map_zero (map_zero _)⟩
    have hA (x y : M) : ⟪ρ (op u) x, ρ (op u) y⟫_𝕜 = ⟪x, y⟫_𝕜 := A.inner_map_map x y
    -- write `v` as `ρ (op u)` of the vector `ρ (op u)⁻¹ v`
    rw [← ρ.self_inv_apply (op u) v, InnerProductSpace.toDual_symm_apply, hright, hA,
      InnerProductSpace.toDual_symm_apply]

/-- The scalar test is recovered by pairing with its representing level form. -/
@[simp] theorem inner_levelFormsOfDual_apply
    (hρ : ∀ u : J, Isometry (ρ (op u))) (L : G → M →L[𝕜] 𝕜)
    (hleft : ∀ γ ∈ Γ, ∀ g, L (γ * g) = L g)
    (hright : ∀ (u : J) g v, L (g * u) (ρ (op u) v) = L g v) (g : G) (v : M) :
    ⟪(ρ.levelFormsOfDual hρ L hleft hright : G → M) g, v⟫_𝕜 = L g v :=
  InnerProductSpace.toDual_symm_apply

/-- The representing form is the only level form whose pairings recover the tests. -/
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

/-- The pointwise Bochner integral `g ↦ ∫ x, K x g ∂μ` of a family of level forms, for a
continuous coefficient action. It is defined for every family: where `x ↦ K x g` is not
integrable its value is the Bochner junk value `0`, and the level laws still hold. -/
def levelFormsIntegral (ρ : Representation 𝕜 Jᵐᵒᵖ M) {Γ : Subgroup G}
    (hρ : ∀ u : J, Continuous (ρ (op u))) (μ : Measure X) (K : X → ρ.levelForms Γ) :
    ρ.levelForms Γ := by
  refine ⟨fun g ↦ ∫ x, (K x : G → M) g ∂μ, mem_levelForms_iff.mpr ⟨?_, ?_⟩⟩
  · intro γ hγ g
    simp only [levelForms_apply_mul_left (K _) hγ]
  · intro u g
    simp only [levelForms_apply_mul_right]
    -- `ρ (op u)` is a continuous linear equivalence with inverse `ρ (op u⁻¹)`; `simp` checks the
    -- two inverse laws through `Representation.self_inv_apply` and `inv_self_apply`
    let e : M ≃L[𝕜] M := .ofContinuousLinearMap ⟨ρ (op u), hρ u⟩ ⟨ρ (op u⁻¹), hρ u⁻¹⟩
      (ContinuousLinearMap.ext fun v ↦ by simp)
      (ContinuousLinearMap.ext fun v ↦ by simp)
    exact e.integral_comp_comm fun x ↦ (K x : G → M) g

/-- Evaluation of the pointwise integral is the integral of the evaluations. -/
@[simp] theorem levelFormsIntegral_apply
    (hρ : ∀ u : J, Continuous (ρ (op u))) (K : X → ρ.levelForms Γ) (g : G) :
    (ρ.levelFormsIntegral hρ μ K : G → M) g = ∫ x, (K x : G → M) g ∂μ := (rfl)

end Integral

variable [InnerProductSpace 𝕜 M] {ρ : Representation 𝕜 Jᵐᵒᵖ M}

/-- Pairing an integrated kernel with a level form gives the integral of the pairings, with the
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

/-- The adjoint pairing for a scalar source function `y`: pairing the integral of `y x • θ x` with
a level form `F` in the class sum gives the integral of `conj (y x)` times the class-sum pairing
of `θ x` with `F`. -/
theorem doubleCosetClassSum_inner_levelFormsIntegral_smul [CompleteSpace M]
    [Finite (DoubleCoset.Quotient (Γ : Set G) J)]
    (hρ : ∀ u : J, Continuous (ρ (op u))) (y : X → 𝕜) (θ : X → ρ.levelForms Γ)
    (F : ρ.levelForms Γ)
    (hK : ∀ q : DoubleCoset.Quotient (Γ : Set G) J,
      Integrable (fun x ↦ y x • (θ x : G → M) q.out) μ) :
    doubleCosetClassSum Γ J (fun g ↦ ⟪(ρ.levelFormsIntegral hρ μ (fun x ↦ y x • θ x) : G → M) g,
      (F : G → M) g⟫_𝕜) =
      ∫ x, starRingEnd 𝕜 (y x) *
        doubleCosetClassSum Γ J (fun g ↦ ⟪(θ x : G → M) g, (F : G → M) g⟫_𝕜) ∂μ := by
  rw [doubleCosetClassSum_inner_levelFormsIntegral hρ _ F hK]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  -- the inner product is conjugate-linear in its first argument
  simp only [Submodule.coe_smul, Pi.smul_apply, inner_smul_left, ← smul_eq_mul,
    ← doubleCosetClassSum_smul]
  -- `c • f` is `fun g ↦ c • f g` by definition of the scalar action on functions
  rfl

end Representation
