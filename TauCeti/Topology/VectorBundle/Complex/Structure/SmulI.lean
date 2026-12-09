/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.Structure
public import TauCeti.Topology.VectorBundle.Complex.SmulI
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv

/-!
# Multiplication by `i` as a continuous complex structure

Fibrewise multiplication by `i` on a complex vector bundle `W → B` with model fibre `G` is a
continuous complex structure on the underlying real bundle
(`TauCeti.Bundle.ContinuousComplexStructure.smulI`). Its complex vector bundle is `W` again: the
identity of the fibres is complex linear
(`TauCeti.Bundle.ContinuousComplexStructure.smulIFiberEquiv`), so the two have the same Euler class
(`TauCeti.Bundle.ContinuousComplexStructure.complexEulerClass_fiber_smulI`). The point is that the
complex vector bundle of a continuous complex structure may be given any model fibre `H` of the
right dimension, so this changes the model fibre of `W` from `G` to `H` without changing its
fibres or its Euler class. For instance a complex line bundle built with the model fibre
`Fin 1 → ℂ` becomes a complex line bundle with model fibre `ℂ`.
-/

public section

noncomputable section

open Bundle Module

universe w

namespace TauCeti.Bundle.ContinuousComplexStructure

variable {B : Type w} [TopologicalSpace B]
  {G : Type w} [NormedAddCommGroup G] [NormedSpace ℂ G]
  {W : B → Type w} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℂ (W x)] [TopologicalSpace (TotalSpace G W)] [FiberBundle G W]
  [VectorBundle ℂ G W]

local instance instVectorBundleRealSmulI : VectorBundle ℝ G W :=
  VectorBundle.restrictScalars ℝ ℂ G W

local instance instContinuousSMulRealSmulI (x : B) : ContinuousSMul ℝ (W x) :=
  IsScalarTower.continuousSMul ℂ

variable (G W) in
/-- **Multiplication by `i`** on the fibres of a complex vector bundle, as a continuous complex
structure on the underlying real vector bundle. -/
def smulI : ContinuousComplexStructure G W where
  toFun x := Complex.smulIEquiv (W x)
  comp_self x := ContinuousLinearMap.ext fun v ↦ by simp [smul_smul]
  continuous := continuous_smulIEquiv_bundle

@[simp]
theorem smulI_apply (x : B) (v : W x) : smulI G W x v = Complex.I • v :=
  Complex.smulIEquiv_apply v

variable (G W) in
/-- The identity of the fibres, from the complex vector bundle of `smulI G W` to `W`, is complex
linear. -/
def smulIFiberEquiv (x : B) : (smulI G W).Fiber x ≃L[ℂ] W x :=
  { (smulI G W).fiberEquiv x with
    map_smul' := fun z v ↦ by
      -- State the goal through `fiberEquiv` rather than the `toFun` field of the structure.
      change (smulI G W).fiberEquiv x (z • v) = z • (smulI G W).fiberEquiv x v
      rw [fiberEquiv_smul, smulI_apply, ← algebraMap_smul ℂ z.re, ← algebraMap_smul ℂ z.im,
        smul_smul, ← add_smul]
      congr 1
      simp }

@[simp]
theorem smulIFiberEquiv_apply (x : B) (v : (smulI G W).Fiber x) : smulIFiberEquiv G W x v = v :=
  (smulI G W).fiberEquiv_apply x v

@[simp]
theorem smulIFiberEquiv_symm_apply (x : B) (v : W x) : (smulIFiberEquiv G W x).symm v = v :=
  (smulI G W).fiberEquiv_symm_apply x v

/-- **The complex vector bundle of multiplication by `i` has the Euler class of `W`**, for any model
fibre `H` of the same dimension as `G`. -/
theorem complexEulerClass_fiber_smulI [FiniteDimensional ℂ G] (H : Type w) [NormedAddCommGroup H]
    [NormedSpace ℂ H] [FiniteDimensional ℂ H] [Fact (finrank ℝ G = 2 * finrank ℂ H)] {r : ℕ}
    (hH : finrank ℂ H = r + 1) (hG : finrank ℂ G = r + 1) :
    complexEulerClass H (smulI G W).Fiber hH = complexEulerClass G W hG :=
  complexEulerClass_eq_of_fiberwise hG hH (φ := smulIFiberEquiv G W)
    (((smulI G W).totalSpaceHomeomorph H).continuous.congr fun v ↦ by
      rw [totalSpaceHomeomorph_apply]
      rfl)

end TauCeti.Bundle.ContinuousComplexStructure
