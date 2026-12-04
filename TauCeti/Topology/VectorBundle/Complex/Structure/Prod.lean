/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.Structure
public import Mathlib.Topology.FiberBundle.Constructions

/-!
# Complex linear isomorphisms out of a sum of complex vector bundles

Let `J₁` and `J₂` be continuous complex structures on real vector bundles `V₁` and `V₂` over `B`,
and `K` one on a real vector bundle `W` over `B'`. A family of real linear isomorphisms
`e b : V₁ b × V₂ b ≃ W (f b)` over a map `f : B → B'` that intertwines `J₁ b × J₂ b` with
`K (f b)` is a family of complex linear isomorphisms
`J₁.Fiber b × J₂.Fiber b ≃ K.Fiber (f b)` from the fibres of the sum `J₁.Fiber ×ᵇ J₂.Fiber` of the
complex vector bundles (`TauCeti.Bundle.ContinuousComplexStructure.prodFiberEquivOfIntertwines`).
It is continuous on total spaces as soon as `e` is continuous on the total space of the real sum
`V₁ ×ᵇ V₂` (`TauCeti.Bundle.ContinuousComplexStructure.continuous_prodFiberEquivOfIntertwines`),
since the total space of `J₁.Fiber ×ᵇ J₂.Fiber` is that of `V₁ ×ᵇ V₂`
(`TauCeti.Bundle.ContinuousComplexStructure.continuous_prodTotalSpace`). This is the two-summand
form of `TauCeti.Bundle.ContinuousComplexStructure.fiberEquivOfIntertwines`; with the naturality of
the first Chern class it compares `c₁(J₁.Fiber ⊕ J₂.Fiber)` with `f^* c₁(K.Fiber)`, for instance for
the splitting of the restricted tangent bundle of an almost complex submanifold into its tangent
and normal bundles.
-/

public section

noncomputable section

open Bundle Module

namespace TauCeti.Bundle.ContinuousComplexStructure

variable {B : Type*} [TopologicalSpace B]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {V₁ : B → Type*} [∀ b, AddCommGroup (V₁ b)] [∀ b, Module ℝ (V₁ b)] [∀ b, TopologicalSpace (V₁ b)]
  [∀ b, IsTopologicalAddGroup (V₁ b)] [∀ b, ContinuousSMul ℝ (V₁ b)]
  [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {V₂ : B → Type*} [∀ b, AddCommGroup (V₂ b)] [∀ b, Module ℝ (V₂ b)] [∀ b, TopologicalSpace (V₂ b)]
  [∀ b, IsTopologicalAddGroup (V₂ b)] [∀ b, ContinuousSMul ℝ (V₂ b)]
  [TopologicalSpace (TotalSpace F₂ V₂)] [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  {B' : Type*} [TopologicalSpace B']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : B' → Type*} [∀ b, AddCommGroup (W b)] [∀ b, Module ℝ (W b)] [∀ b, TopologicalSpace (W b)]
  [∀ b, IsTopologicalAddGroup (W b)] [∀ b, ContinuousSMul ℝ (W b)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  (J₁ : ContinuousComplexStructure F₁ V₁) (J₂ : ContinuousComplexStructure F₂ V₂)
  (K : ContinuousComplexStructure F' W) {f : B → B'} (e : ∀ b, (V₁ b × V₂ b) ≃L[ℝ] W (f b))
  (he : ∀ b v₁ v₂, e b (J₁ b v₁, J₂ b v₂) = K (f b) (e b (v₁, v₂)))

/-- A family of real linear isomorphisms `e b : V₁ b × V₂ b ≃ W (f b)` intertwining `J₁ b × J₂ b`
with `K (f b)`, as complex linear isomorphisms `J₁.Fiber b × J₂.Fiber b ≃ K.Fiber (f b)`. -/
def prodFiberEquivOfIntertwines (b : B) : (J₁.Fiber b × J₂.Fiber b) ≃L[ℂ] K.Fiber (f b) where
  toFun v := (K.fiberEquiv (f b)).symm (e b (J₁.fiberEquiv b v.1, J₂.fiberEquiv b v.2))
  invFun w := ((J₁.fiberEquiv b).symm (((e b).symm (K.fiberEquiv (f b) w)).1),
    (J₂.fiberEquiv b).symm (((e b).symm (K.fiberEquiv (f b) w)).2))
  map_add' v w := by
    apply (K.fiberEquiv (f b)).injective
    simp only [Prod.fst_add, Prod.snd_add, map_add, ContinuousLinearEquiv.apply_symm_apply,
      ← Prod.mk_add_mk]
  map_smul' z v := by
    apply (K.fiberEquiv (f b)).injective
    rw [RingHom.id_apply, fiberEquiv_smul, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, Prod.smul_fst, Prod.smul_snd, fiberEquiv_smul,
      fiberEquiv_smul, ← he, ← (e b).map_smul, ← (e b).map_smul, ← (e b).map_add]
    -- Both sides apply `e b` to `re z • (v₁, v₂) + im z • (J₁ v₁, J₂ v₂)`, componentwise.
    rfl
  left_inv v := by simp
  right_inv w := by simp
  continuous_toFun := (K.fiberEquiv (f b)).symm.continuous.comp ((e b).continuous.comp
    (((J₁.fiberEquiv b).continuous.comp continuous_fst).prodMk
      ((J₂.fiberEquiv b).continuous.comp continuous_snd)))
  continuous_invFun :=
    ((J₁.fiberEquiv b).symm.continuous.comp (continuous_fst.comp ((e b).symm.continuous.comp
      (K.fiberEquiv (f b)).continuous))).prodMk
    ((J₂.fiberEquiv b).symm.continuous.comp (continuous_snd.comp ((e b).symm.continuous.comp
      (K.fiberEquiv (f b)).continuous)))

/-- The complex linear isomorphism `J₁.prodFiberEquivOfIntertwines J₂ K e he b` is `e b` on the
underlying vectors. -/
theorem prodFiberEquivOfIntertwines_apply (b : B) (v : J₁.Fiber b × J₂.Fiber b) :
    J₁.prodFiberEquivOfIntertwines J₂ K e he b v =
      (K.fiberEquiv (f b)).symm (e b (J₁.fiberEquiv b v.1, J₂.fiberEquiv b v.2)) :=
  (rfl)

/-- Read in `W`, the complex linear isomorphism is `e b`. -/
@[simp]
theorem fiberEquiv_prodFiberEquivOfIntertwines (b : B) (v : J₁.Fiber b × J₂.Fiber b) :
    K.fiberEquiv (f b) (J₁.prodFiberEquivOfIntertwines J₂ K e he b v) =
      e b (J₁.fiberEquiv b v.1, J₂.fiberEquiv b v.2) :=
  (K.fiberEquiv (f b)).apply_symm_apply _

section Continuity

variable [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] [FiniteDimensional ℝ F']
  (G₁ : Type*) [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  [Fact (finrank ℝ F₁ = 2 * finrank ℂ G₁)]
  (G₂ : Type*) [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [FiniteDimensional ℂ G₂]
  [Fact (finrank ℝ F₂ = 2 * finrank ℂ G₂)]
  (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ F' = 2 * finrank ℂ G')]

/-- The identity of the fibres, from the total space of `J₁.Fiber ×ᵇ J₂.Fiber` to that of
`V₁ ×ᵇ V₂`, is continuous. -/
theorem continuous_prodTotalSpace :
    Continuous fun p : TotalSpace (G₁ × G₂) (J₁.Fiber ×ᵇ J₂.Fiber) ↦
      (⟨p.proj, (J₁.fiberEquiv p.proj p.snd.1, J₂.fiberEquiv p.proj p.snd.2)⟩ :
        TotalSpace (F₁ × F₂) (V₁ ×ᵇ V₂)) := by
  have hd := (FiberBundle.Prod.isInducing_diag G₁ J₁.Fiber G₂ J₂.Fiber).continuous
  refine (FiberBundle.Prod.isInducing_diag F₁ V₁ F₂ V₂).continuous_iff.2 ?_
  exact (((J₁.totalSpaceHomeomorph G₁).continuous.comp (continuous_fst.comp hd)).prodMk
    ((J₂.totalSpaceHomeomorph G₂).continuous.comp (continuous_snd.comp hd))).congr fun p ↦ by
      simp

/-- The complex linear isomorphisms `J₁.prodFiberEquivOfIntertwines J₂ K e he` are continuous on
total spaces whenever the real linear isomorphisms `e` are. -/
theorem continuous_prodFiberEquivOfIntertwines
    (hc : Continuous fun p : TotalSpace (F₁ × F₂) (V₁ ×ᵇ V₂) ↦
      TotalSpace.mk' F' (f p.proj) (e p.proj p.snd)) :
    Continuous fun p : TotalSpace (G₁ × G₂) (J₁.Fiber ×ᵇ J₂.Fiber) ↦
      TotalSpace.mk' G' (f p.proj) (J₁.prodFiberEquivOfIntertwines J₂ K e he p.proj p.snd) :=
  (((K.totalSpaceHomeomorph G').symm.continuous.comp hc).comp
    (J₁.continuous_prodTotalSpace J₂ G₁ G₂)).congr fun p ↦ by
      rw [Function.comp_apply, Function.comp_apply, totalSpaceHomeomorph_symm_apply,
        prodFiberEquivOfIntertwines_apply]

end Continuity

end TauCeti.Bundle.ContinuousComplexStructure
