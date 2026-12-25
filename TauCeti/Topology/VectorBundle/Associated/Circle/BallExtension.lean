/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Topology.FiberBundle.Principal.Trivialization.Basic
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Analysis.Normed.Module.Sphere.LocallyPathConnected
import TauCeti.Topology.Circle.Extension
import TauCeti.Topology.FiberBundle.Principal.SectionExtension
import TauCeti.Topology.FiberBundle.Pullback
import TauCeti.Topology.FiberBundle.Trivialization
import TauCeti.Topology.VectorBundle.Associated.Circle.Homotopy

/-!
# Circle bundles extend trivially over balls of dimension at least three

Let `Y` be a Hausdorff space and `φ : D → Y` an embedded closed ball of dimension at least three
whose open ball has open image. A principal `U(1)`-bundle over `Y` which has a continuous section
outside the open ball has one over all of `Y`, extending the given section
(`TauCeti.PrincipalBundle.exists_continuous_section_extension_ball`). In cohomological terms the
restriction `H²(Y; ℤ) → H²(Y ∖ φ(int D); ℤ)` is injective on first Chern classes.

Over the ball the bundle has a section, since the ball is contractible. The two sections differ on
the boundary sphere by a map to the circle. The sphere has dimension at least two, so it is simply
connected and the map is `exp (i θ)` for a continuous function `θ`, which extends to the ball by
Tietze's theorem (`IsClosed.exists_circle_extension_of_simplyConnectedSpace`).

## Main results

* `TauCeti.PrincipalBundle.exists_continuous_section_extension_ball`: sections of circle bundles
  extend over embedded balls of dimension at least three.
-/

public section

open Bundle Metric Module Set Topology

namespace TauCeti.PrincipalBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  {L : Y → Type*} [TopologicalSpace (TotalSpace Circle L)] [∀ y, TopologicalSpace (L y)]
  [FiberBundle Circle L] [∀ y, MulAction Circleᵐᵒᵖ (L y)] [PrincipalBundle Circle L]

/-- **Sections of circle bundles extend over balls of dimension at least three.** Let `φ` embed
the closed unit ball of a real normed space `E` of finite dimension at least three in a Hausdorff
space `Y`, with the open unit ball going to an open set `U`. A section of a principal
`U(1)`-bundle over `Y` which is continuous outside `U` agrees there with a continuous section over
`Y`. -/
theorem exists_continuous_section_extension_ball (hE : 2 < finrank ℝ E)
    {φ : closedBall (0 : E) 1 → Y} (hφ : IsEmbedding φ) (hU : IsOpen (φ '' {x | ‖(x : E)‖ < 1}))
    {σ : ∀ y, L y} (hσ : ContinuousOn (fun y ↦ (⟨y, σ y⟩ : TotalSpace Circle L))
      (φ '' {x | ‖(x : E)‖ < 1})ᶜ) :
    ∃ σ' : ∀ y, L y, Continuous (fun y ↦ (⟨y, σ' y⟩ : TotalSpace Circle L)) ∧
      ∀ y ∉ φ '' {x | ‖(x : E)‖ < 1}, σ' y = σ y := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have := nonempty_fiber_of_nonempty Circle L
  have : CompactSpace (closedBall (0 : E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : ContractibleSpace (closedBall (0 : E) 1) :=
    (convex_closedBall (0 : E) 1).contractibleSpace ⟨0, by simp⟩
  -- The bundle is trivial over the ball.
  let f : C(closedBall (0 : E) 1, Y) := ⟨φ, hφ.continuous⟩
  obtain ⟨T⟩ := nonempty_globalTrivialization_of_contractibleSpace ((f : _ → Y) *ᵖ L)
  -- The preimage of the complement of the open ball is the unit sphere.
  have hS : φ ⁻¹' (φ '' {x | ‖(x : E)‖ < 1})ᶜ = (↑) ⁻¹' sphere (0 : E) 1 := by
    ext x
    have hx : ‖(x : E)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.property
    simp [hφ.injective.mem_set_image, hx.ge_iff_eq', eq_comm]
  let ψ : sphere (0 : E) 1 ≃ₜ φ ⁻¹' (φ '' {x | ‖(x : E)‖ < 1})ᶜ :=
    { toFun x := ⟨⟨x, sphere_subset_closedBall x.property⟩, hS.ge x.property⟩
      invFun x := ⟨x, hS.le x.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have : SimplyConnectedSpace (sphere (0 : E) 1) :=
    simplyConnectedSpace_sphere_of_lt_finrank hE 0 zero_le_one
  have := ψ.symm.toHomotopyEquiv.simplyConnectedSpace
  have : LocallyPathConnectedSpace (sphere (0 : E) 1) := locallyPathConnectedSpace_sphere 0 1
  have := ψ.locallyPathConnectedSpace
  obtain ⟨σ', hσ', h⟩ := exists_continuous_section_extension hU.isClosed_compl
    (hφ.continuous.isClosedEmbedding hφ.injective)
    (by simp) hσ (τ := T.sectionValue)
    ((Pullback.continuous_lift _ _ _).comp T.continuous_sectionValue)
    (hU.isClosed_compl.preimage hφ.continuous).exists_circle_extension_of_simplyConnectedSpace
  exact ⟨σ', hσ', h⟩

end TauCeti.PrincipalBundle
