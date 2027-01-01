/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.Hom
import TauCeti.Topology.VectorBundle.Hom

/-!
# The trivial vector bundle: charts and linear maps into it

The trivial bundle `Bundle.Trivial B F` has the single global trivialization
`Bundle.Trivial.trivialization B F`, which is its preferred chart `trivializationAt` at every point.
So that chart reads every fibre identically
(`Bundle.Trivial.continuousLinearMapAt_trivializationAt_apply`), the form in which it appears when
the coordinates of a section of a bundle of forms or maps with values in a trivial bundle are
computed. Hence a linear map between fibres of trivial bundles is its own coordinate expression
(`Bundle.Trivial.inCoordinates_trivial`).

For fibrewise linear maps from a vector bundle `E` of finite rank to a fixed normed space `G`, that
is to the trivial bundle `B × G`, continuity as a section of the Hom bundle is continuity as a
`G`-valued function on the total space of `E` (`TauCeti.continuous_hom_trivial_iff`).
-/

public section

open Bundle

namespace Bundle.Trivial

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The chart of the trivial bundle at any point reads every fibre identically. -/
theorem continuousLinearMapAt_trivializationAt_apply (x₀ x : B) (z : F) :
    (trivializationAt F (Trivial B F) x₀).continuousLinearMapAt 𝕜 x z = z :=
  -- `trivializationAt` of the trivial bundle is `Bundle.Trivial.trivialization` by definition.
  ContinuousLinearMap.ext_iff.mp (continuousLinearMapAt_trivialization 𝕜 B F x) z

/-- In the coordinates of trivial bundles a continuous semilinear map between fibres is itself. -/
@[simp]
theorem inCoordinates_trivial {𝕜' B' F' : Type*} [NontriviallyNormedField 𝕜'] {σ : 𝕜 →+* 𝕜'}
    [TopologicalSpace B'] [NormedAddCommGroup F'] [NormedSpace 𝕜' F'] (x₀ x : B) (y₀ y : B')
    (A : F →SL[σ] F') :
    ContinuousLinearMap.inCoordinates F (Trivial B F) F' (Trivial B' F') x₀ x y₀ y A = A := by
  ext v
  rw [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, continuousLinearMapAt_trivializationAt_apply]
  exact congrArg A (ContinuousLinearMap.ext_iff.mp (symmL_trivialization 𝕜 B F x) v)

end Bundle.Trivial

namespace TauCeti

variable {𝕜 B F G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- For a vector bundle `E` of finite rank, a family of continuous linear maps `A x : E x →L[𝕜] G`
to a fixed normed space `G` is a continuous section of the bundle of linear maps to the trivial
bundle `B × G` exactly when `(x, v) ↦ A x v` is continuous on the total space of `E`. For `G = 𝕜`
these are the continuous sections of the dual bundle. -/
theorem continuous_hom_trivial_iff {A : ∀ x, E x →L[𝕜] G} :
    Continuous (fun x ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun x ↦ E x →L[𝕜] Trivial B G x) x
      (A x)) ↔ Continuous fun p : TotalSpace F E ↦ A p.proj p.snd := by
  rw [continuous_hom_bundle_iff, (Trivial.isInducing_toProd B G).continuous_iff]
  exact continuous_prodMk.trans (and_iff_right (FiberBundle.continuous_proj F E))

end TauCeti
