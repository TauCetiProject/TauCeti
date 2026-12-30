/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.VectorBundle.Basic
import TauCeti.AlgebraicTopology.ThricePuncturedSphere.Basic
import TauCeti.Topology.Circle.Normalize
import TauCeti.Topology.VectorBundle.Complex.ThricePuncturedSphere
import TauCeti.Topology.VectorBundle.HomotopyInvariance.Frame

/-!
# Complex vector bundles along circles and cylinders are trivial

A complex vector bundle `E` of finite rank has a continuous frame along every continuous map from
the circle, and more generally from a product `C × S¹` with `C` contractible and `C × S¹`
paracompact and R₁, such as the cylinder `ℝ × S¹` or the annulus `[a, b] × S¹`
(`TauCeti.exists_continuous_frame_prod_circle`, `TauCeti.exists_continuous_frame_prod_addCircle`).
The corresponding statement for real bundles is false, by the Möbius band.

The product `C × S¹` is homotopy equivalent to the circle `‖z‖ = 1 / 2`, which is a retract of
`ℂ ∖ {0, 1}`, where complex vector bundles are trivial
(`TauCeti.ThricePuncturedSphere.exists_continuous_frame`). So the statement follows from homotopy
invariance of vector bundles, in the form that a frame along a map can be carried to every
homotopic map (`ContinuousMap.Homotopic.exists_continuous_frame`).

## References

* A. Hatcher, *Vector Bundles and K-Theory*, Section 1.2 (clutching; complex vector bundles over
  the circle are trivial since `GL_n(ℂ)` is connected).
-/

public section

open Bundle Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℂ F E] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)]
  {C : Type*} [TopologicalSpace C] [ContractibleSpace C]

/-- **Complex vector bundles along `C × S¹` are trivial**, for a contractible space `C` with
`C × S¹` paracompact and R₁, such as an interval or the line: a complex vector bundle `E` with
finite-dimensional model fibre `F` has a continuous frame along every continuous map `f` from
`C × S¹`. -/
theorem exists_continuous_frame_prod_circle [R1Space (C × Circle)] [ParacompactSpace (C × Circle)]
    {f : C × Circle → X} (hf : Continuous f) :
    ∃ φ : ∀ y, F ≃L[ℂ] E (f y),
      Continuous fun q : (C × Circle) × F ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  obtain ⟨c₀, ⟨H⟩⟩ := id_nullhomotopic C
  -- The circle `‖z‖ = 1 / 2` in `ℂ ∖ {0, 1}`, and the retraction onto it.
  have hnorm (u : Circle) : ‖((1 / 2 : ℝ) : ℂ) * u‖ = 1 / 2 :=
    Circle.norm_ofReal_mul_coe (by norm_num) u
  have hne (u : Circle) {z : ℂ} (hz : 1 / 2 ≠ ‖z‖) : ((1 / 2 : ℝ) : ℂ) * u ≠ z :=
    fun h ↦ hz ((hnorm u).symm.trans (congrArg norm h))
  let e : C(Circle, ThricePuncturedSphere) :=
    ⟨fun u ↦ ⟨((1 / 2 : ℝ) : ℂ) * u, hne u (by norm_num), hne u (by norm_num)⟩, by fun_prop⟩
  let r : C(ThricePuncturedSphere, Circle) :=
    ⟨fun z ↦ Complex.circleDirection z, continuousOn_univ.1
      (ContinuousOn.circleDirection continuous_subtypeVal.continuousOn fun z _ ↦ z.ne_zero)⟩
  have hre (u : Circle) : r (e u) = u := by
    simp only [r, e, ContinuousMap.coe_mk]
    rw [Complex.circleDirection_ofReal_mul_of_pos (by norm_num), Complex.circleDirection_coe]
  -- Along `(c, u) ↦ f (c₀, u)` the frame is pulled back from `ℂ ∖ {0, 1}`.
  obtain ⟨φ, hφ⟩ := ThricePuncturedSphere.exists_continuous_frame (F := F) (E := E)
    (f := fun z ↦ f (c₀, r z)) (by fun_prop)
  let f₀ : C(C × Circle, X) := ⟨fun y ↦ f (c₀, r (e y.2)), by fun_prop⟩
  -- Contracting `C` gives a homotopy to `f`.
  have hhom : f₀.Homotopic ⟨f, hf⟩ := by
    refine ContinuousMap.Homotopic.symm ⟨
      { toFun q := f (H (q.1, q.2.1), q.2.2)
        continuous_toFun := by fun_prop
        map_zero_left y := by simp
        map_one_left y := by simp [f₀, hre] }⟩
  exact hhom.exists_continuous_frame (φ := fun y ↦ φ (e y.2))
    (hφ.comp (by fun_prop : Continuous fun q : (C × Circle) × F ↦ (e q.1.2, q.2)))

/-- **Complex vector bundles along `C × ℝ / pℤ` are trivial**, for a contractible space `C` with
`C × S¹` paracompact and R₁, such as an interval or the line: a complex vector bundle `E` with
finite-dimensional model fibre `F` has a continuous frame along every continuous map `f` from
`C × ℝ / pℤ`, for `p ≠ 0`. -/
theorem exists_continuous_frame_prod_addCircle {p : ℝ} (hp : p ≠ 0) [R1Space (C × Circle)]
    [ParacompactSpace (C × Circle)] {f : C × AddCircle p → X} (hf : Continuous f) :
    ∃ φ : ∀ y, F ≃L[ℂ] E (f y),
      Continuous fun q : (C × AddCircle p) × F ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2) := by
  let e : C × AddCircle p ≃ₜ C × Circle := (Homeomorph.refl C).prodCongr
    (AddCircle.homeomorphCircle hp)
  obtain ⟨g, rfl⟩ : ∃ g : C × Circle → X, f = g ∘ e := ⟨f ∘ e.symm, by ext; simp⟩
  obtain ⟨φ, hφ⟩ := exists_continuous_frame_prod_circle (F := F) (E := E) (f := g)
    (by simpa [Function.comp_def] using hf.comp e.symm.continuous)
  exact ⟨fun y ↦ φ (e y), hφ.comp ((e.continuous.comp continuous_fst).prodMk continuous_snd)⟩

end TauCeti
