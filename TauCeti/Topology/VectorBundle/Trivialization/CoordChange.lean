/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.VectorBundle.Basic

/-!
# Coordinate changes of linear trivializations

Coordinate changes between equal linear trivializations agree, whatever the instances that state
their linearity (`Bundle.Trivialization.coordChangeL_congr`). The determinant of a coordinate change
compares the frames that the two trivializations pull back from a basis of the model fibre
(`Bundle.Trivialization.det_map_linearEquivAt_symm`).
-/

public section

open Bundle

namespace Bundle.Trivialization

section Semiring

variable {R B F : Type*} [Semiring R] [TopologicalSpace B] [TopologicalSpace F] [AddCommMonoid F]
  [Module R F] {V : B → Type*} [∀ x, AddCommMonoid (V x)] [∀ x, Module R (V x)]
  [TopologicalSpace (TotalSpace F V)]

/-- Coordinate changes between equal linear trivializations agree. The linearity instances of the
two sides may differ syntactically, which prevents rewriting inside `coordChangeL`. -/
theorem coordChangeL_congr {e₁ e₂ e₁' e₂' : Trivialization F (π F V)} [e₁.IsLinear R]
    [e₂.IsLinear R] [e₁'.IsLinear R] [e₂'.IsLinear R] (h : e₁ = e₂) (h' : e₁' = e₂') (x : B) :
    e₁.coordChangeL R e₁' x = e₂.coordChangeL R e₂' x := by
  subst h h'
  rfl

end Semiring

section CommRing

variable {R B F : Type*} [CommRing R] [TopologicalSpace B] [TopologicalSpace F] [AddCommGroup F]
  [Module R F] {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module R (V x)]
  [TopologicalSpace (TotalSpace F V)]

/-- Let two linear trivializations `e` and `e'` pull back a basis `b` of the model fibre to frames
of the fibre over `x`. The determinant, in the frame of `e`, of the frame of `e'` is the determinant
of the coordinate change from `e'` to `e`. -/
theorem det_map_linearEquivAt_symm (e e' : Trivialization F (π F V)) [e.IsLinear R] [e'.IsLinear R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R F) {x : B}
    (hx : x ∈ e.baseSet ∩ e'.baseSet) :
    (b.map (e.linearEquivAt R x hx.1).symm).det (fun i ↦ e'.symm x (b i)) =
      LinearMap.det ((e'.coordChangeL R e x : F →L[R] F) : F →ₗ[R] F) := by
  have ht : (e.linearEquivAt R x hx.1 : V x → F) ∘ (fun i ↦ e'.symm x (b i)) =
      ((e'.coordChangeL R e x : F →L[R] F) : F →ₗ[R] F) ∘ b := by
    ext i
    simp [Trivialization.coordChangeL_apply _ _ ⟨hx.2, hx.1⟩, Trivialization.linearEquivAt_apply]
  rw [Module.Basis.det_map, LinearEquiv.symm_symm, ht, Module.Basis.det_comp, Module.Basis.det_self,
    mul_one]

end CommRing

end Bundle.Trivialization
