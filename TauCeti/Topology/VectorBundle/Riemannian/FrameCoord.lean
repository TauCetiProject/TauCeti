/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Topology.VectorBundle.Smul

/-!
# Continuity of frame coordinates in Riemannian vector bundles

In a continuous Riemannian bundle, the coordinates `⟪a, v⟫ + i ⟪j a, v⟫` (`TauCeti.frameCoord`) of
a continuous map `v` into the fibres in the frame `(a, j a)` of continuous maps `a` and `j a` into
the same fibres depend continuously on the parameter (`Continuous.frameCoord_bundle`). No
connection or complex structure on the bundle is involved. When the fibres are complex and `j` is
multiplication by `i`, continuity of `a` alone gives that of `j a`
(`Continuous.frameCoord_bundle_of_eq_smul`).
-/

public section

open Bundle TauCeti

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]
  {X : Type*} [TopologicalSpace X] {u : X → B} {j : Π x, E (u x) →L[ℝ] E (u x)}
  {a v : Π x, E (u x)}

/-- **Frame coordinates along a continuous map are continuous.** If `a`, `j a` and `v` are
continuous maps into the fibres of a continuous Riemannian bundle along `u`, then so are the
coordinates of `v` in the frame `(a, j a)`. -/
theorem Continuous.frameCoord_bundle
    (ha : Continuous fun x ↦ TotalSpace.mk' F (E := E) (u x) (a x))
    (hja : Continuous fun x ↦ TotalSpace.mk' F (E := E) (u x) (j x (a x)))
    (hv : Continuous fun x ↦ TotalSpace.mk' F (E := E) (u x) (v x)) :
    Continuous fun x ↦ frameCoord (j x) (a x) (v x) := by
  simp only [frameCoord_def]
  exact (Complex.continuous_ofReal.comp (ha.inner_bundle hv)).add
    ((Complex.continuous_ofReal.comp (hja.inner_bundle hv)).mul continuous_const)

/-- **Frame coordinates in a complex frame are continuous.** If the fibres of a continuous
Riemannian bundle are complex vector spaces, `j` is multiplication by `i`, and `a` and `v` are
continuous maps into the fibres along `u`, then so are the coordinates of `v` in the frame
`(a, i a)`. -/
theorem Continuous.frameCoord_bundle_of_eq_smul [NormedSpace ℂ F] [∀ x, Module ℂ (E x)]
    [VectorBundle ℂ F E] (hj : ∀ x w, j x w = Complex.I • w)
    (ha : Continuous fun x ↦ TotalSpace.mk' F (E := E) (u x) (a x))
    (hv : Continuous fun x ↦ TotalSpace.mk' F (E := E) (u x) (v x)) :
    Continuous fun x ↦ frameCoord (j x) (a x) (v x) :=
  ha.frameCoord_bundle
    (by simpa only [hj] using Continuous.smul_totalSpace (𝕜 := ℂ) continuous_const ha) hv
