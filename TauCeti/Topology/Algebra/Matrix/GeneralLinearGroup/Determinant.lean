/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
/-! # Determinant characters

Over a commutative topological ring, composing a continuous character of the units with
the determinant gives a continuous character of the general linear group in every finite size. -/
public section
open Matrix
variable (n : Type*) [Fintype n] [DecidableEq n]
/-- Pull a continuous character back along the determinant. -/
def ContinuousMonoidHom.compDet {R G : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [Monoid G] [TopologicalSpace G] (χ : Rˣ →ₜ* G) :
    GL n R →ₜ* G :=
  χ.comp ⟨GeneralLinearGroup.det, GeneralLinearGroup.continuous_det⟩
@[simp] theorem ContinuousMonoidHom.compDet_apply {R G : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [Monoid G] [TopologicalSpace G] (χ : Rˣ →ₜ* G) (g : GL n R) :
    χ.compDet n g = χ (GeneralLinearGroup.det g) := by
  simp [compDet]
