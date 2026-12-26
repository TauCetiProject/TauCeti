/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.RingTheory.Norm.Character
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ContinuousDet

/-!
# Norm characters on the general linear group

For an algebra over a topological commutative ring whose norm character is continuous,
`Continuous.normCharacterDet` is the norm character of the determinant, as a continuous character
of the general linear group.
-/

public noncomputable section

namespace TauCeti

variable {K L : Type*} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [Ring L]
  [Algebra K L] (h : Continuous (normCharacter K L)) (n : Type*) [Fintype n] [DecidableEq n]

/-- The norm character of the determinant, as a continuous character of `GL n K`, if the norm
character is continuous. -/
def _root_.Continuous.normCharacterDet : Matrix.GeneralLinearGroup n K →ₜ* ℤˣ :=
  .comp ⟨normCharacter K L, h⟩ (Matrix.GeneralLinearGroup.continuousDet n K)

/-- The norm character on the general linear group evaluates on the determinant. -/
@[simp]
theorem _root_.Continuous.normCharacterDet_apply (g : Matrix.GeneralLinearGroup n K) :
    h.normCharacterDet n g = normCharacter K L g.det := by
  rw [Continuous.normCharacterDet, ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.coe_mk,
    Matrix.GeneralLinearGroup.continuousDet_apply]

end TauCeti
