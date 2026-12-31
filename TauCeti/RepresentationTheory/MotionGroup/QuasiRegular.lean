/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.GroupTheory.SpecificGroups.MotionGroup.Basic
public import TauCeti.RepresentationTheory.Continuous.LpKoopman
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The quasi-regular representation of the Euclidean motion group

Rotations and translations preserve Lebesgue measure. Their action on Euclidean space
therefore gives a unitary Koopman representation on `L²(ℝⁿ)`. In dimension two this is
the representation decomposed by the Fourier transform in polar coordinates.
-/

public noncomputable section

open MeasureTheory

namespace TauCeti.MotionGroup

variable {n : ℕ}

/-- Euclidean motions preserve Lebesgue measure in every dimension. -/
theorem measurePreserving_motionApply (g : MotionGroup n) :
    MeasurePreserving (motionApply g) volume volume := by
  let k := Matrix.UnitaryGroup.toLinearIsometryEquiv
    (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g.right)
  simpa only [Function.comp_def, k, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
    Submonoid.coe_inclusion, Matrix.toLpLin_apply, funext (motionApply_def g)] using
    (measurePreserving_add_left volume g.left.toAdd).comp k.measurePreserving

/-- The action on points used to form the Koopman representation of Euclidean motions. -/
local instance : MulAction (MotionGroup n) (EuclideanSpace ℝ (Fin n)) where
  smul := motionApply
  one_smul := motionApply_one
  mul_smul := motionApply_mul

/-- The quasi-regular representation of the Euclidean motion group on `L²(ℝⁿ)`,
acting by pullback along the inverse motion. -/
def quasiRegular (n : ℕ) :
    ContRepresentation ℂ (MotionGroup n) (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
  lpKoopman ℂ ℂ 2 volume measurePreserving_motionApply

/-- The pullback operator on `L²` for the inverse motion. -/
theorem quasiRegular_apply (g : MotionGroup n)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    quasiRegular n g f =
      Lp.compMeasurePreserving _ (measurePreserving_motionApply g⁻¹) f :=
  lpKoopman_apply g f

/-- The quasi-regular representation is unitary. -/
theorem isUnitary_quasiRegular (n : ℕ) : (quasiRegular n).IsUnitary :=
  isUnitary_lpKoopman

end TauCeti.MotionGroup
