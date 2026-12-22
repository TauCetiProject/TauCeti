/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Continuous ring actions on real topological vector spaces

Let a ring `R` that is a real topological vector space act continuously on a Hausdorff real
topological vector space `F`. The action is biadditive and continuous, hence real-bilinear, since
a continuous additive map between real topological vector spaces is real-linear
(`map_real_smul`). Being jointly continuous, it is also continuous as a curried map for the
topology of bounded convergence (`ContinuousLinearMap.continuous_of_continuous_uncurry`). Scalar
multiplication is therefore a continuous real-bilinear map
`ContinuousLinearMap.lsmulReal R F : R →L[ℝ] F →L[ℝ] F`. This is the bilinear counterpart of
`AddMonoidHom.toRealLinearMap`.

Unlike `ContinuousLinearMap.lsmul ℝ R`, no real algebra structure on `R`, no scalar tower
`IsScalarTower ℝ R F`, and no bound `IsBoundedSMul R F` on the action is assumed. On normed spaces
the resulting continuous bilinear map is bounded, so a continuous action of a normed ring that is
a real normed space satisfies `‖r • x‖ ≤ C * ‖r‖ * ‖x‖` for some `C`.

For a Hausdorff real topological vector space with separately continuous ring multiplication,
`map_real_smul` gives scalar compatibility in both slots:
`NonUnitalNonAssocRing.isScalarTower_real` and `NonUnitalNonAssocRing.smulCommClass_real`.
Likewise, a monoid acting on a Hausdorff real topological vector space by continuous additive maps
acts by real-linear maps, so its action commutes with real scalars
(`ContinuousConstSMul.smulCommClass_real`), and a ring that is a real topological vector space
acting continuously on a Hausdorff real topological vector space forms a scalar tower with `ℝ`
(`ContinuousSMul.isScalarTower_real`).

The reverse commutation direction for any such continuous distributive monoid action is
registered automatically by `TauCeti.smulCommClass_real`.
-/

public section

namespace ContinuousLinearMap

variable (R F : Type*) [Ring R] [TopologicalSpace R] [IsTopologicalAddGroup R] [Module ℝ R]
  [ContinuousSMul ℝ R] [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [Module ℝ F] [ContinuousSMul ℝ F] [T2Space F] [Module R F] [ContinuousSMul R F]

/-- Scalar multiplication `(r, x) ↦ r • x` of a continuous action of a ring `R` that is a real
topological vector space, on a Hausdorff real topological vector space `F`, as a continuous
real-bilinear map. No compatibility between the real structures and the action is assumed. -/
def lsmulReal : R →L[ℝ] F →L[ℝ] F :=
  let B : R →ₗ[ℝ] F →L[ℝ] F :=
    { toFun r := (smulAddHom R F r).toRealLinearMap (continuous_const_smul r)
      map_add' r s := ext fun x ↦ add_smul r s x
      map_smul' c r := ext fun x ↦
        map_real_smul ((smulAddHom R F).flip x) (continuous_id.smul continuous_const) c r }
  ⟨B, continuous_of_continuous_uncurry B continuous_smul⟩

@[simp]
theorem lsmulReal_apply (r : R) (x : F) : lsmulReal R F r x = r • x :=
  (rfl)

end ContinuousLinearMap

namespace NonUnitalNonAssocRing

variable (A : Type*) [NonUnitalNonAssocRing A] [TopologicalSpace A] [T2Space A]
  [Module ℝ A] [ContinuousSMul ℝ A] [SeparatelyContinuousMul A]

/-- On a Hausdorff real topological vector space, separately continuous ring multiplication
is real-linear in its first argument. -/
theorem isScalarTower_real : IsScalarTower ℝ A A := by
  constructor
  intro r a b
  exact map_real_smul (AddMonoidHom.mulRight b) (continuous_mul_const b) r a

/-- On a Hausdorff real topological vector space, separately continuous ring multiplication
is real-linear in its second argument. -/
theorem smulCommClass_real : SMulCommClass ℝ A A := by
  constructor
  intro r a b
  exact (map_real_smul (AddMonoidHom.mulLeft a) (continuous_const_mul a) r b).symm

end NonUnitalNonAssocRing

namespace ContinuousConstSMul

/-- A monoid acting on a Hausdorff real topological vector space by continuous additive maps acts by
real-linear maps: its action commutes with real scalars. -/
theorem smulCommClass_real (M F : Type*) [Monoid M] [AddCommGroup F] [TopologicalSpace F]
    [Module ℝ F] [ContinuousSMul ℝ F] [T2Space F] [DistribMulAction M F] [ContinuousConstSMul M F] :
    SMulCommClass M ℝ F :=
  ⟨fun m r x ↦ map_real_smul (DistribSMul.toAddMonoidHom F m) (continuous_const_smul m) r x⟩

end ContinuousConstSMul

/-- A continuous distributive monoid action commutes with continuous real scalar
multiplication. -/
instance (priority := 900) TauCeti.smulCommClass_real {M F : Type*} [Monoid M]
    [AddCommGroup F] [TopologicalSpace F] [T2Space F] [Module ℝ F]
    [ContinuousSMul ℝ F] [DistribMulAction M F] [ContinuousConstSMul M F] : SMulCommClass ℝ M F :=
  haveI := ContinuousConstSMul.smulCommClass_real M F
  SMulCommClass.symm M ℝ F

namespace ContinuousSMul

/-- A ring that is a real topological vector space acting continuously on a Hausdorff real
topological vector space forms a scalar tower with `ℝ`. -/
theorem isScalarTower_real (R F : Type*) [Ring R] [TopologicalSpace R] [Module ℝ R]
    [ContinuousSMul ℝ R] [AddCommGroup F] [TopologicalSpace F] [Module ℝ F]
    [ContinuousSMul ℝ F] [T2Space F] [Module R F] [ContinuousSMul R F] :
    IsScalarTower ℝ R F :=
  ⟨fun c r x ↦
    map_real_smul ((smulAddHom R F).flip x) (continuous_id.smul continuous_const) c r⟩

end ContinuousSMul
