/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Freeness of properly discontinuous torsion-free actions

A torsion-free group acting properly discontinuously has trivial point stabilizers,
and hence acts freely. This supplies the freeness needed for quotient covering maps
without an additional assumption on the action.

The finite-stabilizer argument follows `discontinuous_noFiniteOrder_isCancelSMul` in
`LowDimensionalTopology/Geometry/Surfaces/Quotient/Mobius.lean` from
[shuxuezhuyi/lean-low-dimensional-topology](https://github.com/shuxuezhuyi/lean-low-dimensional-topology),
revision `87c21bb4fc1850e4008020b21dc35b8d2e913655` (Apache 2.0).
-/

public section

/-- A torsion-free group acting properly discontinuously acts freely. This is not a global
instance: its conclusion `IsCancelSMul G X` matches every freeness search, and the resulting
`ProperlyDiscontinuousSMul` and torsion-freeness searches make simp's use of
`IsCancelSMul.stabilizer_eq_bot` time out on unrelated stabilizers. -/
theorem ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree
    {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [ProperlyDiscontinuousSMul G X] [IsMulTorsionFree G] : IsCancelSMul G X := by
  refine isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g x hx ↦ ?_
  let S := MulAction.stabilizer G x
  exact (S.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨g, hx⟩ : S))).eq_one'
