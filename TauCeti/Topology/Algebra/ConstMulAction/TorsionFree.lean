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

An element with a fixed point under a properly discontinuous action has finite order. Hence a
torsion-free group acting properly discontinuously has trivial point stabilizers and acts freely.
This supplies the freeness needed for quotient covering maps without an additional assumption on
the action.

The finite-stabilizer argument follows `discontinuous_noFiniteOrder_isCancelSMul` in
`LowDimensionalTopology/Geometry/Surfaces/Quotient/Mobius.lean` from
[shuxuezhuyi/lean-low-dimensional-topology](https://github.com/shuxuezhuyi/lean-low-dimensional-topology),
revision `87c21bb4fc1850e4008020b21dc35b8d2e913655` (Apache 2.0).
-/

public section

/-- **Elements with a fixed point have finite order** in a properly discontinuous action, since the
stabilizer of the point is finite. -/
theorem ProperlyDiscontinuousSMul.isOfFinOrder_of_smul_eq {G X : Type*} [Group G]
    [TopologicalSpace X] [MulAction G X] [ProperlyDiscontinuousSMul G X] {g : G} {x : X}
    (h : g • x = x) : IsOfFinOrder g :=
  have := (ProperlyDiscontinuousSMul.finite_stabilizer (Γ := G) x).to_subtype
  (MulAction.stabilizer G x).subtype.isOfFinOrder
    (isOfFinOrder_of_finite (⟨g, h⟩ : MulAction.stabilizer G x))

/-- If a subgroup `Γ` of `G` acts properly discontinuously, then the elements of `Γ` with a fixed
point have finite order in `G`. -/
theorem Subgroup.isOfFinOrder_of_mem_of_smul_eq {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] (Γ : Subgroup G) [ProperlyDiscontinuousSMul Γ X] {g : G} (hg : g ∈ Γ) {x : X}
    (h : g • x = x) : IsOfFinOrder g :=
  Γ.subtype.isOfFinOrder <|
    ProperlyDiscontinuousSMul.isOfFinOrder_of_smul_eq (g := (⟨g, hg⟩ : Γ)) (x := x) h

/-- A torsion-free group acting properly discontinuously acts freely. This is not a global
instance: its conclusion `IsCancelSMul G X` matches every freeness search, and the resulting
`ProperlyDiscontinuousSMul` and torsion-freeness searches make simp's use of
`IsCancelSMul.stabilizer_eq_bot` time out on unrelated stabilizers. -/
theorem ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree
    {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [ProperlyDiscontinuousSMul G X] [IsMulTorsionFree G] : IsCancelSMul G X :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun _ _ hx ↦
    (ProperlyDiscontinuousSMul.isOfFinOrder_of_smul_eq hx).eq_one'
