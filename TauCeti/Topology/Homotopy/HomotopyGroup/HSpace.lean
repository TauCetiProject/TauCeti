/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.HSpaces
public import TauCeti.Topology.Homotopy.HomotopyGroup.AbelianSpace
import TauCeti.Topology.Homotopy.HomotopyGroup.Homotopy

/-!
# Path-connected H-spaces are abelian

Let `X` be an H-space with multiplication `μ` and unit `e`. For a map `F : X × X → X`, loop
classes through the first factor act trivially on homotopy classes through the second
(`ContinuousMap.mapOfEq_smul_map_eq_self`). Take `F = μ`, whose restrictions `μ(·, e)` and
`μ(e, ·)` are homotopic to the identity relative to `e`, so that they induce the identity on the
homotopy groups at `e`. Therefore the fundamental group at `e` acts trivially on every homotopy
group at `e` (`FundamentalGroup.smul_eq_self_of_hSpace`). This holds for every `HSpace`, a
structure with no associativity or inverse axioms.

A path-connected H-space is therefore an abelian space (`TauCeti.IsAbelianSpace.of_hSpace`). This
covers the path-connected topological groups, which are H-spaces through their multiplication
(`IsTopologicalGroup.hSpace`), and more generally the path-connected spaces carrying a continuous
multiplication with a two-sided unit (`TauCeti.IsAbelianSpace.of_continuousMul`).

## Main results

* `FundamentalGroup.smul_eq_self_of_hSpace`: in an H-space the fundamental group at the unit
  acts trivially on every homotopy group at the unit.
* `TauCeti.IsAbelianSpace.of_hSpace`: a path-connected H-space is abelian.
* `TauCeti.IsAbelianSpace.of_continuousMul`, `TauCeti.IsAbelianSpace.of_continuousAdd`: a
  path-connected space with a continuous multiplication (or addition) with a two-sided unit is
  abelian.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.A, Example 4A.3.
-/

public section
noncomputable section

namespace TauCeti

open ContinuousMap

variable {N : Type*} [Fintype N] {X : Type*} [TopologicalSpace X]

/-- **The fundamental group of an H-space acts trivially at the unit.** In an H-space `X` with
unit `e`, every element of `π₁(X, e)` acts trivially on every homotopy group at `e`. -/
theorem _root_.FundamentalGroup.smul_eq_self_of_hSpace [HSpace X] (γ : FundamentalGroup X HSpace.e)
    (a : HomotopyGroup N X HSpace.e) : γ • a = a := by
  have h₁ : FundamentalGroup.mapOfEq (HSpace.hmul.comp ((ContinuousMap.id X).prodMk
      (const X HSpace.e))) HSpace.hmul_e_e γ = γ :=
    FundamentalGroup.mapOfEq_apply_eq_self_of_homotopicRel _ (Set.mem_singleton _)
      ⟨HSpace.hmulE⟩ γ
  have h₂ : HomotopyGroup.map (HSpace.hmul.comp ((const X HSpace.e).prodMk
      (ContinuousMap.id X))) HSpace.hmul_e_e a = a :=
    (congrFun (HomotopyGroup.map_eq_of_homotopicRel _ (Set.mem_singleton _) ⟨HSpace.eHmul⟩)
      a).trans (HomotopyGroup.map_id_apply a)
  have h := ContinuousMap.mapOfEq_smul_map_eq_self HSpace.hmul
    (f := HSpace.hmul.comp ((ContinuousMap.id X).prodMk (const X HSpace.e)))
    (g := HSpace.hmul.comp ((const X HSpace.e).prodMk (ContinuousMap.id X)))
    (fun _ ↦ rfl) (fun _ ↦ rfl) HSpace.hmul_e_e γ a
  rwa [h₁, h₂] at h

/-- **A path-connected H-space is an abelian space.** -/
instance (priority := 100) IsAbelianSpace.of_hSpace [HSpace X] [PathConnectedSpace X] :
    IsAbelianSpace X :=
  (isAbelianSpace_iff_forall_smul_eq_self HSpace.e).2 fun _ ↦
    FundamentalGroup.smul_eq_self_of_hSpace

/-- **A path-connected space with a continuous unital multiplication is an abelian space**, for
instance a path-connected topological monoid. Such a space is an H-space through its
multiplication (`IsTopologicalGroup.toHSpace`). -/
@[to_additive /-- **A path-connected space with a continuous unital addition is an abelian
space**, for instance a path-connected topological additive monoid. Such a space is an H-space
through its addition (`IsTopologicalAddGroup.toHSpace`). -/]
instance (priority := 100) IsAbelianSpace.of_continuousMul {M : Type*} [MulOneClass M]
    [TopologicalSpace M] [ContinuousMul M] [PathConnectedSpace M] : IsAbelianSpace M :=
  letI := IsTopologicalGroup.toHSpace M
  inferInstance

end TauCeti
