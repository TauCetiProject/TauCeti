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
multiplication with a two-sided unit (`TauCeti.IsAbelianSpace.of_continuousMul`). For the latter
the homotopy `(t, s) ↦ p t * l s` proves triviality directly, for a loop `p` and a generalized loop
`l` at the unit, so the multiplication only has to be continuous on families of cubes
(`FundamentalGroup.smul_eq_self_of_forall_continuous_map₂`,
`TauCeti.IsAbelianSpace.of_forall_continuous_map₂`), as it is on a monoid in compactly generated
spaces.

## Main results

* `FundamentalGroup.smul_eq_self_of_hSpace`: in an H-space the fundamental group at the unit
  acts trivially on every homotopy group at the unit.
* `FundamentalGroup.smul_eq_self_of_forall_continuous_map₂`: the same at the unit of a unital
  binary operation that is only continuous on families of cubes.
* `TauCeti.IsAbelianSpace.of_hSpace`: a path-connected H-space is abelian.
* `TauCeti.IsAbelianSpace.of_forall_continuous_map₂`: a path-connected space with a unital binary
  operation that is continuous on families of cubes is abelian.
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
open scoped unitInterval Topology Topology.Homotopy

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

/-- **The fundamental group acts trivially at the unit of an operation that is continuous on
families of cubes.** Let `e` be a two-sided unit of a binary operation `μ` on `X`. The operation
need not be jointly continuous: it suffices that `z ↦ μ (f z) (g z)` is continuous for continuous
`f` and `g` out of the product `I × I^N`. Then every element of `π₁(X, e)` acts trivially on the
homotopy group at `e` with cube directions `N`. -/
theorem _root_.FundamentalGroup.smul_eq_self_of_forall_continuous_map₂ {μ : X → X → X} {e : X}
    (hμe : ∀ x, μ x e = x) (heμ : ∀ x, μ e x = x)
    (hμ : ∀ f g : C(I × (I^N), X), Continuous fun z ↦ μ (f z) (g z))
    (γ : FundamentalGroup X e) (a : HomotopyGroup N X e) : γ • a = a := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective γ.toPath
  rw [fundamentalGroup_smul_eq_transport hp.symm]
  induction a using Quotient.inductionOn with | _ l =>
  rw [homotopyGroupTransport_mk]
  -- For a loop `p` and a generalized loop `l` at `e`, the map `(t, s) ↦ μ (p t) (l s)` is a
  -- homotopy of `l` to itself along `p`.
  exact (Quotient.sound (GenLoop.HomotopyAlong.homotopic_transport
    { toFun q := μ (p q.1) (l q.2)
      continuous_toFun := hμ ⟨fun q ↦ p q.1, by fun_prop⟩ ⟨fun q ↦ l q.2, by fun_prop⟩
      map_zero_left s := by simp [heμ]
      map_one_left s := by simp [heμ]
      map_boundary t s hs :=
        (congrArg (μ (p t)) (_root_.GenLoop.boundary l s hs)).trans (hμe _) })).symm

/-- **A path-connected space with a unital binary operation that is continuous on families of cubes
is an abelian space.** The operation `μ` need not be jointly continuous: it suffices that
`z ↦ μ (f z) (g z)` is continuous for continuous `f` and `g` out of a product `I × Iⁿ`. -/
theorem IsAbelianSpace.of_forall_continuous_map₂ [PathConnectedSpace X] {μ : X → X → X} {e : X}
    (hμe : ∀ x, μ x e = x) (heμ : ∀ x, μ e x = x)
    (hμ : ∀ (n : ℕ) (f g : C(I × (I^Fin n), X)), Continuous fun z ↦ μ (f z) (g z)) :
    IsAbelianSpace X :=
  (isAbelianSpace_iff_forall_smul_eq_self e).2 fun n ↦
    FundamentalGroup.smul_eq_self_of_forall_continuous_map₂ hμe heμ (hμ (n + 1))

/-- **A path-connected space with a continuous unital multiplication is an abelian space**, for
instance a path-connected topological monoid. -/
@[to_additive /-- **A path-connected space with a continuous unital addition is an abelian
space**, for instance a path-connected topological additive monoid. -/]
instance (priority := 100) IsAbelianSpace.of_continuousMul {M : Type*} [MulOneClass M]
    [TopologicalSpace M] [ContinuousMul M] [PathConnectedSpace M] : IsAbelianSpace M :=
  .of_forall_continuous_map₂ mul_one one_mul fun _ f g ↦ f.continuous.mul g.continuous

end TauCeti
