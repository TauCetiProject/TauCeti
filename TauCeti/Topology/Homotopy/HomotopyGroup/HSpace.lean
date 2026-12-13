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

Let `F : X × Y → Z` be continuous, and let `f` and `g` be its restrictions to `X × {y}` and to
`{x} × Y`, both sending the base point to `z`. For a loop `γ` at `x` and a generalized loop `l` at
`y`, the map `(t, s) ↦ F (γ t, l s)` deforms the generalized loop `g ∘ l` into itself while its
boundary runs around the loop `f ∘ γ`. Hence the image under `f` of a loop class at `x` acts
trivially on the image under `g` of every homotopy class at `y`
(`TauCeti.mapOfEq_smul_map_eq_self`).

For an H-space `X` with multiplication `μ` and unit `e`, take `F = μ` and `x = y = z = e`. The
restrictions `μ(·, e)` and `μ(e, ·)` are homotopic to the identity relative to `e`, so they induce
the identity on the homotopy groups at `e`. Therefore the fundamental group at `e` acts trivially on
every homotopy group at `e` (`TauCeti.HSpace.fundamentalGroup_smul_eq_self`). Only the two unit
homotopies enter: neither homotopy associativity nor homotopy inverses are used.

A path-connected H-space is therefore an abelian space (`TauCeti.IsAbelianSpace.of_hSpace`). This
covers the path-connected topological groups, which are H-spaces through their multiplication
(`IsTopologicalGroup.hSpace`), and more generally the path-connected spaces carrying a continuous
multiplication with a two-sided unit (`TauCeti.IsAbelianSpace.of_continuousMul`).

## Main results

* `TauCeti.mapOfEq_smul_map_eq_self`: for a map out of a product, loop classes through the first
  factor act trivially on homotopy classes through the second.
* `TauCeti.HSpace.fundamentalGroup_smul_eq_self`: in an H-space the fundamental group at the unit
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

variable {N : Type*} [Fintype N] {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- **Loops through one factor act trivially on spheres through the other.** Let
`F : X × Y → Z` be continuous, with restrictions `f = F(·, y)` and `g = F(x, ·)` sending the base
points to `z`. Then the image under `f` of a loop class at `x` acts trivially on the image under `g`
of any homotopy class at `y`: for a loop `γ` and a generalized loop `l`, the map
`(t, s) ↦ F (γ t, l s)` is a homotopy of `g ∘ l` to itself along the loop `f ∘ γ`. -/
theorem mapOfEq_smul_map_eq_self (F : C(X × Y, Z)) {f : C(X, Z)} {g : C(Y, Z)} {x : X} {y : Y}
    {z : Z} (hf : ∀ x', F (x', y) = f x') (hg : ∀ y', F (x, y') = g y') (hfx : f x = z)
    (hgy : g y = z) (γ : FundamentalGroup X x) (a : HomotopyGroup N Y y) :
    FundamentalGroup.mapOfEq f hfx γ • HomotopyGroup.map g hgy a = HomotopyGroup.map g hgy a := by
  subst hfx
  obtain ⟨γ⟩ := γ
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  induction a using Quotient.inductionOn with | _ l =>
  rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.cast_rfl_rfl, fundamentalGroup_smul_mk, HomotopyGroup.map_mk,
    homotopyGroupTransport_mk]
  exact (Quotient.sound (GenLoop.HomotopyAlong.homotopic_transport
    { toFun q := F (p q.1, l q.2)
      continuous_toFun := by fun_prop
      map_zero_left s := by simp [hg]
      map_one_left s := by simp [hg]
      map_boundary t s hs :=
        (congrArg (fun w ↦ F (p t, w)) (_root_.GenLoop.boundary l s hs)).trans (hf (p t)) })).symm

/-- **The fundamental group of an H-space acts trivially at the unit.** In an H-space `X` with
unit `e`, every element of `π₁(X, e)` acts trivially on every homotopy group at `e`. Only the unit
homotopies are used, not homotopy associativity or homotopy inverses. -/
theorem HSpace.fundamentalGroup_smul_eq_self [HSpace X] (γ : FundamentalGroup X HSpace.e)
    (a : HomotopyGroup N X HSpace.e) : γ • a = a := by
  have h₁ : FundamentalGroup.mapOfEq (HSpace.hmul.comp ((ContinuousMap.id X).prodMk
      (const X HSpace.e))) HSpace.hmul_e_e γ = γ :=
    FundamentalGroup.mapOfEq_apply_eq_self_of_homotopicRel _ (Set.mem_singleton _)
      ⟨HSpace.hmulE⟩ γ
  have h₂ : HomotopyGroup.map (HSpace.hmul.comp ((const X HSpace.e).prodMk
      (ContinuousMap.id X))) HSpace.hmul_e_e a = a :=
    (congrFun (HomotopyGroup.map_eq_of_homotopicRel _ (Set.mem_singleton _) ⟨HSpace.eHmul⟩)
      a).trans (HomotopyGroup.map_id_apply a)
  have h := mapOfEq_smul_map_eq_self HSpace.hmul
    (f := HSpace.hmul.comp ((ContinuousMap.id X).prodMk (const X HSpace.e)))
    (g := HSpace.hmul.comp ((const X HSpace.e).prodMk (ContinuousMap.id X)))
    (fun _ ↦ rfl) (fun _ ↦ rfl) HSpace.hmul_e_e HSpace.hmul_e_e γ a
  rwa [h₁, h₂] at h

/-- **A path-connected H-space is an abelian space.** -/
instance (priority := 100) IsAbelianSpace.of_hSpace [HSpace X] [PathConnectedSpace X] :
    IsAbelianSpace X :=
  (isAbelianSpace_iff_forall_smul_eq_self HSpace.e).2 fun _ ↦ HSpace.fundamentalGroup_smul_eq_self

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
