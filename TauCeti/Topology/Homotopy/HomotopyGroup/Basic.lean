/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.Topology.Homotopy.Cube.Basic
import TauCeti.Topology.Homotopy.GenLoop.Homotopic

/-!
# Basic properties of homotopy groups

A pointed space is path connected if and only if its zeroth homotopy set, or more generally its
homotopy set indexed by any empty type, is a subsingleton
(`TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero`). This follows from Mathlib's
equivalence between such a homotopy set and the path components.
So a simply connected space has trivial homotopy groups below degree two
(`TauCeti.subsingleton_homotopyGroup_of_lt_two`), the connectivity hypothesis of the Hurewicz
theorem in degree two.

For an infinite index set the boundary of the cube is dense (`Cube.dense_boundary`). Hence a
generalized loop into a `T1` space is constant, so there is only one generalized loop
(`GenLoop.subsingleton_of_infinite`). In an arbitrary space every generalized loop is still
homotopic relative to the boundary to the constant loop (`GenLoop.homotopic_const_of_infinite`),
so the homotopy set is trivial (the instance `HomotopyGroup.subsingleton_of_infinite`).

On classes of generalized loops, Mathlib's identification of `π_0` with the path components and
of a homotopy group indexed by a singleton with the fundamental group are computed by
`HomotopyGroup.pi0EquivZerothHomotopy_mk` and `homotopyGroupEquivFundamentalGroupOfUnique_mk_asHom`,
and the identification `π_1 ≃* FundamentalGroup` and its inverse by
`HomotopyGroup.pi1MulEquivFundamentalGroup_mk` and
`HomotopyGroup.pi1MulEquivFundamentalGroup_symm_fromPath_mk`.
-/

public section

open scoped Topology Topology.Homotopy
open HomotopyGroup Topology.Homotopy

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- A pointed space is path connected if and only if its homotopy set indexed by an empty type,
such as the zeroth homotopy set `π_ 0 X x`, is a subsingleton. -/
theorem pathConnectedSpace_iff_subsingleton_homotopyGroup_zero {N : Type*} [IsEmpty N]
    (x : X) : PathConnectedSpace X ↔ Subsingleton (HomotopyGroup N X x) := by
  rw [pathConnectedSpace_iff_zerothHomotopy,
    (homotopyGroupEquivZerothHomotopyOfIsEmpty N x).subsingleton_congr]
  exact and_iff_right ⟨ZerothHomotopy.mk x⟩

/-- **A simply connected space has trivial homotopy groups below degree two**, at every base
point. -/
theorem subsingleton_homotopyGroup_of_lt_two [SimplyConnectedSpace X] (x : X) {k : ℕ}
    (hk : k < 2) : Subsingleton (π_ k X x) := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).1 inferInstance
  · exact HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton

end TauCeti

open scoped unitInterval in
/-- **There is at most one generalized loop indexed by an infinite set** in a `T1` space. -/
-- Such a loop is the base point on the dense boundary of the cube, and the fiber over the base
-- point is closed, so the loop is constant.
instance GenLoop.subsingleton_of_infinite {N X : Type*} [Infinite N] [TopologicalSpace X]
    [T1Space X] {x : X} : Subsingleton (Ω^ N X x) :=
  have hconst (f : Ω^ N X x) (y : I^N) : f y = x :=
    closure_minimal (s := Cube.boundary N) (t := ⇑f ⁻¹' {x})
      (fun y hy ↦ GenLoop.boundary f y hy) (isClosed_singleton.preimage (map_continuous f))
      ((Cube.dense_boundary N) y)
  ⟨fun f g ↦ GenLoop.ext f g fun y ↦ (hconst f y).trans (hconst g y).symm⟩

open scoped unitInterval in
/-- **Generalized loops indexed by an infinite set are null-homotopic** in every space: each is
homotopic relative to the cube boundary to `GenLoop.const`. -/
theorem GenLoop.homotopic_const_of_infinite {N X : Type*} [Infinite N] [TopologicalSpace X]
    {x : X} (f : Ω^ N X x) : GenLoop.Homotopic f GenLoop.const := by
  -- `f` is the base point `x` on the dense boundary of the cube, so each value `f y` lies in the
  -- closure of `{x}`, that is, `x` specializes to `f y`. Hence the constant loop specializes to
  -- `f` in the compact-open topology, so the two are joined by a path in `Ω^ N X x`, which is a
  -- homotopy relative to the boundary (`GenLoop.homotopic_iff_joined`).
  have hx (y : I^N) : x ⤳ f y := specializes_iff_mem_closure.2 <|
    map_mem_closure (map_continuous f) (Cube.dense_boundary N y) fun z hz ↦ GenLoop.boundary f z hz
  have h : (GenLoop.const : Ω^ N X x) ⤳ f :=
    (subtype_specializes_iff _ _).2 (ContinuousMap.specializes_coe.1 (specializes_pi.2 hx))
  exact GenLoop.homotopic_iff_joined.2
    (h.joinedIn (Set.mem_univ _) (Set.mem_univ _)).joined.symm

/-- **Homotopy sets indexed by an infinite set are trivial** in every space, since every
generalized loop is homotopic to the constant loop (`GenLoop.homotopic_const_of_infinite`). -/
instance HomotopyGroup.subsingleton_of_infinite {N X : Type*} [Infinite N] [TopologicalSpace X]
    {x : X} : Subsingleton (HomotopyGroup N X x) :=
  ⟨Quotient.ind₂ fun f g ↦ Quotient.sound <|
    (GenLoop.homotopic_const_of_infinite f).trans (GenLoop.homotopic_const_of_infinite g).symm⟩

/-- Mathlib's identification of `π_0` with the path components sends the class of a
zero-dimensional generalized loop to the path component of its value. -/
theorem HomotopyGroup.pi0EquivZerothHomotopy_mk {X : Type*} [TopologicalSpace X] {x : X}
    (γ : Ω^ (Fin 0) X x) : HomotopyGroup.pi0EquivZerothHomotopy ⟦γ⟧ = ZerothHomotopy.mk (γ 0) :=
  (rfl)

/-- Mathlib's identification of a homotopy group indexed by a singleton with the fundamental
group sends the class of a generalized loop to the class of the corresponding loop. -/
theorem homotopyGroupEquivFundamentalGroupOfUnique_mk_asHom {M X : Type*} [Unique M]
    [TopologicalSpace X] {x : X} (γ : Ω^ M X x) :
    (homotopyGroupEquivFundamentalGroupOfUnique M ⟦γ⟧).asHom =
      Path.Homotopic.Quotient.mk (genLoopEquivOfUnique M γ) :=
  (rfl)

/-- The isomorphism `pi1MulEquivFundamentalGroup` sends the class of a generalized loop `g` to the
class of the corresponding loop `genLoopEquivOfUnique (Fin 1) g`. -/
@[simp]
theorem HomotopyGroup.pi1MulEquivFundamentalGroup_mk {X : Type*} [TopologicalSpace X] {x : X}
    (g : Ω^ (Fin 1) X x) :
    pi1MulEquivFundamentalGroup ⟦g⟧ =
      FundamentalGroup.fromPath (.mk (genLoopEquivOfUnique (Fin 1) g)) :=
  (rfl)

/-- The inverse of `pi1MulEquivFundamentalGroup` sends the class of a loop `γ` to the class of the
corresponding cube loop `(genLoopEquivOfUnique (Fin 1)).symm γ`. -/
theorem HomotopyGroup.pi1MulEquivFundamentalGroup_symm_fromPath_mk {X : Type*}
    [TopologicalSpace X] {x : X} (γ : Path x x) :
    pi1MulEquivFundamentalGroup.symm (FundamentalGroup.fromPath (.mk γ)) =
      ⟦(genLoopEquivOfUnique (Fin 1)).symm γ⟧ :=
  -- Mathlib defines `pi1MulEquivFundamentalGroup` as the quotient of
  -- `genLoopEquivOfUnique (Fin 1)`, so its inverse is computed on representatives
  rfl
