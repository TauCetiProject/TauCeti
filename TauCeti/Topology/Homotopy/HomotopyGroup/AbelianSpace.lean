/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Topology.Homotopy.HomotopyGroup.FundamentalGroupAction

/-!
# Abelian spaces

A topological space `X` is **abelian** if it is path-connected and, at every base point `x`, the
fundamental group `π₁(X, x)` acts trivially on every positive-dimensional homotopy group
`πₙ(X, x)` (`TauCeti.IsAbelianSpace`). In dimension one the action is conjugation
(`TauCeti.pi1MulEquivFundamentalGroup_smul`), so the fundamental group of an abelian space is
commutative (`TauCeti.IsAbelianSpace.commute`). Commutativity of `π₁` alone does not make a space
abelian, because `π₁` may still act nontrivially on a higher homotopy group; a space is abelian
exactly when its fundamental groups are commutative and act trivially on the homotopy groups of
dimension at least two (`TauCeti.isAbelianSpace_iff_isMulCommutative`).

Base-point change along a path from `x` to `y` carries the action of a loop class at `x` to the
action of its conjugate at `y` (`TauCeti.homotopyGroupEquivOfPath_smul`). So in a path-connected
space the action is trivial at every base point as soon as it is trivial at one
(`TauCeti.isAbelianSpace_iff_forall_smul_eq_self`).

The orbits of the action are the free homotopy classes
(`TauCeti.homotopyGroup_mem_orbit_iff_exists_homotopyAlong`). Hence a path-connected space is
abelian exactly when it is `n`-simple for every `n ≥ 1`: whenever two generalized loops at `x` are
connected by a homotopy whose base point runs around a loop at `x`, they are already homotopic
relative to the boundary of the cube (`TauCeti.isAbelianSpace_iff_forall_homotopic`).

Simply connected spaces are abelian (`TauCeti.IsAbelianSpace.of_simplyConnectedSpace`).

## Main definitions

* `TauCeti.IsAbelianSpace`: path-connected, with trivial action of the fundamental group on every
  positive-dimensional homotopy group at every base point.

## Main results

* `TauCeti.homotopyGroupEquivOfPath_smul`: base-point change along a path is equivariant for the
  isomorphism of fundamental groups induced by the path.
* `TauCeti.smul_eq_self_of_joined`: triviality of the action passes along paths.
* `TauCeti.isAbelianSpace_iff_forall_smul_eq_self`: in a path-connected space it suffices to
  check one base point.
* `TauCeti.isAbelianSpace_iff_forall_homotopic`: abelian means `n`-simple for every `n ≥ 1`.
* `TauCeti.IsAbelianSpace.commute`, `TauCeti.isAbelianSpace_iff_isMulCommutative`: the
  fundamental group of an abelian space is commutative, and an abelian space is one with
  commutative fundamental group acting trivially in dimensions at least two.
* `TauCeti.IsAbelianSpace.of_simplyConnectedSpace`: simply connected spaces are abelian.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.1, p. 342.
-/

public section
noncomputable section

namespace TauCeti

open scoped Topology.Homotopy

variable {N : Type*} [Fintype N] {X : Type*} [TopologicalSpace X] {x y : X}

/-! ### Change of base point -/

/-- **Change of base point is equivariant.** Transport of homotopy classes along a path `p` from
`x` to `y` carries the action of a loop class `γ` at `x` to the action at `y` of its image under
the isomorphism of fundamental groups induced by `p`, the class of the loop that runs back along
`p`, around `γ` and forward along `p`. -/
theorem homotopyGroupEquivOfPath_smul (p : Path x y) (γ : FundamentalGroup X x)
    (a : HomotopyGroup N X x) :
    homotopyGroupEquivOfPath p (γ • a) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath p γ • homotopyGroupEquivOfPath p a := by
  -- `fundamentalGroupMulEquivOfPath p` conjugates by the class of `p`, whose inverse in the
  -- fundamental groupoid is the class of the reversed path, and composition is concatenation
  have hγ : (FundamentalGroup.fundamentalGroupMulEquivOfPath p γ).toPath =
      (Path.Homotopic.Quotient.mk p.symm).trans (γ.toPath.trans (.mk p)) :=
    rfl
  have ha : homotopyGroupTransport p.symm (homotopyGroupTransport p a) = a := by
    simpa using (homotopyGroupEquivOfPath (N := N) p).symm_apply_apply a
  rw [homotopyGroupEquivOfPath_apply, homotopyGroupEquivOfPath_apply, fundamentalGroup_smul_def,
    fundamentalGroup_smul_def, hγ, homotopyGroupTransportQuotient_trans,
    homotopyGroupTransportQuotient_trans, homotopyGroupTransportQuotient_mk,
    homotopyGroupTransportQuotient_mk, Function.comp_apply, Function.comp_apply, ha]

/-- **Triviality of the action passes along paths.** If the fundamental group at `x` acts
trivially on the homotopy group indexed by `N` at `x`, then the fundamental group at any point `y`
joined to `x` acts trivially on the homotopy group indexed by `N` at `y`. -/
theorem smul_eq_self_of_joined (h : Joined x y)
    (H : ∀ (γ : FundamentalGroup X x) (a : HomotopyGroup N X x), γ • a = a)
    (δ : FundamentalGroup X y) (b : HomotopyGroup N X y) : δ • b = b := by
  obtain ⟨p⟩ := h
  rw [← (FundamentalGroup.fundamentalGroupMulEquivOfPath p).apply_symm_apply δ,
    ← (homotopyGroupEquivOfPath p).apply_symm_apply b, ← homotopyGroupEquivOfPath_smul, H]

/-! ### Abelian spaces -/

/-- A topological space is **abelian** if it is path-connected and, at every base point, its
fundamental group acts trivially on every positive-dimensional homotopy group. In dimension one
the action is conjugation, so the fundamental group of an abelian space is commutative
(`TauCeti.IsAbelianSpace.commute`). -/
class IsAbelianSpace (X : Type*) [TopologicalSpace X] : Prop extends PathConnectedSpace X where
  /-- The fundamental group acts trivially on every positive-dimensional homotopy group. -/
  smul_eq_self (x : X) (n : ℕ) (γ : FundamentalGroup X x) (a : HomotopyGroup (Fin (n + 1)) X x) :
    γ • a = a

attribute [simp] IsAbelianSpace.smul_eq_self

/-- **Base point independence.** A path-connected space is abelian as soon as its fundamental
group acts trivially on the positive-dimensional homotopy groups at a single base point. -/
theorem isAbelianSpace_iff_forall_smul_eq_self [PathConnectedSpace X] (x : X) :
    IsAbelianSpace X ↔ ∀ (n : ℕ) (γ : FundamentalGroup X x)
      (a : HomotopyGroup (Fin (n + 1)) X x), γ • a = a :=
  ⟨fun _ n ↦ IsAbelianSpace.smul_eq_self x n, fun H ↦
    { smul_eq_self y n := smul_eq_self_of_joined (PathConnectedSpace.joined x y) (H n) }⟩

/-- **Abelian spaces are those that are `n`-simple for all `n ≥ 1`.** A space is abelian exactly
when it is path-connected and any two generalized loops at a point that are connected by a
homotopy whose base point runs around a loop are homotopic relative to the boundary of the cube:
free and based homotopy classes of maps from spheres agree. -/
theorem isAbelianSpace_iff_forall_homotopic :
    IsAbelianSpace X ↔ PathConnectedSpace X ∧ ∀ (x : X) (n : ℕ) (γ : Path x x)
      (f g : Ω^ (Fin (n + 1)) X x), Nonempty (GenLoop.HomotopyAlong γ f g) →
        _root_.GenLoop.Homotopic f g := by
  refine ⟨fun h ↦ ⟨h.toPathConnectedSpace, fun x n γ f g hfg ↦ ?_⟩, fun ⟨_, H⟩ ↦
    { smul_eq_self x n γ a := ?_ }⟩
  · let a : HomotopyGroup (Fin (n + 1)) X x := ⟦f⟧
    obtain ⟨δ, hδ⟩ := (homotopyGroup_mem_orbit_iff_exists_homotopyAlong (a := a) (b := ⟦g⟧)
      rfl rfl).2 ⟨γ, hfg⟩
    exact Quotient.exact ((IsAbelianSpace.smul_eq_self x n δ a).symm.trans hδ)
  · obtain ⟨f, hf⟩ := Quotient.exists_rep a
    obtain ⟨g, hg⟩ := Quotient.exists_rep (γ • a)
    obtain ⟨δ, hδ⟩ := (homotopyGroup_mem_orbit_iff_exists_homotopyAlong hf.symm hg.symm).1
      ⟨γ, rfl⟩
    exact hg.symm.trans ((Quotient.sound (H x n δ f g hδ)).symm.trans hf)

namespace IsAbelianSpace

/-- **The fundamental group of an abelian space is commutative**: the action of `π₁(X, x)` on
`π₁(X, x)` is conjugation, and it is trivial. -/
theorem commute [IsAbelianSpace X] (γ δ : FundamentalGroup X x) : Commute γ δ := by
  have h := congrArg HomotopyGroup.pi1MulEquivFundamentalGroup
    (smul_eq_self x 0 γ (HomotopyGroup.pi1MulEquivFundamentalGroup.symm δ))
  rw [pi1MulEquivFundamentalGroup_smul, MulEquiv.apply_symm_apply, MulAut.conj_apply] at h
  exact mul_inv_eq_iff_eq_mul.1 h

instance isMulCommutative [IsAbelianSpace X] (x : X) :
    IsMulCommutative (FundamentalGroup X x) :=
  ⟨⟨fun γ δ ↦ (commute γ δ).eq⟩⟩

/-- **Simply connected spaces are abelian**: their fundamental groups are trivial. -/
instance (priority := 100) of_simplyConnectedSpace [SimplyConnectedSpace X] :
    IsAbelianSpace X where
  smul_eq_self _ _ γ a := fundamentalGroup_smul_eq_self γ a

end IsAbelianSpace

/-- **Abelian spaces in terms of commutativity.** A space is abelian exactly when it is
path-connected, its fundamental groups are commutative, and they act trivially on the homotopy
groups of dimension at least two. -/
theorem isAbelianSpace_iff_isMulCommutative :
    IsAbelianSpace X ↔ PathConnectedSpace X ∧ (∀ x : X, IsMulCommutative (FundamentalGroup X x)) ∧
      ∀ (x : X) (n : ℕ) (γ : FundamentalGroup X x) (a : HomotopyGroup (Fin (n + 2)) X x),
        γ • a = a := by
  refine ⟨fun h ↦ ⟨h.toPathConnectedSpace, IsAbelianSpace.isMulCommutative, fun x n ↦
    IsAbelianSpace.smul_eq_self x (n + 1)⟩, fun ⟨_, hcomm, H⟩ ↦ { smul_eq_self x n := ?_ }⟩
  rcases n with _ | n
  · intro γ a
    apply HomotopyGroup.pi1MulEquivFundamentalGroup.injective
    rw [pi1MulEquivFundamentalGroup_smul, MulAut.conj_apply, (hcomm x).is_comm.comm γ,
      mul_inv_cancel_right]
  · exact H x n

end TauCeti
