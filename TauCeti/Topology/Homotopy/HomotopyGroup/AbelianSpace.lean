/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Topology.Homotopy.HomotopyGroup.FundamentalGroupAction
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.Basic

/-!
# Abelian spaces

A topological space `X` is **abelian** if it is path-connected and, at every base point `x`, the
fundamental group `π₁(X, x)` acts trivially on every positive-dimensional homotopy group
`πₙ(X, x)` (`TauCeti.IsAbelianSpace`). In dimension one the action is conjugation
(`TauCeti.pi1MulEquivFundamentalGroup_smul`), so the fundamental group of an abelian space is
commutative (`FundamentalGroup.commute_of_isAbelianSpace`). Commutativity of `π₁` alone does not
make a space abelian, because `π₁` may still act nontrivially on a higher homotopy group; a space
is abelian exactly when it is path-connected and its fundamental groups are commutative and act
trivially on the homotopy groups of dimension at least two
(`TauCeti.isAbelianSpace_iff_isMulCommutative_and_forall_smul_eq_self`).

Base-point change along a path from `x` to `y` carries the action of a loop class at `x` to the
action of its conjugate at `y` (`Path.homotopyGroupEquivOfPath_smul`). So in a path-connected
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

* `TauCeti.isAbelianSpace_iff_forall_smul_eq_self`: in a path-connected space it suffices to
  check one base point.
* `TauCeti.isAbelianSpace_iff_forall_homotopic`: abelian means `n`-simple for every `n ≥ 1`.
* `FundamentalGroup.commute_of_isAbelianSpace`,
  `TauCeti.isAbelianSpace_iff_isMulCommutative_and_forall_smul_eq_self`: the fundamental group of an
  abelian space is commutative, and an abelian space is a path-connected space whose fundamental
  groups are commutative and act trivially in dimensions at least two.
* `TauCeti.IsAbelianSpace.of_simplyConnectedSpace`: simply connected spaces are abelian.
* `TauCeti.IsAbelianSpace.homotopyGroupTransport_eq_self`: in an abelian space, transport along a
  loop is the identity on the homotopy groups indexed by any finite type.
* `ContinuousMap.IsWeakHomotopyEquivalence.isAbelianSpace_iff`: being abelian is invariant under
  weak homotopy equivalence.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.1, p. 342.
-/

public section
noncomputable section

namespace TauCeti

open scoped Topology.Homotopy

variable {X : Type*} [TopologicalSpace X] {x : X}

/-! ### Abelian spaces -/

/-- A topological space is **abelian** if it is path-connected and, at every base point, its
fundamental group acts trivially on every positive-dimensional homotopy group. In dimension one
the action is conjugation, so the fundamental group of an abelian space is commutative
(`FundamentalGroup.commute_of_isAbelianSpace`). -/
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
    { smul_eq_self y n := Joined.smul_eq_self (PathConnectedSpace.joined x y) (H n) }⟩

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
theorem _root_.FundamentalGroup.commute_of_isAbelianSpace [IsAbelianSpace X]
    (γ δ : FundamentalGroup X x) : Commute γ δ := by
  have h := congrArg HomotopyGroup.pi1MulEquivFundamentalGroup
    (smul_eq_self x 0 γ (HomotopyGroup.pi1MulEquivFundamentalGroup.symm δ))
  rw [pi1MulEquivFundamentalGroup_smul, MulEquiv.apply_symm_apply, MulAut.conj_apply] at h
  exact mul_inv_eq_iff_eq_mul.1 h

instance isMulCommutative [IsAbelianSpace X] (x : X) :
    IsMulCommutative (FundamentalGroup X x) :=
  ⟨⟨fun γ δ ↦ (FundamentalGroup.commute_of_isAbelianSpace γ δ).eq⟩⟩

/-- **Simply connected spaces are abelian**: their fundamental groups are trivial. -/
instance (priority := 100) of_simplyConnectedSpace [SimplyConnectedSpace X] :
    IsAbelianSpace X where
  smul_eq_self _ _ γ a := fundamentalGroup_smul_eq_self γ a

/-- In an abelian space, transport along a loop is the identity on the homotopy group indexed by any
finite type of cube directions. -/
theorem homotopyGroupTransport_eq_self [IsAbelianSpace X] {N : Type*} [Fintype N]
    (γ : Path x x) (a : HomotopyGroup N X x) : homotopyGroupTransport γ a = a := by
  rcases isEmpty_or_nonempty N with _ | _
  · -- In dimension zero there is a single class, as `X` is path-connected.
    have := (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (N := N) x).1 inferInstance
    exact Subsingleton.elim _ _
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := N))
  obtain ⟨a, rfl⟩ := (HomotopyGroup.congrEquiv (Fintype.equivFinOfCardEq hn).symm).surjective a
  rw [homotopyGroupTransport_congrEquiv, ← fundamentalGroup_smul_mk, smul_eq_self]

end IsAbelianSpace

/-- **Being abelian is invariant under weak homotopy equivalence.** -/
theorem _root_.ContinuousMap.IsWeakHomotopyEquivalence.isAbelianSpace_iff {Y : Type*}
    [TopologicalSpace Y] {f : C(X, Y)} (hf : f.IsWeakHomotopyEquivalence) :
    IsAbelianSpace X ↔ IsAbelianSpace Y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- Loops and homotopy classes at `f x` come from `X`, where the action is trivial.
    have := hf.pathConnectedSpace_iff.1 inferInstance
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    refine (isAbelianSpace_iff_forall_smul_eq_self (f x)).2 fun n γ a ↦ ?_
    obtain ⟨γ, rfl⟩ := (HomotopyGroup.surjective_map_iff_surjective_mapOfEq f rfl).1
      (hf.bijective 1 x).surjective γ
    obtain ⟨a, rfl⟩ := (hf.bijective (n + 1) x).surjective a
    rw [FundamentalGroup.mapOfEq_rfl, ← map_fundamentalGroup_smul, IsAbelianSpace.smul_eq_self]
  · have := hf.pathConnectedSpace_iff.2 inferInstance
    exact { smul_eq_self x n γ a := (hf.bijective (n + 1) x).injective <| by
              rw [map_fundamentalGroup_smul, IsAbelianSpace.smul_eq_self] }

/-- **Abelian spaces in terms of commutativity.** A space is abelian exactly when it is
path-connected, its fundamental groups are commutative, and they act trivially on the homotopy
groups of dimension at least two. -/
theorem isAbelianSpace_iff_isMulCommutative_and_forall_smul_eq_self :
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
