/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiberCast
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Equivariant.Basic
public import TauCeti.Topology.VectorBundle.LinearAction

/-!
# Group actions on variable-rank bundles as linear bundle actions

An action `α : A.LinearAction G` of a group on a variable-rank bundle atlas is given by the maps
`α.act g x : A.Fiber x → A.Fiber (g • x)`. The notion `TauCeti.LinearBundleAction` of a linear
action on a family of topological vector spaces records instead the isomorphisms from the fibre over
`g⁻¹ • y` to the fibre over `y`. This file translates the first into the second
(`TauCeti.FiniteRankAtlas.LinearAction.toLinearBundleAction`), for the topology of the total space
of `A`. Constructions for `TauCeti.LinearBundleAction` that do not use a fixed model fibre, such as
averaging bundle maps over the group, then apply to bundles of variable rank.

## Main definitions

* `TauCeti.FiniteRankAtlas.LinearAction.toLinearBundleAction`: the linear bundle action of a group
  action on a variable-rank bundle atlas.

## Main results

* `TauCeti.FiniteRankAtlas.LinearAction.toLinearBundleAction_apply`: its fibre map for `g` over `y`
  is `α.act g (g⁻¹ • y)`, with values read in the fibre over `y = g • g⁻¹ • y`.
* `TauCeti.FiniteRankAtlas.LinearAction.toLinearBundleAction_symm_apply`: its inverse fibre map for
  `g` over `y` is `α.act g⁻¹ y`.
* `TauCeti.FiniteRankAtlas.LinearAction.forall_apply_toLinearBundleAction_iff`: a family of maps
  between fibres intertwines the linear bundle actions exactly when it intertwines the actions.
-/

public section

open Bundle

namespace TauCeti.FiniteRankAtlas.LinearAction

universe u v w

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]
  {G : Type w} [Group G] [TopologicalSpace G] [MulAction G X] {A D : FiniteRankAtlas 𝕜 X}

/-- The fibre isomorphism from `g⁻¹ • y` to `y` given by the action of `g`. Its inverse is the
action of `g⁻¹`. -/
private noncomputable def fiberEquiv (α : A.LinearAction G) (g : G) (y : X) :
    A.Fiber (g⁻¹ • y) ≃L[𝕜] A.Fiber y where
  toLinearMap := (fiberCast (R := 𝕜) (E := A.Fiber) (smul_inv_smul g y)).toLinearMap ∘ₗ
    α.act g (g⁻¹ • y)
  invFun := α.act g⁻¹ y
  left_inv w := TotalSpace.mk_inj.1 <|
    (α.mk_act_congr g⁻¹ (mk_fiberCast (F := Unit) (R := 𝕜) (E := A.Fiber) _ _)).trans
      (α.mk_act_inv_act g (g⁻¹ • y) w)
  right_inv v := TotalSpace.mk_inj.1 <|
    (mk_fiberCast (F := Unit) (R := 𝕜) (E := A.Fiber) _ _).trans (α.mk_act_act_inv g y v)
  continuous_toFun := LinearMap.continuous_on_pi _
  continuous_invFun := LinearMap.continuous_on_pi _

private theorem mk_fiberEquiv (α : A.LinearAction G) (g : G) (y : X) (w : A.Fiber (g⁻¹ • y)) :
    (⟨y, α.fiberEquiv g y w⟩ : TotalSpace Unit A.Fiber) =
      ⟨g • g⁻¹ • y, α.act g (g⁻¹ • y) w⟩ :=
  mk_fiberCast (F := Unit) (R := 𝕜) (E := A.Fiber) _ _

/-- **The linear bundle action of a group action on a variable-rank bundle atlas.** Its fibre map
for `g` over `y` is the action of `g` from the fibre over `g⁻¹ • y` to the fibre over
`g • g⁻¹ • y = y`. -/
noncomputable def toLinearBundleAction [ContinuousInv G] (α : A.LinearAction G) :
    LinearBundleAction 𝕜 Unit A.Fiber G where
  toFun := α.fiberEquiv
  map_one' s y := TotalSpace.mk_inj.1 <| (α.mk_fiberEquiv 1 y _).trans <|
    (α.mk_act_one _ _).trans <| congrArg (fun x ↦ (⟨x, s x⟩ : TotalSpace Unit A.Fiber)) (by simp)
  map_mul' g h s y := TotalSpace.mk_inj.1 <| (α.mk_fiberEquiv (g * h) y _).trans <|
    (α.mk_act_mul g h _ _).trans <| (α.mk_act_congr g <|
      (α.mk_act_congr h (congrArg (fun x ↦ (⟨x, s x⟩ : TotalSpace Unit A.Fiber))
        (by rw [mul_inv_rev, mul_smul]))).trans (α.mk_fiberEquiv h (g⁻¹ • y) _).symm).trans
          (α.mk_fiberEquiv g y _).symm
  continuous_symm' := α.continuous_act.comp (continuous_fst.inv.prodMk continuous_snd)

variable [ContinuousInv G] (α : A.LinearAction G) (β : D.LinearAction G)

/-- The fibre map of the linear bundle action for `g` over `y` is the action of `g` on the fibre
over `g⁻¹ • y`, followed by the identification of the fibres over `g • g⁻¹ • y` and `y`. -/
@[simp]
theorem toLinearBundleAction_apply (g : G) (y : X) (w : A.Fiber (g⁻¹ • y)) :
    α.toLinearBundleAction g y w =
      fiberCast (R := 𝕜) (E := A.Fiber) (smul_inv_smul g y) (α.act g (g⁻¹ • y) w) := (rfl)

/-- The inverse fibre map of the linear bundle action for `g` over `y` is the action of `g⁻¹`. -/
@[simp]
theorem toLinearBundleAction_symm_apply (g : G) (y : X) (v : A.Fiber y) :
    (α.toLinearBundleAction g y).symm v = α.act g⁻¹ y v := (rfl)

/-- As points of the total space, the fibre map of the linear bundle action for `g` over `y` is the
action of `g` on the fibre over `g⁻¹ • y`. -/
theorem mk_toLinearBundleAction_apply (g : G) (y : X) (w : A.Fiber (g⁻¹ • y)) :
    (⟨y, α.toLinearBundleAction g y w⟩ : TotalSpace Unit A.Fiber) =
      ⟨g • g⁻¹ • y, α.act g (g⁻¹ • y) w⟩ :=
  α.mk_fiberEquiv g y w

/-- A family of maps between the fibres of two bundles intertwines the linear bundle actions of `g`
over `y` exactly when it intertwines the actions of `g⁻¹` on the fibres over `y`. -/
theorem forall_apply_toLinearBundleAction_iff {s : ∀ x, A.Fiber x → D.Fiber x} {g : G} {y : X} :
    (∀ w, s y (α.toLinearBundleAction g y w) = β.toLinearBundleAction g y (s (g⁻¹ • y) w)) ↔
      ∀ v, s (g⁻¹ • y) (α.act g⁻¹ y v) = β.act g⁻¹ y (s y v) := by
  refine (α.toLinearBundleAction g y).symm.surjective.forall.trans (forall_congr' fun v ↦ ?_)
  rw [ContinuousLinearEquiv.apply_symm_apply, ← ContinuousLinearEquiv.symm_apply_eq,
    toLinearBundleAction_symm_apply, toLinearBundleAction_symm_apply, eq_comm]

end TauCeti.FiniteRankAtlas.LinearAction
