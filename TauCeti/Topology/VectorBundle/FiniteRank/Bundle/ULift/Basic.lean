/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Bundle.Basic
public import TauCeti.Topology.VectorBundle.ULift

import TauCeti.Topology.Constructions.SumProd
import TauCeti.Topology.FiberBundle.TotalSpace

import TauCeti.Topology.Algebra.Module.Equiv.Basic

/-!
# Universe lifting for variable-rank vector bundles

For `V : FiniteRankBundle.{w} 𝕜 X`, `V.ulift` lifts every fibre to
`ULift.{w'} (V.Fiber x)` in `Type (max w w')`, equipped with the fibrewise equivalence
`ContinuousLinearEquiv.ulift` and glued total-space comparison `uliftTotalSpaceHomeomorph`. This
defines `uliftFunctor 𝕜 X : FiniteRankBundle.{w} 𝕜 X ⥤ FiniteRankBundle.{max w w'} 𝕜 X`,
which is unconditionally additive in all universes `w, w', u, v`. For its comparison with
`toAtlasFunctor` and full faithfulness, see
`TauCeti.Topology.VectorBundle.FiniteRank.Bundle.ULift.Comparison`.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, §1.1.
* D. Husemoller, *Fibre Bundles*, Chapter 3.
-/

public section

open Bundle CategoryTheory Topology

namespace TauCeti.FiniteRankBundle

universe w w' u v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]

section ULift

variable (V : FiniteRankBundle.{w} 𝕜 X)

/-- Lift the fibres of a variable-rank vector bundle from `Type w` to `Type (max w w')`. -/
-- Expose the rank and fibre projections so `V.ulift.Fiber` reduces to `ULift (V.Fiber ·)`.
@[expose, implicit_reducible] noncomputable def ulift :
    FiniteRankBundle.{max w w'} 𝕜 X :=
  { rank := V.rank, Fiber x := ULift.{w'} (V.Fiber x) }

@[simp] theorem rank_ulift :
    (V.ulift : FiniteRankBundle.{max w w'} 𝕜 X).rank = V.rank := by rfl

@[simp] theorem fiber_ulift (x : X) :
    (V.ulift : FiniteRankBundle.{max w w'} 𝕜 X).Fiber x =
      ULift.{w'} (V.Fiber x) := by rfl

/-- On `V.ulift`, the preferred fibre equivalence at `x` factors through
`ContinuousLinearEquiv.ulift`. -/
@[simp] theorem fiberContinuousLinearEquiv_ulift (x : X) :
    (V.ulift : FiniteRankBundle.{max w w'} 𝕜 X).fiberContinuousLinearEquiv x =
      (ContinuousLinearEquiv.ulift : ULift.{w'} (V.Fiber x) ≃L[𝕜] V.Fiber x).trans
        (V.fiberContinuousLinearEquiv x) := by
  refine DFunLike.ext _ _ fun v ↦ ?_
  have h := DFunLike.congr_fun
    (TauCeti.continuousLinearEquivAt_ulift (𝕜 := 𝕜) (Fin (V.rank x) → 𝕜)
      (V.StratumFiber (V.rank x)) ⟨x, rfl⟩) v
  rw [VectorBundle.continuousLinearEquivAt_apply, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.ulift_apply, VectorBundle.continuousLinearEquivAt_apply] at h
  rw [FiniteRankBundle.fiberContinuousLinearEquiv_apply, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.ulift_apply, FiniteRankBundle.fiberContinuousLinearEquiv_apply]
  exact h

/-- The glued total space of `V.ulift` is homeomorphic over `X` to `TotalSpace Unit V.Fiber` via
`ULift.down` on fibres. -/
noncomputable def uliftTotalSpaceHomeomorph :
    TotalSpace Unit (V.ulift : FiniteRankBundle.{max w w'} 𝕜 X).Fiber ≃ₜ
      TotalSpace Unit V.Fiber :=
  (FiniteRankBundle.totalSpaceHomeomorph
      (V.ulift : FiniteRankBundle.{max w w'} 𝕜 X)).symm.trans
    ((Homeomorph.sigmaCongrRight fun n ↦
        TauCeti.uliftTotalSpaceHomeomorph (Fin n → 𝕜) (V.StratumFiber n)).trans
      (FiniteRankBundle.totalSpaceHomeomorph V))

@[simp] theorem uliftTotalSpaceHomeomorph_apply
    (p : TotalSpace Unit (V.ulift : FiniteRankBundle.{max w w'} 𝕜 X).Fiber) :
    V.uliftTotalSpaceHomeomorph p = ⟨p.proj, p.snd.down⟩ := by
  simp only [uliftTotalSpaceHomeomorph, Homeomorph.trans_apply, Homeomorph.sigmaCongrRight_apply,
    FiniteRankBundle.totalSpaceHomeomorph_symm_apply, TauCeti.uliftTotalSpaceHomeomorph_apply,
    FiniteRankBundle.totalSpaceHomeomorph_apply]

@[simp] theorem uliftTotalSpaceHomeomorph_symm_apply (p : TotalSpace Unit V.Fiber) :
    (V.uliftTotalSpaceHomeomorph : TotalSpace Unit
      (V.ulift : FiniteRankBundle.{max w w'} 𝕜 X).Fiber ≃ₜ _).symm p =
      ⟨p.proj, ULift.up p.snd⟩ := by
  simp only [uliftTotalSpaceHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
    Homeomorph.sigmaCongrRight_symm, Homeomorph.sigmaCongrRight_apply,
    FiniteRankBundle.totalSpaceHomeomorph_symm_apply,
    TauCeti.uliftTotalSpaceHomeomorph_symm_apply, FiniteRankBundle.totalSpaceHomeomorph_apply]

end ULift

/-- Continuity on total spaces of a bundle morphism lifted along `ULift`. -/
theorem continuous_uliftMap {V W : FiniteRankBundle.{w} 𝕜 X} (f : V ⟶ W) :
    Continuous fun p : TotalSpace Unit (V.ulift : FiniteRankBundle.{max w w'} 𝕜 X).Fiber ↦
      (⟨p.proj, (LinearEquiv.arrowCongr
        (ContinuousLinearEquiv.ulift :
          ULift.{w'} (V.Fiber p.proj) ≃L[𝕜] V.Fiber p.proj).symm.toLinearEquiv
        (ContinuousLinearEquiv.ulift :
          ULift.{w'} (W.Fiber p.proj) ≃L[𝕜] W.Fiber p.proj).symm.toLinearEquiv
        (f.fiberMap p.proj)) p.snd⟩ :
        TotalSpace Unit (W.ulift : FiniteRankBundle.{max w w'} 𝕜 X).Fiber) :=
  continuous_totalSpace_conj V.uliftTotalSpaceHomeomorph.continuous
    W.uliftTotalSpaceHomeomorph.symm.continuous
    V.uliftTotalSpaceHomeomorph_apply W.uliftTotalSpaceHomeomorph_symm_apply
    (fun p ↦ by
      rw [ContinuousLinearEquiv.arrowCongr_toLinearEquiv_apply, ContinuousLinearEquiv.symm_symm,
        ContinuousLinearEquiv.ulift_symm_apply, ContinuousLinearEquiv.ulift_apply])
    f.continuous_totalSpaceMap

variable (𝕜 X) in
/-- Lift variable-rank vector bundles and their morphisms from fibre universe `w` to `max w w'`.
On morphisms, `(uliftFunctor 𝕜 X).map f` acts on each lifted fibre by applying `ULift.down`, then
`f.fiberMap x`, then `ULift.up` (see `fiberMap_uliftFunctor_map_apply`). -/
-- Expose the object assignment so evaluated morphisms act on `ULift (V.Fiber ·)`.
@[expose, implicit_reducible] noncomputable def uliftFunctor :
    FiniteRankBundle.{w} 𝕜 X ⥤ FiniteRankBundle.{max w w'} 𝕜 X where
  obj V := V.ulift
  map {V W} f :=
    { fiberMap x := LinearEquiv.arrowCongr
        (ContinuousLinearEquiv.ulift : ULift.{w'} (V.Fiber x) ≃L[𝕜] V.Fiber x).symm.toLinearEquiv
        (ContinuousLinearEquiv.ulift : ULift.{w'} (W.Fiber x) ≃L[𝕜] W.Fiber x).symm.toLinearEquiv
        (f.fiberMap x)
      continuous_totalSpaceMap := continuous_uliftMap f }
  map_id V := hom_ext fun x ↦ LinearMap.ext fun v ↦ by simp
  map_comp {V W Z} f g := hom_ext fun x ↦
    LinearEquiv.arrowCongr_comp
      (ContinuousLinearEquiv.ulift : ULift.{w'} (V.Fiber x) ≃L[𝕜] V.Fiber x).symm.toLinearEquiv
      (ContinuousLinearEquiv.ulift : ULift.{w'} (W.Fiber x) ≃L[𝕜] W.Fiber x).symm.toLinearEquiv
      (ContinuousLinearEquiv.ulift : ULift.{w'} (Z.Fiber x) ≃L[𝕜] Z.Fiber x).symm.toLinearEquiv
      (f.fiberMap x) (g.fiberMap x)

@[simp] theorem uliftFunctor_obj (V : FiniteRankBundle.{w} 𝕜 X) :
    (uliftFunctor.{w, w'} 𝕜 X).obj V =
      (V.ulift : FiniteRankBundle.{max w w'} 𝕜 X) := by rfl

/-- On `(uliftFunctor 𝕜 X).obj V`, the preferred fibre equivalence at `x` factors through
`ContinuousLinearEquiv.ulift`. -/
@[simp] theorem fiberContinuousLinearEquiv_uliftFunctor_obj (V : FiniteRankBundle.{w} 𝕜 X)
    (x : X) :
    ((uliftFunctor.{w, w'} 𝕜 X).obj V).fiberContinuousLinearEquiv x =
      (ContinuousLinearEquiv.ulift : ULift.{w'} (V.Fiber x) ≃L[𝕜] V.Fiber x).trans
        (V.fiberContinuousLinearEquiv x) :=
  V.fiberContinuousLinearEquiv_ulift x

variable {V W : FiniteRankBundle.{w} 𝕜 X}

/-- Evaluating the lifted bundle morphism `(uliftFunctor 𝕜 X).map f` on a fibre element `v`
applies `ULift.down`, then `f.fiberMap x`, then `ULift.up`. -/
@[simp] theorem fiberMap_uliftFunctor_map_apply (f : V ⟶ W) (x : X)
    (v : ((uliftFunctor.{w, w'} 𝕜 X).obj V).Fiber x) :
    ((uliftFunctor.{w, w'} 𝕜 X).map f).fiberMap x v = ULift.up (f.fiberMap x v.down) := by
  dsimp only [uliftFunctor]
  rw [ContinuousLinearEquiv.arrowCongr_toLinearEquiv_apply, ContinuousLinearEquiv.symm_symm,
    ContinuousLinearEquiv.ulift_symm_apply, ContinuousLinearEquiv.ulift_apply]

instance : (uliftFunctor.{w, w'} 𝕜 X).Additive where
  map_add {_ _ f g} := hom_ext fun x ↦
    map_add (LinearEquiv.arrowCongr _ _) (f.fiberMap x) (g.fiberMap x)

end TauCeti.FiniteRankBundle
