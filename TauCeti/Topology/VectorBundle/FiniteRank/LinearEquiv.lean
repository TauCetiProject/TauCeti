/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Dual
public import TauCeti.Topology.VectorBundle.Hom
import TauCeti.Topology.VectorBundle.Dual

/-!
# Coordinate changes and duals for `FiniteRankBundleCore.ofLinearEquiv`

Given `e : F ≃L[𝕜] (Fin r → 𝕜)`, `ofLinearEquivChangeIso` relates `ofLinearEquiv e₁ V` and `e₂`
via `e₁.symm.trans e₂`, and over a complete field `ofLinearEquivDualIso` identifies
`(ofLinearEquiv e V).dual` with `ofLinearEquiv e.dualCoords (fun y ↦ V y →L[𝕜] 𝕜)`.
-/

public section

open Bundle CategoryTheory Set VectorBundleCore

namespace TauCeti.FiniteRankBundleCore

universe u v w z
section General
variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {B : Type u} [TopologicalSpace B]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-! ### Change of model coordinates -/
section Change
variable {r₁ r₂ r₃ : ℕ} (e₁ : F ≃L[𝕜] (Fin r₁ → 𝕜)) (e₂ : F ≃L[𝕜] (Fin r₂ → 𝕜))
  (e₃ : F ≃L[𝕜] (Fin r₃ → 𝕜)) (V : B → Type z)
  [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- Changing model coordinates intertwines transitions of `ofLinearEquiv e₁ V` and `e₂`. -/
theorem coordChange_comp_ofLinearEquiv_change (b c x : B) :
    ((e₁.symm.trans e₂).toContinuousLinearMap.comp ((ofLinearEquiv e₁ V).core.coordChange b c x)) =
      ((ofLinearEquiv e₂ V).core.coordChange b c x).comp (e₁.symm.trans e₂).toContinuousLinearMap :=
  ContinuousLinearMap.ext fun u ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, coordChange_ofLinearEquiv,
      coordChange_ofLinearEquiv]
    dsimp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.arrowCongr_apply,
      ContinuousLinearEquiv.trans_apply]
    rw [e₁.symm_apply_apply, e₂.symm_apply_apply]

/-- Changing coordinates from `e₁` to `e₂` induces a constant-matrix iso `e₁.symm.trans e₂`. -/
noncomputable def ofLinearEquivChangeIso : ofLinearEquiv e₁ V ≅ ofLinearEquiv e₂ V :=
  constIso (fun i ↦ ((baseSet_ofLinearEquiv e₁ V i).trans (baseSet_ofLinearEquiv e₂ V i).symm).le)
    (e₁.symm.trans e₂) fun b c x _ _ ↦ coordChange_comp_ofLinearEquiv_change e₁ e₂ V b c x
@[simp] theorem fiberMap_ofLinearEquivChangeIso_hom (x : B) :
    (ofLinearEquivChangeIso e₁ e₂ V).hom.fiberMap x =
      (e₁.symm.trans e₂ : (Fin r₁ → 𝕜) →L[𝕜] (Fin r₂ → 𝕜)) := fiberMap_constIso_hom _ _ _ x
@[simp] theorem fiberMap_ofLinearEquivChangeIso_inv (x : B) :
    (ofLinearEquivChangeIso e₁ e₂ V).inv.fiberMap x =
      (e₂.symm.trans e₁ : (Fin r₂ → 𝕜) →L[𝕜] (Fin r₁ → 𝕜)) := fiberMap_constIso_inv _ _ _ x
/-- Changing from a coordinate equivalence to itself is the identity isomorphism. -/
@[simp] theorem ofLinearEquivChangeIso_self :
    ofLinearEquivChangeIso e₁ e₁ V = Iso.refl (ofLinearEquiv e₁ V) :=
  Iso.ext <| hom_ext fun x ↦ by
    rw [Iso.refl_hom, fiberMap_id, fiberMap_ofLinearEquivChangeIso_hom,
      ContinuousLinearEquiv.symm_trans_self, ContinuousLinearEquiv.coe_refl]
    -- `(ofLinearEquiv e₁ V).rank` reduces definitionally to `r₁` (`rank_ofLinearEquiv`).
    dsimp only [ofLinearEquiv]
/-- Inverting a coordinate-change isomorphism reverses the two coordinate equivalences. -/
@[simp] theorem ofLinearEquivChangeIso_symm :
    (ofLinearEquivChangeIso e₁ e₂ V).symm = ofLinearEquivChangeIso e₂ e₁ V :=
  Iso.ext <| hom_ext fun x ↦ by
    rw [Iso.symm_hom, fiberMap_ofLinearEquivChangeIso_inv, fiberMap_ofLinearEquivChangeIso_hom]
/-- Composing the `.hom` morphisms of successive coordinate changes yields the direct change. -/
@[simp] theorem ofLinearEquivChangeIso_hom_comp :
    (ofLinearEquivChangeIso e₁ e₂ V).hom ≫ (ofLinearEquivChangeIso e₂ e₃ V).hom =
      (ofLinearEquivChangeIso e₁ e₃ V).hom :=
  hom_ext fun x ↦ by ext v; simp [fiberMap_ofLinearEquivChangeIso_hom]
/-- Composing the `.inv` morphisms of successive coordinate changes yields the direct inverse. -/
@[simp] theorem ofLinearEquivChangeIso_inv_comp :
    (ofLinearEquivChangeIso e₂ e₃ V).inv ≫ (ofLinearEquivChangeIso e₁ e₂ V).inv =
      (ofLinearEquivChangeIso e₁ e₃ V).inv := by
  simpa only [← Iso.symm_hom, ofLinearEquivChangeIso_symm] using
    ofLinearEquivChangeIso_hom_comp e₃ e₂ e₁ V
/-- Composing two coordinate-change isomorphisms yields the direct coordinate-change iso. -/
@[simp] theorem ofLinearEquivChangeIso_trans :
    (ofLinearEquivChangeIso e₁ e₂ V).trans (ofLinearEquivChangeIso e₂ e₃ V) =
      ofLinearEquivChangeIso e₁ e₃ V := Iso.ext (ofLinearEquivChangeIso_hom_comp e₁ e₂ e₃ V)
/-- Coordinate-change isomorphisms commute with `ofLinearEquivTotalSpaceHomeomorph`. -/
theorem ofLinearEquivTotalSpaceHomeomorph_changeIso_hom
    (p : (ofLinearEquiv e₁ V).core.TotalSpace) :
    ofLinearEquivTotalSpaceHomeomorph e₂ V ((ofLinearEquivChangeIso e₁ e₂ V).hom.totalSpaceMap p) =
      ofLinearEquivTotalSpaceHomeomorph e₁ V p := by
  rcases p with ⟨x, u⟩
  rw [CoordinateHom.totalSpaceMap_mk, ofLinearEquivTotalSpaceHomeomorph_apply,
    ofLinearEquivTotalSpaceHomeomorph_apply, fiberMap_ofLinearEquivChangeIso_hom]
  exact congrArg (TotalSpace.mk' F x) <| (ofLinearEquivFiberEquiv_apply e₂ V x _).trans <|
    (congrArg (fun f : F ↦ (trivializationAt F V x).symm x f)
      (e₂.symm_apply_apply (e₁.symm (u : Fin r₁ → 𝕜)))).trans
      (ofLinearEquivFiberEquiv_apply e₁ V x u).symm
end Change
end General

section Dual
variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {B : Type u} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {r : ℕ} (e : F ≃L[𝕜] (Fin r → 𝕜)) (V : B → Type z)
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- On overlaps, transitions of `fun y ↦ V y →L[𝕜] 𝕜` in `e.dualCoords` equal those of
`(ofLinearEquiv e V).dual`. -/
theorem coordChange_ofLinearEquiv_dualCoords {i j x : B}
    (hi : x ∈ (trivializationAt F V i).baseSet) (hj : x ∈ (trivializationAt F V j).baseSet) :
    (ofLinearEquiv e.dualCoords (fun y ↦ V y →L[𝕜] 𝕜)).core.coordChange i j x =
      (ofLinearEquiv e V).dual.core.coordChange i j x := by
  rw [coordChange_ofLinearEquiv, coordChange_dual, coordChange_ofLinearEquiv]
  refine (ContinuousLinearMap.eq_piTranspose_iff (ι := Fin r) (κ := Fin r) _ _).2 fun v w ↦ ?_
  simp only [ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.coe_coe]
  rw [e.sum_mul_dualCoords_apply, trivializationAt_dual_coordChangeL V hi hj,
    ContinuousLinearMap.comp_apply, e.dualCoords_symm_apply, ContinuousLinearEquiv.coe_coe]
/-- The chart domain of `(ofLinearEquiv e V).dual` at `i` is `(trivializationAt F V i).baseSet`. -/
theorem baseSet_ofLinearEquiv_dual (i : B) :
    (ofLinearEquiv e V).dual.core.baseSet i = (trivializationAt F V i).baseSet :=
  (baseSet_dual (ofLinearEquiv e V) i).trans (baseSet_ofLinearEquiv e V i)
/-- Chart domain of `ofLinearEquiv e.dualCoords (fun y ↦ V y →L[𝕜] 𝕜)` at `i`. -/
theorem baseSet_ofLinearEquiv_dualCoords (i : B) :
    (ofLinearEquiv e.dualCoords (fun y ↦ V y →L[𝕜] 𝕜)).core.baseSet i =
      (trivializationAt F V i).baseSet := by rw [baseSet_ofLinearEquiv]; simp
/-- Chart domains of `(ofLinearEquiv e V).dual` and `ofLinearEquiv e.dualCoords _` coincide. -/
theorem baseSet_ofLinearEquiv_dual_eq (i : B) :
    (ofLinearEquiv e V).dual.core.baseSet i =
      (ofLinearEquiv e.dualCoords (fun y ↦ V y →L[𝕜] 𝕜)).core.baseSet i :=
  (baseSet_ofLinearEquiv_dual e V i).trans (baseSet_ofLinearEquiv_dualCoords e V i).symm
/-- Identity on `Fin r → 𝕜` intertwines `(ofLinearEquiv e V).dual` and `e.dualCoords`. -/
theorem coordChange_comp_ofLinearEquiv_dualCoords {i j x : B}
    (hi : x ∈ (ofLinearEquiv e V).dual.core.baseSet i)
    (hj : x ∈ (ofLinearEquiv e V).dual.core.baseSet j) :
    ((ContinuousLinearEquiv.refl 𝕜 (Fin r → 𝕜)).toContinuousLinearMap.comp
        ((ofLinearEquiv e V).dual.core.coordChange i j x)) =
      ((ofLinearEquiv e.dualCoords (fun y ↦ V y →L[𝕜] 𝕜)).core.coordChange i j x).comp
        (ContinuousLinearEquiv.refl 𝕜 (Fin r → 𝕜)).toContinuousLinearMap := by
  rw [baseSet_ofLinearEquiv_dual] at hi hj
  exact ContinuousLinearMap.ext fun (w : Fin r → 𝕜) ↦
    congrFun (congrArg DFunLike.coe (coordChange_ofLinearEquiv_dualCoords e V hi hj).symm) w

/-- Canonical iso `(ofLinearEquiv e V).dual ≅ ofLinearEquiv e.dualCoords _` by identity on
fibres. -/
noncomputable def ofLinearEquivDualIso :
    (ofLinearEquiv e V).dual ≅ ofLinearEquiv e.dualCoords (fun y ↦ V y →L[𝕜] 𝕜) :=
  constIso (fun i ↦ (baseSet_ofLinearEquiv_dual_eq e V i).le)
    (ContinuousLinearEquiv.refl 𝕜 (Fin r → 𝕜))
    fun _ _ _ hi hj ↦ coordChange_comp_ofLinearEquiv_dualCoords e V hi hj
/-- Explicit characterization of `ofLinearEquivDualIso` as a constant identity isomorphism. -/
theorem ofLinearEquivDualIso_def :
    ofLinearEquivDualIso e V = constIso (fun i ↦ (baseSet_ofLinearEquiv_dual_eq e V i).le)
      (ContinuousLinearEquiv.refl 𝕜 (Fin r → 𝕜))
      fun _ _ _ hi hj ↦ coordChange_comp_ofLinearEquiv_dualCoords e V hi hj := (rfl)
@[simp] theorem fiberMap_ofLinearEquivDualIso_hom (x : B) :
    (ofLinearEquivDualIso e V).hom.fiberMap x = ContinuousLinearMap.id 𝕜 (Fin r → 𝕜) :=
  fiberMap_constIso_hom _ _ _ x
@[simp] theorem fiberMap_ofLinearEquivDualIso_inv (x : B) :
    (ofLinearEquivDualIso e V).inv.fiberMap x = ContinuousLinearMap.id 𝕜 (Fin r → 𝕜) :=
  fiberMap_constIso_inv _ _ _ x
/-- Under `ofLinearEquivFiberEquiv`, dual coordinates in `e.dualCoords` match `dualFiberEquiv`. -/
theorem ofLinearEquivFiberEquiv_dualCoords_apply (x : B) (w : Fin r → 𝕜) :
    ofLinearEquivFiberEquiv e.dualCoords (fun y ↦ V y →L[𝕜] 𝕜) x w =
      (dualFiberEquiv (ofLinearEquiv e V) x w).comp
        (ofLinearEquivFiberEquiv e V x).symm.toContinuousLinearMap := by
  rw [ofLinearEquivFiberEquiv_apply,
    trivializationAt_dual_symm_eq V (mem_baseSet_trivializationAt F V x)]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.dualCoords_symm_apply,
    Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _ (mem_baseSet_trivializationAt F V x),
    ContinuousLinearEquiv.coe_coe, ofLinearEquivFiberEquiv_symm_apply]
  exact (dualFiberEquiv_apply_apply (ofLinearEquiv e V) x w _).symm
end Dual
end TauCeti.FiniteRankBundleCore
