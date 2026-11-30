/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.ExteriorPower
public import TauCeti.Topology.VectorBundle.FiniteRank.LinearEquiv
public import TauCeti.Analysis.Normed.Module.Alternating.TopDegree
public import TauCeti.Topology.VectorBundle.ContinuousAlternatingMap
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Determinant line cores, dual determinants, and top-degree alternating forms

For `A : FiniteRankBundleCore 𝕜 B` of rank `r`, `A.det = ⋀^r A` has rank `1` and transitions
`(A.core.coordChange i j x).det`: `detScalarEquiv`, `detMap`/`detIso`, `dualDetIso`
(`A.dual.det ≅ A.det.dual`), and `dualDetTopFormTotalSpaceHomeomorph`.

## References
* D. Huybrechts, *Complex Geometry: An Introduction*, §2.2.
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, §3.
-/

public section

open Bundle CategoryTheory Set VectorBundleCore

namespace TauCeti.FiniteRankBundleCore

section General
variable {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]

/-- Canonical equivalence `(Fin A.det.rank → 𝕜) ≃L[𝕜] 𝕜` evaluating at index `0`. -/
noncomputable def detScalarEquiv (A : FiniteRankBundleCore 𝕜 B) : (Fin A.det.rank → 𝕜) ≃L[𝕜] 𝕜 :=
  (ContinuousLinearEquiv.piCongrLeft 𝕜 (fun _ ↦ 𝕜) (finCongr A.rank_det)).trans
    (ContinuousLinearEquiv.funUnique (Fin 1) 𝕜 𝕜)
@[simp] theorem detScalarEquiv_apply (A : FiniteRankBundleCore 𝕜 B) (v : Fin A.det.rank → 𝕜) :
    detScalarEquiv A v = v ⟨0, A.rank_det ▸ Nat.zero_lt_one⟩ := (rfl)
@[simp] theorem detScalarEquiv_symm_apply (A : FiniteRankBundleCore 𝕜 B) (c : 𝕜)
    (i : Fin A.det.rank) : (detScalarEquiv A).symm c i = c := (rfl)
/-- Under `detScalarEquiv`, transitions of `A.det` multiply by `(A.core.coordChange i j x).det`. -/
theorem detScalarEquiv_coordChange_det (A : FiniteRankBundleCore 𝕜 B) (i j x : B)
    (v : Fin A.det.rank → 𝕜) : detScalarEquiv A (A.det.core.coordChange i j x v) =
      (A.core.coordChange i j x).det * detScalarEquiv A v := by
  rw [coordChange_det]; simp [detScalarEquiv_apply]
/-- For `r = A.rank`, `A.det` is canonically isomorphic to `(exteriorPower 𝕜 B r).obj A`. -/
noncomputable def detExteriorPowerIso (A : FiniteRankBundleCore 𝕜 B) {r : ℕ} (hr : A.rank = r) :
    A.det ≅ (exteriorPower 𝕜 B r).obj A :=
  eqToIso ((det_def A).trans (congrArg (fun r ↦ (exteriorPower 𝕜 B r).obj A) hr))
@[simp] theorem detExteriorPowerIso_hom (A : FiniteRankBundleCore 𝕜 B) {r : ℕ} (hr : A.rank = r) :
    (detExteriorPowerIso A hr).hom = eqToHom ((det_def A).trans
      (congrArg (fun r ↦ (exteriorPower 𝕜 B r).obj A) hr)) := (rfl)
@[simp] theorem detExteriorPowerIso_inv (A : FiniteRankBundleCore 𝕜 B) {r : ℕ} (hr : A.rank = r) :
    (detExteriorPowerIso A hr).inv = eqToHom ((det_def A).trans
      (congrArg (fun r ↦ (exteriorPower 𝕜 B r).obj A) hr)).symm := (rfl)
/-- Bundle map `A.det ⟶ D.det` induced by `f : A ⟶ D` between cores of rank `r`. -/
noncomputable def detMap (r : ℕ) {A D : FiniteRankBundleCore 𝕜 B} (f : A ⟶ D) (hA : A.rank = r)
    (hD : D.rank = r) : A.det ⟶ D.det :=
  (detExteriorPowerIso A hA).hom ≫ (exteriorPower 𝕜 B r).map f ≫ (detExteriorPowerIso D hD).inv
theorem detMap_def (r : ℕ) {A D : FiniteRankBundleCore 𝕜 B} (f : A ⟶ D) (hA : A.rank = r)
    (hD : D.rank = r) : detMap r f hA hD = (detExteriorPowerIso A hA).hom ≫
      (exteriorPower 𝕜 B r).map f ≫ (detExteriorPowerIso D hD).inv := (rfl)
@[simp] theorem detMap_id (r : ℕ) (A : FiniteRankBundleCore 𝕜 B) (hA : A.rank = r) :
    detMap r (𝟙 A) hA hA = 𝟙 A.det := by simp [detMap]
@[simp ←] theorem detMap_comp (r : ℕ) {A D C : FiniteRankBundleCore 𝕜 B} (f : A ⟶ D)
    (g : D ⟶ C) (hA : A.rank = r) (hD : D.rank = r) (hC : C.rank = r) :
    detMap r (f ≫ g) hA hC = detMap r f hA hD ≫ detMap r g hD hC := by simp [detMap]
/-- Transport `f.fiberMap x` along `hA : A.rank = r` and `hD : D.rank = r` to `Fin r → 𝕜`. -/
noncomputable def normalizedFiberMap {r : ℕ} {A D : FiniteRankBundleCore 𝕜 B}
    (f : A ⟶ D) (hA : A.rank = r) (hD : D.rank = r) (x : B) : (Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜) :=
  (ContinuousLinearEquiv.piCongrLeft 𝕜 (fun _ ↦ 𝕜) (finCongr hD)).toContinuousLinearMap.comp
    ((f.fiberMap x).comp (ContinuousLinearEquiv.piCongrLeft 𝕜 (fun _ ↦ 𝕜)
      (finCongr hA)).symm.toContinuousLinearMap)
/-- Pointwise coordinate formula for `normalizedFiberMap f hA hD x`. -/
theorem normalizedFiberMap_apply {r : ℕ} {A D : FiniteRankBundleCore 𝕜 B}
    (f : A ⟶ D) (hA : A.rank = r) (hD : D.rank = r) (x : B) (v : Fin r → 𝕜) (i : Fin r) :
    normalizedFiberMap f hA hD x v i =
      f.fiberMap x (fun j ↦ v (Fin.cast hA j)) (Fin.cast hD.symm i) := by
  have hv : (ContinuousLinearEquiv.piCongrLeft 𝕜 (fun _ ↦ 𝕜) (finCongr hA)).symm v = fun j ↦ v
      (Fin.cast hA j) := funext fun j ↦ (ContinuousLinearEquiv.piCongrLeft_symm_apply 𝕜 _
    (finCongr hA) v j).trans (congrArg v (finCongr_apply hA j))
  rw [normalizedFiberMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.piCongrLeft_const_apply, hv, finCongr_symm, finCongr_apply]
private theorem of_rank_eq {r : ℕ}
    (motive : ∀ (A D : FiniteRankBundleCore 𝕜 B), A.rank = r → D.rank = r → Prop)
    (h : ∀ {cA cD : VectorBundleCore 𝕜 B (Fin r → 𝕜) B} (hcA : ∀ x, cA.indexAt x = x)
      (hcD : ∀ x, cD.indexAt x = x), motive ⟨r, cA, hcA⟩ ⟨r, cD, hcD⟩ rfl rfl)
    {A D : FiniteRankBundleCore 𝕜 B} (hA : A.rank = r) (hD : D.rank = r) : motive A D hA hD := by
  rcases A with ⟨nA, cA, hcA⟩; rcases D with ⟨nD, cD, hcD⟩
  dsimp only at hA hD; subst hA hD; exact h hcA hcD
/-- If `HEq (f.fiberMap x) T`, then `normalizedFiberMap f hA hD x = T`. -/
theorem normalizedFiberMap_eq_of_heq {r : ℕ} {A D : FiniteRankBundleCore 𝕜 B} (f : A ⟶ D)
    (hA : A.rank = r) (hD : D.rank = r) (x : B) (T : (Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜))
    (hf : HEq (f.fiberMap x) T) : normalizedFiberMap f hA hD x = T := by
  refine of_rank_eq (fun A D hA hD ↦ ∀ (f : A ⟶ D),
      HEq (f.fiberMap x) T → normalizedFiberMap f hA hD x = T) (fun _ _ f hf ↦ ?_) hA hD f hf
  cases eq_of_heq hf; ext v i; rw [normalizedFiberMap_apply]; simp only [Fin.cast_eq_self]
private def exteriorPowerTopScalar (A : FiniteRankBundleCore 𝕜 B) {r : ℕ} (hA : A.rank = r)
    (w : Fin ((exteriorPower 𝕜 B r).obj A).rank → 𝕜) : 𝕜 :=
  w ⟨0, by rw [rank_exteriorPower_obj, hA, Nat.choose_self]; exact Nat.zero_lt_one⟩
private theorem exteriorPowerTopScalar_detExteriorPowerIso_hom (A : FiniteRankBundleCore 𝕜 B)
    {r : ℕ} (hA : A.rank = r) (x : B) (u : Fin A.det.rank → 𝕜) : exteriorPowerTopScalar A hA
      ((detExteriorPowerIso A hA).hom.fiberMap x u) = detScalarEquiv A u := by
  rw [exteriorPowerTopScalar, detExteriorPowerIso_hom, fiberMap_eqToHom_apply, detScalarEquiv_apply]
  exact congrArg u (Fin.ext (Fin.val_cast _ _))
private theorem detScalarEquiv_detExteriorPowerIso_inv (D : FiniteRankBundleCore 𝕜 B) {r : ℕ}
    (hD : D.rank = r) (x : B) (w : Fin ((exteriorPower 𝕜 B r).obj D).rank → 𝕜) : detScalarEquiv D
      ((detExteriorPowerIso D hD).inv.fiberMap x w) = exteriorPowerTopScalar D hD w := by
  rw [detScalarEquiv_apply, detExteriorPowerIso_inv, fiberMap_eqToHom_apply, exteriorPowerTopScalar]
  exact congrArg w (Fin.ext (Fin.val_cast _ _))
private theorem fiberMap_exteriorPower_top_zero {r : ℕ} {A D : FiniteRankBundleCore 𝕜 B}
    (f : A ⟶ D) (hA : A.rank = r) (hD : D.rank = r) (x : B)
    (w : Fin ((exteriorPower 𝕜 B r).obj A).rank → 𝕜) : exteriorPowerTopScalar D hD
      (((exteriorPower 𝕜 B r).map f).fiberMap x w) = (normalizedFiberMap f hA hD x).det *
        exteriorPowerTopScalar A hA w := by
  refine of_rank_eq (fun A D hA hD ↦ ∀ (f : A ⟶ D) w, exteriorPowerTopScalar D hD
      (((exteriorPower 𝕜 B r).map f).fiberMap x w) = (normalizedFiberMap f hA hD x).det *
        exteriorPowerTopScalar A hA w) (fun _ _ f w ↦ ?_) hA hD f w
  simp [exteriorPowerTopScalar, fiberMap_exteriorPower_map,
    ContinuousLinearMap.exteriorPowerCoords_self,
    normalizedFiberMap_eq_of_heq f rfl rfl x _ HEq.rfl]
  -- `((exteriorPower 𝕜 B r).obj _).rank = r.choose r` definitionally (`rank_exteriorPower_obj`),
  -- preventing `smul_apply` from matching `w`'s type directly.
  rfl
/-- On scalar coordinates, `detMap r f hA hD` multiplies by `(normalizedFiberMap f hA hD x).det`. -/
theorem detScalarEquiv_fiberMap_detMap (r : ℕ) {A D : FiniteRankBundleCore 𝕜 B} (f : A ⟶ D)
    (hA : A.rank = r) (hD : D.rank = r) (x : B) (u : Fin A.det.rank → 𝕜) : detScalarEquiv D
      ((detMap r f hA hD).fiberMap x u) = (normalizedFiberMap f hA hD x).det * detScalarEquiv A u
    := by
  rw [detMap, fiberMap_comp, fiberMap_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, detScalarEquiv_detExteriorPowerIso_inv,
    fiberMap_exteriorPower_top_zero f hA hD x, exteriorPowerTopScalar_detExteriorPowerIso_hom]
/-- If `f.fiberMap x` acts in normalized coordinates as `T`, `detMap` multiplies by `T.det`. -/
theorem detScalarEquiv_fiberMap_detMap_of_apply (r : ℕ) {A D : FiniteRankBundleCore 𝕜 B}
    (f : A ⟶ D) (hA : A.rank = r) (hD : D.rank = r) (x : B) (T : (Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜))
    (hT : ∀ (v : Fin r → 𝕜) (i : Fin r), f.fiberMap x (fun j ↦ v (Fin.cast hA j))
      (Fin.cast hD.symm i) = T v i) (u : Fin A.det.rank → 𝕜) :
    detScalarEquiv D ((detMap r f hA hD).fiberMap x u) = T.det * detScalarEquiv A u := by
  rw [detScalarEquiv_fiberMap_detMap]; congr 2; ext v i
  exact (normalizedFiberMap_apply f hA hD x v i).trans (hT v i)
/-- If `f.fiberMap x` acts as the identity after normalization, `detMap` preserves scalars. -/
theorem detScalarEquiv_fiberMap_detMap_of_apply_id (r : ℕ) {A D : FiniteRankBundleCore 𝕜 B}
    (f : A ⟶ D) (hA : A.rank = r) (hD : D.rank = r) (x : B)
    (hf : ∀ (v : Fin r → 𝕜) (i : Fin r),
      f.fiberMap x (fun j ↦ v (Fin.cast hA j)) (Fin.cast hD.symm i) = v i)
    (u : Fin A.det.rank → 𝕜) :
    detScalarEquiv D ((detMap r f hA hD).fiberMap x u) = detScalarEquiv A u := by
  rw [detScalarEquiv_fiberMap_detMap_of_apply r f hA hD x (ContinuousLinearMap.id 𝕜 _) hf u,
    ContinuousLinearMap.det_id, one_mul]
/-- An isomorphism `e : A ≅ D` between cores of rank `r` induces `A.det ≅ D.det`. -/
noncomputable def detIso (r : ℕ) {A D : FiniteRankBundleCore 𝕜 B} (e : A ≅ D) (hA : A.rank = r)
    (hD : D.rank = r) : A.det ≅ D.det :=
  detExteriorPowerIso A hA ≪≫ (exteriorPower 𝕜 B r).mapIso e ≪≫ (detExteriorPowerIso D hD).symm
@[simp] theorem detIso_hom (r : ℕ) {A D : FiniteRankBundleCore 𝕜 B} (e : A ≅ D)
    (hA : A.rank = r) (hD : D.rank = r) : (detIso r e hA hD).hom = detMap r e.hom hA hD := (rfl)
@[simp] theorem detIso_inv (r : ℕ) {A D : FiniteRankBundleCore 𝕜 B} (e : A ≅ D)
    (hA : A.rank = r) (hD : D.rank = r) :
    (detIso r e hA hD).inv = detMap r e.inv hD hA := by simp [detIso, detMap, Category.assoc]
@[simp] theorem detIso_refl (r : ℕ) (A : FiniteRankBundleCore 𝕜 B) (hA : A.rank = r) :
    detIso r (Iso.refl A) hA hA = Iso.refl A.det := Iso.ext <| detMap_id r A hA
@[simp] theorem detIso_symm (r : ℕ) {A D : FiniteRankBundleCore 𝕜 B}
    (e : A ≅ D) (hA : A.rank = r) (hD : D.rank = r) :
    (detIso r e hA hD).symm = detIso r e.symm hD hA := Iso.ext <| detIso_inv r e hA hD
@[simp] theorem detIso_trans (r : ℕ) {A D C : FiniteRankBundleCore 𝕜 B}
    (e₁ : A ≅ D) (e₂ : D ≅ C) (hA : A.rank = r) (hD : D.rank = r) (hC : C.rank = r) :
    (detIso r e₁ hA hD).trans (detIso r e₂ hD hC) = detIso r (e₁.trans e₂) hA hC :=
  Iso.ext <| (detMap_comp r e₁.hom e₂.hom hA hD hC).symm

section OfLinearEquiv
variable {r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (e₁ e₂ : F ≃L[𝕜] (Fin r → 𝕜)) (V : B → Type*)
  [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
/-- `(detIso _ (ofLinearEquivChangeIso e₁ e₂ V) _ _).hom` scales by `(e₁.symm.trans e₂).det`. -/
theorem detScalarEquiv_fiberMap_ofLinearEquivChangeIso_hom (x : B)
    (u : Fin (ofLinearEquiv e₁ V).det.rank → 𝕜) :
    detScalarEquiv (ofLinearEquiv e₂ V)
        ((detIso r (ofLinearEquivChangeIso e₁ e₂ V)
          (rank_ofLinearEquiv e₁ V) (rank_ofLinearEquiv e₂ V)).hom.fiberMap x u) =
      (e₁.symm.trans e₂ : (Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜)).det *
        detScalarEquiv (ofLinearEquiv e₁ V) u := by
  rw [detIso_hom, detScalarEquiv_fiberMap_detMap]; congr 2
  exact normalizedFiberMap_eq_of_heq _ _ _ _ _
    (heq_of_eq (fiberMap_ofLinearEquivChangeIso_hom e₁ e₂ V x))
/-- `(detIso _ (ofLinearEquivChangeIso e₁ e₂ V) _ _).inv` scales by `(e₂.symm.trans e₁).det`. -/
theorem detScalarEquiv_fiberMap_ofLinearEquivChangeIso_inv (x : B)
    (u : Fin (ofLinearEquiv e₂ V).det.rank → 𝕜) :
    detScalarEquiv (ofLinearEquiv e₁ V)
        ((detIso r (ofLinearEquivChangeIso e₁ e₂ V)
          (rank_ofLinearEquiv e₁ V) (rank_ofLinearEquiv e₂ V)).inv.fiberMap x u) =
      (e₂.symm.trans e₁ : (Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜)).det *
        detScalarEquiv (ofLinearEquiv e₂ V) u := by
  rw [detIso_inv, detScalarEquiv_fiberMap_detMap]; congr 2
  exact normalizedFiberMap_eq_of_heq _ _ _ _ _
    (heq_of_eq (fiberMap_ofLinearEquivChangeIso_inv e₁ e₂ V x))
end OfLinearEquiv

section Pullback
variable {X : Type*} [TopologicalSpace X]
/-- Pulling back `detExteriorPowerIso` yields `detExteriorPowerIso` of the pullback core,
transported across `pullback_det`. -/
theorem pullbackMap_detExteriorPowerIso_hom (A : FiniteRankBundleCore 𝕜 B) {r : ℕ} (hr : A.rank = r)
    (f : C(X, B)) : pullbackMap (detExteriorPowerIso A hr).hom f =
      eqToHom (pullback_det A f) ≫ (detExteriorPowerIso (A.pullback f) hr).hom := by
  refine hom_ext fun x ↦ ContinuousLinearMap.ext fun v ↦ funext fun i ↦ ?_
  rw [fiberMap_pullbackMap, detExteriorPowerIso_hom, fiberMap_eqToHom_apply,
    detExteriorPowerIso_hom, eqToHom_trans]
  exact ((fiberMap_eqToHom_apply _ x v i).trans (congrArg v (Fin.ext (Fin.val_cast _ _)))).symm
/-- Pulling back `(detExteriorPowerIso A hr).inv` yields
`(detExteriorPowerIso (A.pullback f) hr).inv`, transported across `pullback_det`. -/
theorem pullbackMap_detExteriorPowerIso_inv (A : FiniteRankBundleCore 𝕜 B) {r : ℕ} (hr : A.rank = r)
    (f : C(X, B)) : pullbackMap (detExteriorPowerIso A hr).inv f =
      (detExteriorPowerIso (A.pullback f) hr).inv ≫ eqToHom (pullback_det A f).symm := by
  refine hom_ext fun x ↦ ContinuousLinearMap.ext fun v ↦ funext fun i ↦ ?_
  rw [fiberMap_pullbackMap, detExteriorPowerIso_inv, fiberMap_eqToHom_apply,
    detExteriorPowerIso_inv, eqToHom_trans]
  exact ((fiberMap_eqToHom_apply _ x v i).trans (congrArg v (Fin.ext (Fin.val_cast _ _)))).symm
/-- Pulling back commutes with `detMap` via `pullback_det`. -/
@[simp] theorem pullbackMap_detMap (r : ℕ) {A D : FiniteRankBundleCore 𝕜 B} (a : A ⟶ D)
    (hA : A.rank = r) (hD : D.rank = r) (f : C(X, B)) :
    pullbackMap (detMap r a hA hD) f = eqToHom (pullback_det A f) ≫
      detMap r (pullbackMap a f) hA hD ≫ eqToHom (pullback_det D f).symm := by
  rw [detMap_def, pullbackMap_comp, pullbackMap_comp, pullbackMap_detExteriorPowerIso_hom,
    pullbackMap_exteriorPower_map, pullbackMap_detExteriorPowerIso_inv, detMap_def]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm))
/-- Pulling back commutes with `detIso` on forward morphisms via `pullback_det`. -/
theorem pullbackMap_detIso_hom (r : ℕ) {A D : FiniteRankBundleCore 𝕜 B} (e : A ≅ D)
    (hA : A.rank = r) (hD : D.rank = r) (f : C(X, B)) :
    pullbackMap (detIso r e hA hD).hom f = eqToHom (pullback_det A f) ≫
      (detIso r ((pullbackFunctor f).mapIso e) hA hD).hom ≫ eqToHom (pullback_det D f).symm :=
  pullbackMap_detMap r e.hom hA hD f
/-- Pulling back commutes with `detIso` on inverse morphisms via `pullback_det`. -/
theorem pullbackMap_detIso_inv (r : ℕ) {A D : FiniteRankBundleCore 𝕜 B} (e : A ≅ D)
    (hA : A.rank = r) (hD : D.rank = r) (f : C(X, B)) :
    pullbackMap (detIso r e hA hD).inv f = eqToHom (pullback_det D f) ≫
      (detIso r ((pullbackFunctor f).mapIso e) hA hD).inv ≫ eqToHom (pullback_det A f).symm := by
  simp only [detIso_inv, Functor.mapIso_inv, pullbackMap_detMap]
/-- Pulling back commutes with `detIso` as an isomorphism via `pullback_det`. -/
theorem pullbackFunctor_mapIso_detIso (r : ℕ) {A D : FiniteRankBundleCore 𝕜 B} (e : A ≅ D)
    (hA : A.rank = r) (hD : D.rank = r) (f : C(X, B)) :
    (pullbackFunctor f).mapIso (detIso r e hA hD) = eqToIso (pullback_det A f) ≪≫
      detIso r ((pullbackFunctor f).mapIso e) hA hD ≪≫ (eqToIso (pullback_det D f)).symm :=
  Iso.ext (pullbackMap_detIso_hom r e hA hD f)
end Pullback
end General

/-! ### Dual determinants and top-degree alternating forms -/
section Dual
variable {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [TopologicalSpace B]
/-- Transitions of `(A.dual).det` scale by `(A.core.coordChange j i x).det`. -/
theorem coordChange_dual_det (A : FiniteRankBundleCore 𝕜 B) (i j x : B) :
    A.dual.det.core.coordChange i j x =
      (A.core.coordChange j i x).det • ContinuousLinearMap.id 𝕜 (Fin A.dual.det.rank → 𝕜) := by
  rw [coordChange_det, coordChange_dual]
  exact congrArg (· • ContinuousLinearMap.id 𝕜 _) (ContinuousLinearMap.det_piTranspose _)
/-- Transitions of `(A.det).dual` scale by `(A.core.coordChange j i x).det`. -/
theorem coordChange_det_dual (A : FiniteRankBundleCore 𝕜 B) (i j x : B) :
    A.det.dual.core.coordChange i j x =
      (A.core.coordChange j i x).det • ContinuousLinearMap.id 𝕜 (Fin A.det.dual.rank → 𝕜) := by
  rw [coordChange_dual, coordChange_det, ContinuousLinearMap.piTranspose_smul,
    ContinuousLinearMap.piTranspose_id]; rfl -- `A.det.dual.rank = A.det.rank` definitionally.
/-- Scalar coordinates intertwine the transitions of `A.dual.det` and `A.det.dual`. -/
theorem coordChange_comp_dualDet (A : FiniteRankBundleCore 𝕜 B) (i j x : B) :
    (((detScalarEquiv A.dual).trans (detScalarEquiv A).symm :
        (Fin A.dual.det.rank → 𝕜) ≃L[𝕜] (Fin A.det.dual.rank → 𝕜)).toContinuousLinearMap.comp
        (A.dual.det.core.coordChange i j x)) =
      (A.det.dual.core.coordChange i j x).comp
        (((detScalarEquiv A.dual).trans (detScalarEquiv A).symm :
          (Fin A.dual.det.rank → 𝕜) ≃L[𝕜] (Fin A.det.dual.rank → 𝕜)).toContinuousLinearMap) := by
  ext u : 1; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    coordChange_dual_det, coordChange_det_dual]
  simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, map_smul]
/-- The chart domains of `A.dual.det` and `A.det.dual` coincide. -/
theorem baseSet_dual_det_eq (A : FiniteRankBundleCore 𝕜 B) (i : B) :
    A.dual.det.core.baseSet i = A.det.dual.core.baseSet i := (baseSet_det A.dual i).trans
  ((baseSet_dual A i).trans ((baseSet_det A i).symm.trans (baseSet_dual A.det i).symm))
/-- Canonical isomorphism `A.dual.det ≅ A.det.dual` preserving scalar coordinates. -/
noncomputable def dualDetIso (A : FiniteRankBundleCore 𝕜 B) : A.dual.det ≅ A.det.dual :=
  constIso (fun i ↦ (baseSet_dual_det_eq A i).le)
    ((detScalarEquiv A.dual).trans (detScalarEquiv A).symm)
    fun i j x _ _ ↦ coordChange_comp_dualDet A i j x
/-- Definitional presentation of `dualDetIso` as a constant-equivalence isomorphism. -/
theorem dualDetIso_def (A : FiniteRankBundleCore 𝕜 B) : dualDetIso A =
    constIso (D := A.det.dual) (fun i ↦ (baseSet_dual_det_eq A i).le)
      ((detScalarEquiv A.dual).trans (detScalarEquiv A).symm)
      fun i j x _ _ ↦ coordChange_comp_dualDet A i j x := (rfl)
/-- The forward map of `dualDetIso` preserves scalar coordinates. -/
theorem detScalarEquiv_fiberMap_dualDetIso_hom (A : FiniteRankBundleCore 𝕜 B) (x : B)
    (u : Fin A.dual.det.rank → 𝕜) :
    detScalarEquiv A ((dualDetIso A).hom.fiberMap x u) = detScalarEquiv A.dual u := by
  rw [dualDetIso_def, fiberMap_constIso_hom]; exact ((detScalarEquiv A).apply_symm_apply _ : _)
/-- The inverse map of `dualDetIso` preserves scalar coordinates. -/
theorem detScalarEquiv_fiberMap_dualDetIso_inv (A : FiniteRankBundleCore 𝕜 B) (x : B)
    (u : Fin A.det.dual.rank → 𝕜) :
    detScalarEquiv A.dual ((dualDetIso A).inv.fiberMap x u) = detScalarEquiv A u := by
  rw [dualDetIso_def, fiberMap_constIso_inv]; exact ((detScalarEquiv A.dual).apply_symm_apply _ : _)
omit [CompleteSpace 𝕜] in
private theorem sum_det_rank_eq (A : FiniteRankBundleCore 𝕜 B) (f g : Fin A.det.rank → 𝕜) :
    ∑ i, f i * g i = detScalarEquiv A f * detScalarEquiv A g := by
  let i₀ : Fin A.det.rank := ⟨0, A.rank_det ▸ Nat.zero_lt_one⟩
  rw [Fintype.sum_eq_single i₀ fun i hi ↦
    (hi (Fin.eq_of_val_eq (Nat.lt_one_iff.mp (A.rank_det ▸ i.isLt)))).elim]
  simp only [detScalarEquiv_apply, i₀]
private theorem detScalarEquiv_piTranspose {A D : FiniteRankBundleCore 𝕜 B}
    (T : (Fin A.det.rank → 𝕜) →L[𝕜] (Fin D.det.rank → 𝕜)) (w : Fin D.det.rank → 𝕜) :
    detScalarEquiv A (T.piTranspose w) =
      detScalarEquiv D (T ((detScalarEquiv A).symm 1)) * detScalarEquiv D w := by
  have hsum := ContinuousLinearMap.sum_mul_piTranspose T ((detScalarEquiv A).symm 1) w
  rwa [sum_det_rank_eq A, sum_det_rank_eq D, ContinuousLinearEquiv.apply_symm_apply,
    one_mul] at hsum
/-- Normalizing `dualMap f` yields the transpose of the normalized fibre map of `f`. -/
theorem normalizedFiberMap_dualMap {r : ℕ} {A D : FiniteRankBundleCore 𝕜 B} (f : A ⟶ D)
    (hA : A.rank = r) (hD : D.rank = r) (x : B) :
    normalizedFiberMap (dualMap f) ((rank_dual D).trans hD) ((rank_dual A).trans hA) x =
      (normalizedFiberMap f hA hD x).piTranspose := by
  refine of_rank_eq (fun A D hA hD ↦ ∀ (f : A ⟶ D),
      normalizedFiberMap (dualMap f) ((rank_dual D).trans hD) ((rank_dual A).trans hA) x =
        (normalizedFiberMap f hA hD x).piTranspose) (fun _ _ f ↦ ?_) hA hD f
  rw [normalizedFiberMap_eq_of_heq f rfl rfl x _ HEq.rfl]
  exact normalizedFiberMap_eq_of_heq (dualMap f) _ _ x _ (heq_of_eq (fiberMap_dualMap f x))
/-- `dualDetIso` is natural with respect to `detMap` and `dualMap`. -/
@[reassoc] theorem dualDetIso_hom_naturality {r : ℕ} {A D : FiniteRankBundleCore 𝕜 B}
    (f : A ⟶ D) (hA : A.rank = r) (hD : D.rank = r) :
    detMap r (dualMap f) ((rank_dual D).trans hD) ((rank_dual A).trans hA) ≫ (dualDetIso A).hom =
      (dualDetIso D).hom ≫ dualMap (detMap r f hA hD) := by
  refine hom_ext fun x ↦ ContinuousLinearMap.ext fun u ↦ (detScalarEquiv A).injective ?_
  have hpi : detScalarEquiv A ((dualMap (detMap r f hA hD)).fiberMap x ((dualDetIso D).hom.fiberMap
      x u)) = detScalarEquiv D ((detMap r f hA hD).fiberMap x ((detScalarEquiv A).symm 1)) *
      detScalarEquiv D.dual u := by
    rw [fiberMap_dualMap]; exact (detScalarEquiv_piTranspose _ _).trans
      (congrArg (_ * ·) (detScalarEquiv_fiberMap_dualDetIso_hom D x u))
  rw [fiberMap_comp, ContinuousLinearMap.comp_apply, detScalarEquiv_fiberMap_dualDetIso_hom,
    detScalarEquiv_fiberMap_detMap, fiberMap_comp, ContinuousLinearMap.comp_apply]
  refine (congrArg (· * detScalarEquiv D.dual u) ?_).trans hpi.symm
  rw [detScalarEquiv_fiberMap_detMap, ContinuousLinearEquiv.apply_symm_apply, mul_one,
    normalizedFiberMap_dualMap, ContinuousLinearMap.det_piTranspose]
/-- Naturality of `(dualDetIso _).inv` with respect to `dualMap` and `detMap`. -/
@[reassoc] theorem dualDetIso_inv_naturality {r : ℕ} {A D : FiniteRankBundleCore 𝕜 B}
    (f : A ⟶ D) (hA : A.rank = r) (hD : D.rank = r) :
    dualMap (detMap r f hA hD) ≫ (dualDetIso A).inv = (dualDetIso D).inv ≫
      detMap r (dualMap f) ((rank_dual D).trans hD) ((rank_dual A).trans hA) := by
  rw [Iso.comp_inv_eq, Category.assoc, dualDetIso_hom_naturality, Iso.inv_hom_id_assoc]
/-- Pulling back commutes with `dualDetIso` on forward morphisms via `pullback_det`. -/
@[simp] theorem pullbackMap_dualDetIso_hom {X : Type*} [TopologicalSpace X]
    (A : FiniteRankBundleCore 𝕜 B) (f : C(X, B)) :
    pullbackMap (dualDetIso A).hom f = eqToHom (pullback_det A.dual f) ≫
      (dualDetIso (A.pullback f)).hom ≫ eqToHom (congrArg dual (pullback_det A f)).symm := by
  refine hom_ext fun x ↦ ContinuousLinearMap.ext fun u ↦ (detScalarEquiv A).injective ?_
  let e₁ := eqToHom (pullback_det A.dual f); let m := (dualDetIso (A.pullback f)).hom
  let e₂ := eqToHom (congrArg dual (pullback_det A f)).symm
  have hL : detScalarEquiv A ((pullbackMap (dualDetIso A).hom f).fiberMap x u) =
      detScalarEquiv A.dual u :=
    (congrArg (fun (T : (Fin A.dual.det.rank → 𝕜) →L[𝕜] (Fin A.det.dual.rank → 𝕜)) ↦
        detScalarEquiv A (T u)) (fiberMap_pullbackMap (dualDetIso A).hom f x)).trans
      (detScalarEquiv_fiberMap_dualDetIso_hom A (f x) u)
  have hR : detScalarEquiv A ((e₁ ≫ m ≫ e₂).fiberMap x u) = detScalarEquiv A.dual u :=
    (congrArg (detScalarEquiv A) ((DFunLike.congr_fun (fiberMap_comp e₁ (m ≫ e₂) x) u).trans
      (DFunLike.congr_fun (fiberMap_comp m e₂ x) (e₁.fiberMap x u)))).trans
      ((fiberMap_eqToHom_apply _ x (m.fiberMap x (e₁.fiberMap x u)) _).trans
        ((congrArg (m.fiberMap x (e₁.fiberMap x u)) (Fin.ext rfl)).trans
          ((detScalarEquiv_fiberMap_dualDetIso_hom (A.pullback f) x _).trans
            ((fiberMap_eqToHom_apply _ x u _).trans (congrArg u (Fin.ext rfl))))))
  exact hL.trans hR.symm
/-- Pulling back commutes with `dualDetIso` as an isomorphism via `pullback_det`. -/
theorem pullbackFunctor_mapIso_dualDetIso {X : Type*} [TopologicalSpace X]
    (A : FiniteRankBundleCore 𝕜 B) (f : C(X, B)) :
    (pullbackFunctor f).mapIso (dualDetIso A) = eqToIso (pullback_det A.dual f) ≪≫
      dualDetIso (A.pullback f) ≪≫ (eqToIso (congrArg dual (pullback_det A f))).symm :=
  Iso.ext (pullbackMap_dualDetIso_hom A f)
/-- Pulling back commutes with `dualDetIso` on inverse morphisms via `pullback_det`. -/
@[simp] theorem pullbackMap_dualDetIso_inv {X : Type*} [TopologicalSpace X]
    (A : FiniteRankBundleCore 𝕜 B) (f : C(X, B)) :
    pullbackMap (dualDetIso A).inv f =
      eqToHom (congrArg dual (pullback_det A f)) ≫ (dualDetIso (A.pullback f)).inv ≫
        (eqToHom (pullback_det A.dual f).symm : (A.dual.pullback f).det ⟶ _) :=
  (congrArg Iso.inv (pullbackFunctor_mapIso_dualDetIso A f)).trans (Category.assoc _ _ _)
/-- Each fibre of `A.dual.det` is identified with top-degree alternating forms on
`A.core.Fiber x`. -/
noncomputable def dualDetTopFormFiberEquiv (A : FiniteRankBundleCore 𝕜 B) (x : B) :
    A.dual.det.core.Fiber x ≃L[𝕜] (A.core.Fiber x [⋀^Fin A.rank]→L[𝕜] 𝕜) :=
  (detScalarEquiv A.dual).trans (Pi.basisFun 𝕜 (Fin A.rank)).topFormEquiv.symm
@[simp] theorem dualDetTopFormFiberEquiv_apply (A : FiniteRankBundleCore 𝕜 B) (x : B)
    (u : Fin A.dual.det.rank → 𝕜) (v : Fin A.rank → A.core.Fiber x) : dualDetTopFormFiberEquiv
      A x u v = detScalarEquiv A.dual u * (Pi.basisFun 𝕜 (Fin A.rank)).det v :=
  (Pi.basisFun 𝕜 (Fin A.rank)).topFormEquiv_symm_apply (detScalarEquiv A.dual u) v
@[simp] theorem dualDetTopFormFiberEquiv_symm_apply (A : FiniteRankBundleCore 𝕜 B) (x : B)
    (ω : A.core.Fiber x [⋀^Fin A.rank]→L[𝕜] 𝕜) : (dualDetTopFormFiberEquiv A x).symm ω =
      (detScalarEquiv A.dual).symm (ω (Pi.basisFun 𝕜 (Fin A.rank))) := by
  apply (dualDetTopFormFiberEquiv A x).injective; rw [ContinuousLinearEquiv.apply_symm_apply]; ext v
  rw [dualDetTopFormFiberEquiv_apply, ContinuousLinearEquiv.apply_symm_apply, mul_comm]
  exact ω.apply_eq_det_mul (Pi.basisFun 𝕜 (Fin A.rank)) v
/-- Over `A`'s chart at `a`, `dualDetTopFormFiberEquiv A x u` matches `detScalarEquiv A.dual` of
`localTriv a`. -/
theorem dualDetTopFormFiberEquiv_inCoordinates (A : FiniteRankBundleCore 𝕜 B) (a x : B)
    (hx : x ∈ A.core.baseSet a) (u : Fin A.dual.det.rank → 𝕜) :
    (trivializationAt ((Fin A.rank → 𝕜) [⋀^Fin A.rank]→L[𝕜] 𝕜)
      (fun y ↦ A.core.Fiber y [⋀^Fin A.rank]→L[𝕜] 𝕜) a ⟨x, dualDetTopFormFiberEquiv A x u⟩).2 =
      (Pi.basisFun 𝕜 (Fin A.rank)).topFormEquiv.symm
        (detScalarEquiv A.dual ((A.dual.det.core.localTriv a ⟨x, u⟩).2)) := by
  apply (Pi.basisFun 𝕜 (Fin A.rank)).topFormEquiv.injective
  rw [ContinuousLinearEquiv.apply_symm_apply,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd,
    A.core.trivializationAt_symmL (by rwa [A.trivializationAt_core]), A.indexAt_eq, A.indexAt_eq,
    Module.Basis.topFormEquiv_apply]
  let ω₀ := (Pi.basisFun 𝕜 (Fin A.rank)).topFormEquiv.symm (detScalarEquiv A.dual u)
  refine (ω₀.compContinuousLinearMap_apply_basis (Pi.basisFun 𝕜 (Fin A.rank))
    (A.core.coordChange a x x)).trans ?_
  have hu : ω₀ (Pi.basisFun 𝕜 (Fin A.rank)) = detScalarEquiv A.dual u :=
    ((Pi.basisFun 𝕜 (Fin A.rank)).topFormEquiv_apply ω₀).symm.trans
      ((Pi.basisFun 𝕜 (Fin A.rank)).topFormEquiv.apply_symm_apply _)
  rw [hu, VectorBundleCore.localTriv_apply]; dsimp only
  rw [A.dual.det.indexAt_eq, detScalarEquiv_coordChange_det, coordChange_dual]
  exact congrArg (· * detScalarEquiv A.dual u) (ContinuousLinearMap.det_piTranspose _).symm
/-- Reading `A.dual.det` vectors as top-degree alternating forms is continuous on total spaces. -/
theorem continuous_dualDetTopFormFiberEquiv (A : FiniteRankBundleCore 𝕜 B) :
    Continuous fun p : A.dual.det.core.TotalSpace ↦
      TotalSpace.mk' ((Fin A.rank → 𝕜) [⋀^Fin A.rank]→L[𝕜] 𝕜)
        (E := fun x ↦ A.core.Fiber x [⋀^Fin A.rank]→L[𝕜] 𝕜) p.proj
        (dualDetTopFormFiberEquiv A p.proj p.snd) :=
  continuous_of_localTriv_snd A.dual.det _ (fun _ ↦ rfl)
    ((detScalarEquiv A.dual).trans
      (Pi.basisFun 𝕜 (Fin A.rank)).topFormEquiv.symm).toContinuousLinearMap
    fun b ⟨x, u⟩ hx ↦ dualDetTopFormFiberEquiv_inCoordinates A b x
      (by simpa only [baseSet_det, baseSet_dual] using hx) u
/-- Total-space homeomorphism from `A.dual.det` to top-degree continuous alternating forms on
`A.core.Fiber`. -/
noncomputable def dualDetTopFormTotalSpaceHomeomorph (A : FiniteRankBundleCore 𝕜 B) :
    A.dual.det.core.TotalSpace ≃ₜ TotalSpace ((Fin A.rank → 𝕜) [⋀^Fin A.rank]→L[𝕜] 𝕜)
        (fun x ↦ A.core.Fiber x [⋀^Fin A.rank]→L[𝕜] 𝕜) :=
  bundleHomeomorph (dualDetTopFormFiberEquiv A) (continuous_dualDetTopFormFiberEquiv A)
@[simp] theorem dualDetTopFormTotalSpaceHomeomorph_apply (A : FiniteRankBundleCore 𝕜 B)
    (p : A.dual.det.core.TotalSpace) : dualDetTopFormTotalSpaceHomeomorph A p =
      ⟨p.proj, dualDetTopFormFiberEquiv A p.proj p.snd⟩ := bundleHomeomorph_apply _ _ p
@[simp] theorem dualDetTopFormTotalSpaceHomeomorph_symm_apply (A : FiniteRankBundleCore 𝕜 B)
    (p : TotalSpace ((Fin A.rank → 𝕜) [⋀^Fin A.rank]→L[𝕜] 𝕜)
      (fun x ↦ A.core.Fiber x [⋀^Fin A.rank]→L[𝕜] 𝕜)) :
    (dualDetTopFormTotalSpaceHomeomorph A).symm p =
      ⟨p.proj, (dualDetTopFormFiberEquiv A p.proj).symm p.snd⟩ := bundleHomeomorph_symm_apply _ _ p
end Dual
end TauCeti.FiniteRankBundleCore
