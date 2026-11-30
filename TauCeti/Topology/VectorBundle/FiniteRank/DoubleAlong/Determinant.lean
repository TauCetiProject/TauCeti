/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.DoubleAlong
public import TauCeti.Topology.VectorBundle.FiniteRank.ExteriorPower
import TauCeti.Analysis.Normed.Operator.ExteriorPowerCoords.Conjugate

/-!
# Exterior powers and determinants of doubled bundle cores

For a complex core real along the seam, taking exterior powers commutes with doubling. The
comparison is the identity in the original coordinates on both sheets and is natural for
maps preserving the real seam data. In top degree this identifies the actual determinant
line with the original determinant line on the first sheet and its conjugate on the second.
The common global comparison fixes how these identifications agree at the seam.
-/

public section

open CategoryTheory ContinuousLinearMap Set WithConv

namespace TauCeti.FiniteRankBundleCore

variable {X : Type*} [TopologicalSpace X] {A : Set X}

private theorem exteriorPowerCoords_conjExtend {m n : ℕ} (k : ℕ)
    (g : X → (Fin m → ℂ) →L[ℂ] (Fin n → ℂ)) (y : DoubleAlong A) :
    (DoubleAlong.conjExtend A g y).exteriorPowerCoords k =
      DoubleAlong.conjExtend A (fun x ↦ (g x).exteriorPowerCoords k) y := by
  by_cases h : y ∈ range (DoubleAlong.inl A)
  · rw [DoubleAlong.conjExtend_of_mem A g h, DoubleAlong.conjExtend_of_mem A _ h]
  · rw [DoubleAlong.conjExtend_of_notMem A g h, DoubleAlong.conjExtend_of_notMem A _ h]
    exact exteriorPowerCoords_intrinsicStar k _

/-- Exterior powers preserve real transition maps along the gluing locus. -/
theorem IsRealAlong.exteriorPower {C : FiniteRankBundleCore ℂ X} (hC : C.IsRealAlong A) (k : ℕ) :
    ((exteriorPower ℂ X k).obj C).IsRealAlong A := by
  rw [isRealAlong_iff_coordChange_star]
  intro i j x hx hi hj
  simp only [coordChange_exteriorPower_obj]
  apply (ContinuousLinearMap.IntrinsicStar.isSelfAdjoint_iff_map_star _).1
  exact isSelfAdjoint_exteriorPowerCoords k
    ((ContinuousLinearMap.IntrinsicStar.isSelfAdjoint_iff_map_star _).2
      (hC.coordChange_star hx hi hj))

/-- The determinant line of a real-along-seam core is real along the same seam. -/
theorem IsRealAlong.det {C : FiniteRankBundleCore ℂ X} (hC : C.IsRealAlong A) :
    C.det.IsRealAlong A := by
  rw [det_def]
  exact hC.exteriorPower C.rank

private theorem exteriorPowerCoords_doubleAlongCoordChange (C : FiniteRankBundleCore ℂ X)
    (k : ℕ) (i j y : DoubleAlong A) :
    (doubleAlongCoordChange C A i j y).exteriorPowerCoords k =
      doubleAlongCoordChange ((exteriorPower ℂ X k).obj C) A i j y := by
  rw [doubleAlongCoordChange, doubleAlongCoordChange]
  rw [show ((exteriorPower ℂ X k).obj C).core.coordChange
      (DoubleAlong.fold A i) (DoubleAlong.fold A j) =
      (fun x ↦ exteriorPowerCoords k
        (C.core.coordChange (DoubleAlong.fold A i) (DoubleAlong.fold A j) x)) from
      funext fun x ↦ coordChange_exteriorPower_obj k C _ _ x]
  exact exteriorPowerCoords_conjExtend k _ y

/-- The exterior power of the doubled core is the double of the exterior power. The fibrewise
comparison is the identity in the same compound coordinates over the entire double. -/
noncomputable def exteriorPowerDoubleAlongIso (C : FiniteRankBundleCore ℂ X)
    (hC : C.IsRealAlong A) (k : ℕ) :
    (exteriorPower ℂ (DoubleAlong A) k).obj (C.doubleAlong hC) ≅
      ((exteriorPower ℂ X k).obj C).doubleAlong (hC.exteriorPower k) :=
  constIso (fun z ↦ Eq.subset <| by
      simp only [VectorBundleCore.baseSet_at, localTriv_baseSet_exteriorPower_obj,
        localTriv_baseSet_doubleAlong])
    (ContinuousLinearEquiv.refl ℂ (Fin (C.rank.choose k) → ℂ)) fun i j y _ _ ↦ by
      simp only [coordChange_exteriorPower_obj, coordChange_doubleAlong]
      -- Both compound coordinate spaces are indexed by the same finite set, and the
      -- continuous linear map underlying the chosen linear equivalence is the identity.
      exact (id_comp _).trans
        ((exteriorPowerCoords_doubleAlongCoordChange C k i j y).trans (comp_id _).symm)

/-- The forward exterior-power comparison is the identity in compound coordinates. -/
@[simp]
theorem fiberMap_exteriorPowerDoubleAlongIso_hom (C : FiniteRankBundleCore ℂ X)
    (hC : C.IsRealAlong A) (k : ℕ) (y : DoubleAlong A) :
    (exteriorPowerDoubleAlongIso C hC k).hom.fiberMap y =
      ContinuousLinearMap.id ℂ (Fin (C.rank.choose k) → ℂ) := by
  rw [exteriorPowerDoubleAlongIso]
  exact fiberMap_constIso_hom _ _ _ y

/-- The inverse exterior-power comparison is the identity in compound coordinates. -/
@[simp]
theorem fiberMap_exteriorPowerDoubleAlongIso_inv (C : FiniteRankBundleCore ℂ X)
    (hC : C.IsRealAlong A) (k : ℕ) (y : DoubleAlong A) :
    (exteriorPowerDoubleAlongIso C hC k).inv.fiberMap y =
      ContinuousLinearMap.id ℂ (Fin (C.rank.choose k) → ℂ) := by
  rw [exteriorPowerDoubleAlongIso]
  exact fiberMap_constIso_inv _ _ _ y

/-- The forward exterior-power comparison does not change compound coordinates. -/
@[simp]
theorem fiberMap_exteriorPowerDoubleAlongIso_hom_apply (C : FiniteRankBundleCore ℂ X)
    (hC : C.IsRealAlong A) (k : ℕ) (y : DoubleAlong A)
    (v : Fin ((exteriorPower ℂ (DoubleAlong A) k).obj (C.doubleAlong hC)).rank → ℂ) :
    (exteriorPowerDoubleAlongIso C hC k).hom.fiberMap y v = v := by
  rw [fiberMap_exteriorPowerDoubleAlongIso_hom]
  rfl

/-- The inverse exterior-power comparison does not change compound coordinates. -/
@[simp]
theorem fiberMap_exteriorPowerDoubleAlongIso_inv_apply (C : FiniteRankBundleCore ℂ X)
    (hC : C.IsRealAlong A) (k : ℕ) (y : DoubleAlong A)
    (v : Fin (((exteriorPower ℂ X k).obj C).doubleAlong (hC.exteriorPower k)).rank → ℂ) :
    (exteriorPowerDoubleAlongIso C hC k).inv.fiberMap y v = v := by
  rw [fiberMap_exteriorPowerDoubleAlongIso_inv]
  rfl

/-- Exterior powers of real-along-seam maps still commute with the seam conjugation. -/
theorem fiberMap_exteriorPower_map_star {C C' : FiniteRankBundleCore ℂ X} (f : C ⟶ C')
    (h : ∀ x ∈ A, ∀ v, f.fiberMap x (star v) = star (f.fiberMap x v)) (k : ℕ) :
    ∀ x ∈ A, ∀ v, ((exteriorPower ℂ X k).map f).fiberMap x (star v) =
      star (((exteriorPower ℂ X k).map f).fiberMap x v) := by
  intro x hx
  rw [← ContinuousLinearMap.IntrinsicStar.isSelfAdjoint_iff_map_star, fiberMap_exteriorPower_map]
  exact isSelfAdjoint_exteriorPowerCoords k
    ((ContinuousLinearMap.IntrinsicStar.isSelfAdjoint_iff_map_star _).2 (h x hx))

/-- The comparison intertwines the exterior power of a doubled map with the double of its
exterior power. When `k` is the rank of both cores, this is the top-degree square for
maps that commute with conjugation along the gluing locus. -/
@[reassoc]
theorem exteriorPowerDoubleAlongIso_hom_naturality {C C' : FiniteRankBundleCore ℂ X}
    (hC : C.IsRealAlong A) (hC' : C'.IsRealAlong A) (f : C ⟶ C')
    (h : ∀ x ∈ A, ∀ v, f.fiberMap x (star v) = star (f.fiberMap x v)) (k : ℕ) :
    (exteriorPower ℂ (DoubleAlong A) k).map (doubleAlongMap hC hC' f h) ≫
        (exteriorPowerDoubleAlongIso C' hC' k).hom =
      (exteriorPowerDoubleAlongIso C hC k).hom ≫
        doubleAlongMap (hC.exteriorPower k) (hC'.exteriorPower k)
          ((exteriorPower ℂ X k).map f) (fiberMap_exteriorPower_map_star f h k) := by
  apply hom_ext
  intro y
  simp only [fiberMap_comp, fiberMap_exteriorPowerDoubleAlongIso_hom,
    fiberMap_exteriorPower_map, fiberMap_doubleAlongMap]
  have hf : (((exteriorPower ℂ X k).map f).fiberMap :
      X → (Fin (C.rank.choose k) → ℂ) →L[ℂ] (Fin (C'.rank.choose k) → ℂ)) =
      fun x ↦ (f.fiberMap x).exteriorPowerCoords k :=
    funext (fiberMap_exteriorPower_map k f)
  rw [hf]
  exact (id_comp _).trans
    ((exteriorPowerCoords_conjExtend k f.fiberMap y).trans (comp_id _).symm)

private theorem det_doubleAlong_eq_topExterior (C : FiniteRankBundleCore ℂ X)
    (hC : C.IsRealAlong A) :
    (C.doubleAlong hC).det = (exteriorPower ℂ (DoubleAlong A) C.rank).obj (C.doubleAlong hC) := by
  rw [det_def, rank_doubleAlong]

private theorem doubleAlong_topExterior_eq_det (C : FiniteRankBundleCore ℂ X)
    (hC : C.IsRealAlong A) :
    ((exteriorPower ℂ X C.rank).obj C).doubleAlong (hC.exteriorPower C.rank) =
      C.det.doubleAlong hC.det := by
  have h : (⟨_, hC.exteriorPower C.rank⟩ : {D : FiniteRankBundleCore ℂ X // D.IsRealAlong A}) =
      ⟨C.det, hC.det⟩ := Subtype.ext (det_def C).symm
  exact congrArg (fun D ↦ D.val.doubleAlong D.property) h

/-- The determinant line of the double is canonically the double of the determinant line.
The endpoint identifications reindex the same top exterior coordinates. -/
noncomputable def detDoubleAlongIso (C : FiniteRankBundleCore ℂ X) (hC : C.IsRealAlong A) :
    (C.doubleAlong hC).det ≅ C.det.doubleAlong hC.det :=
  eqToIso (det_doubleAlong_eq_topExterior C hC) ≪≫ exteriorPowerDoubleAlongIso C hC C.rank ≪≫
    eqToIso (doubleAlong_topExterior_eq_det C hC)

/-- At a determinant coordinate, the forward comparison reads the corresponding input
coordinate after the rank identification. -/
@[simp]
theorem fiberMap_detDoubleAlongIso_hom_apply (C : FiniteRankBundleCore ℂ X)
    (hC : C.IsRealAlong A) (y : DoubleAlong A) (v : Fin (C.doubleAlong hC).det.rank → ℂ)
    (i : Fin (C.det.doubleAlong hC.det).rank) :
    (detDoubleAlongIso C hC).hom.fiberMap y v i = v (Fin.cast (by simp) i) := by
  simp only [detDoubleAlongIso, Iso.trans_hom, eqToIso, fiberMap_comp,
    ContinuousLinearMap.comp_apply, fiberMap_eqToHom_apply]
  -- In compound coordinates the comparison is the identity. The endpoint casts
  -- preserve the underlying Fin value even though the rank expressions differ.
  rw [fiberMap_exteriorPowerDoubleAlongIso_hom_apply]
  exact (fiberMap_eqToHom_apply _ y v _).trans (congrArg v (Fin.ext rfl))

/-- At a determinant coordinate, the inverse comparison reads the corresponding input
coordinate after the rank identification. -/
@[simp]
theorem fiberMap_detDoubleAlongIso_inv_apply (C : FiniteRankBundleCore ℂ X)
    (hC : C.IsRealAlong A) (y : DoubleAlong A) (v : Fin (C.det.doubleAlong hC.det).rank → ℂ)
    (i : Fin (C.doubleAlong hC).det.rank) :
    (detDoubleAlongIso C hC).inv.fiberMap y v i = v (Fin.cast (by simp) i) := by
  simp only [detDoubleAlongIso, Iso.trans_inv, eqToIso, fiberMap_comp,
    ContinuousLinearMap.comp_apply, fiberMap_eqToHom_apply]
  -- In compound coordinates the comparison is the identity. The endpoint casts
  -- preserve the underlying Fin value even though the rank expressions differ.
  rw [fiberMap_exteriorPowerDoubleAlongIso_inv_apply]
  exact (fiberMap_eqToHom_apply _ y v _).trans (congrArg v (Fin.ext rfl))

/-- The determinant line of the double restricts to the original determinant line on the
first sheet, by the global doubling comparison. -/
noncomputable def doubleAlongDetInlIso (C : FiniteRankBundleCore ℂ X) (hC : C.IsRealAlong A) :
    (C.doubleAlong hC).det.pullback (DoubleAlong.inl A) ≅ C.det :=
  (pullbackFunctor (DoubleAlong.inl A)).mapIso (detDoubleAlongIso C hC) ≪≫
    C.det.doubleAlongInlIso hC.det

/-- The determinant line of the double restricts to the conjugate determinant line on the
second sheet, by the same global doubling comparison. -/
noncomputable def doubleAlongDetInrIso (C : FiniteRankBundleCore ℂ X) (hC : C.IsRealAlong A) :
    (C.doubleAlong hC).det.pullback (DoubleAlong.inr A) ≅ (conjugate X).obj C.det :=
  (pullbackFunctor (DoubleAlong.inr A)).mapIso (detDoubleAlongIso C hC) ≪≫
    C.det.doubleAlongInrIso hC.det

/-- The forward determinant identification on the first sheet reads the corresponding
input coordinate after the rank identification. -/
@[simp]
theorem fiberMap_doubleAlongDetInlIso_hom_apply (C : FiniteRankBundleCore ℂ X)
    (hC : C.IsRealAlong A) (x : X)
    (v : Fin ((C.doubleAlong hC).det.pullback (DoubleAlong.inl A)).rank → ℂ)
    (i : Fin C.det.rank) :
    (doubleAlongDetInlIso C hC).hom.fiberMap x v i = v (Fin.cast (by simp) i) := by
  simp only [doubleAlongDetInlIso, Iso.trans_hom, Functor.mapIso_hom,
    fiberMap_comp, fiberMap_pullbackMap, ContinuousLinearMap.comp_apply]
  rw [fiberMap_doubleAlongInlIso_hom]
  exact fiberMap_detDoubleAlongIso_hom_apply C hC (DoubleAlong.inl A x) v i

/-- The inverse determinant identification on the first sheet reads the corresponding
input coordinate after the rank identification. -/
@[simp]
theorem fiberMap_doubleAlongDetInlIso_inv_apply (C : FiniteRankBundleCore ℂ X)
    (hC : C.IsRealAlong A) (x : X) (v : Fin C.det.rank → ℂ)
    (i : Fin ((C.doubleAlong hC).det.pullback (DoubleAlong.inl A)).rank) :
    (doubleAlongDetInlIso C hC).inv.fiberMap x v i = v (Fin.cast (by simp) i) := by
  simp only [doubleAlongDetInlIso, Iso.trans_inv, Functor.mapIso_inv,
    fiberMap_comp, fiberMap_pullbackMap, ContinuousLinearMap.comp_apply]
  rw [fiberMap_doubleAlongInlIso_inv]
  exact fiberMap_detDoubleAlongIso_inv_apply C hC (DoubleAlong.inl A x) v i

/-- The forward determinant identification on the second sheet reads the corresponding
input coordinate after the rank identification. -/
@[simp]
theorem fiberMap_doubleAlongDetInrIso_hom_apply (C : FiniteRankBundleCore ℂ X)
    (hC : C.IsRealAlong A) (x : X)
    (v : Fin ((C.doubleAlong hC).det.pullback (DoubleAlong.inr A)).rank → ℂ)
    (i : Fin ((conjugate X).obj C.det).rank) :
    (doubleAlongDetInrIso C hC).hom.fiberMap x v i = v (Fin.cast (by simp) i) := by
  simp only [doubleAlongDetInrIso, Iso.trans_hom, Functor.mapIso_hom,
    fiberMap_comp, fiberMap_pullbackMap, ContinuousLinearMap.comp_apply]
  rw [fiberMap_doubleAlongInrIso_hom]
  exact fiberMap_detDoubleAlongIso_hom_apply C hC (DoubleAlong.inr A x) v i

/-- The inverse determinant identification on the second sheet reads the corresponding
input coordinate after the rank identification. -/
@[simp]
theorem fiberMap_doubleAlongDetInrIso_inv_apply (C : FiniteRankBundleCore ℂ X)
    (hC : C.IsRealAlong A) (x : X) (v : Fin ((conjugate X).obj C.det).rank → ℂ)
    (i : Fin ((C.doubleAlong hC).det.pullback (DoubleAlong.inr A)).rank) :
    (doubleAlongDetInrIso C hC).inv.fiberMap x v i = v (Fin.cast (by simp) i) := by
  simp only [doubleAlongDetInrIso, Iso.trans_inv, Functor.mapIso_inv,
    fiberMap_comp, fiberMap_pullbackMap, ContinuousLinearMap.comp_apply]
  rw [fiberMap_doubleAlongInrIso_inv]
  exact fiberMap_detDoubleAlongIso_inv_apply C hC (DoubleAlong.inr A x) v i

end TauCeti.FiniteRankBundleCore
