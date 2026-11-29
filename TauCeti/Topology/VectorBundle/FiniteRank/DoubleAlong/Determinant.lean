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

private theorem isSelfAdjoint_exteriorPowerCoords {m n : ℕ} (k : ℕ)
    {g : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ)} (hg : IsSelfAdjoint (toConv g)) :
    IsSelfAdjoint (toConv (g.exteriorPowerCoords k)) := by
  apply WithConv.ext
  rw [← exteriorPowerCoords_intrinsicStar]
  exact congrArg (exteriorPowerCoords k) (congrArg ofConv hg)

/-- Exterior powers preserve real transition maps along the gluing locus. -/
theorem IsRealAlong.exteriorPower {C : FiniteRankBundleCore ℂ X} (hC : C.IsRealAlong A) (k : ℕ) :
    ((exteriorPower ℂ X k).obj C).IsRealAlong A := by
  rw [isRealAlong_iff_coordChange_star]
  intro i j x hx hi hj
  change ∀ v, (C.core.coordChange i j x).exteriorPowerCoords k (star v) =
    star ((C.core.coordChange i j x).exteriorPowerCoords k v)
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
  have hl (x : X) : (doubleAlongCoordChange C A i j (DoubleAlong.inl A x)).exteriorPowerCoords k =
      doubleAlongCoordChange ((exteriorPower ℂ X k).obj C) A i j (DoubleAlong.inl A x) := by
    simp only [doubleAlongCoordChange_inl, coordChange_exteriorPower_obj]
  induction y using DoubleAlong.induction_on with
  | hl x => exact hl x
  | hr x =>
    by_cases hx : x ∈ A
    · rw [← DoubleAlong.inl_coe_eq_inr A (⟨x, hx⟩ : A)]
      exact hl x
    · rw [doubleAlongCoordChange_inr_of_notMem C i j hx,
        doubleAlongCoordChange_inr_of_notMem ((exteriorPower ℂ X k).obj C) i j hx,
        coordChange_exteriorPower_obj]
      exact exteriorPowerCoords_intrinsicStar k _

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
      change (ContinuousLinearMap.id ℂ (Fin (C.rank.choose k) → ℂ)).comp
          ((doubleAlongCoordChange C A i j y).exteriorPowerCoords k) =
        (doubleAlongCoordChange ((exteriorPower ℂ X k).obj C) A i j y).comp
          (ContinuousLinearMap.id ℂ (Fin (C.rank.choose k) → ℂ))
      exact (id_comp _).trans
        ((exteriorPowerCoords_doubleAlongCoordChange C k i j y).trans (comp_id _).symm)

@[simp]
theorem fiberMap_exteriorPowerDoubleAlongIso_hom (C : FiniteRankBundleCore ℂ X)
    (hC : C.IsRealAlong A) (k : ℕ) (y : DoubleAlong A) :
    (exteriorPowerDoubleAlongIso C hC k).hom.fiberMap y =
      ContinuousLinearMap.id ℂ (Fin (C.rank.choose k) → ℂ) := by
  unfold exteriorPowerDoubleAlongIso
  exact fiberMap_constIso_hom
    (A := (exteriorPower ℂ (DoubleAlong A) k).obj (C.doubleAlong hC))
    (D := ((exteriorPower ℂ X k).obj C).doubleAlong (hC.exteriorPower k))
    _ (ContinuousLinearEquiv.refl ℂ (Fin (C.rank.choose k) → ℂ)) _ y

/-- Exterior powers of real-along-seam maps still commute with the seam conjugation. -/
theorem exteriorPower_fiberMap_star {C C' : FiniteRankBundleCore ℂ X} (f : C ⟶ C')
    (h : ∀ x ∈ A, ∀ v, f.fiberMap x (star v) = star (f.fiberMap x v)) (k : ℕ) :
    ∀ x ∈ A, ∀ v, ((exteriorPower ℂ X k).map f).fiberMap x (star v) =
      star (((exteriorPower ℂ X k).map f).fiberMap x v) := by
  intro x hx
  rw [← ContinuousLinearMap.IntrinsicStar.isSelfAdjoint_iff_map_star, fiberMap_exteriorPower_map]
  exact isSelfAdjoint_exteriorPowerCoords k
    ((ContinuousLinearMap.IntrinsicStar.isSelfAdjoint_iff_map_star _).2 (h x hx))

/-- The comparison intertwines the exterior power of a doubled map with the double of its
exterior power. It specializes to the determinant of every equal-rank bundle isomorphism. -/
@[reassoc]
theorem exteriorPowerDoubleAlongIso_hom_naturality {C C' : FiniteRankBundleCore ℂ X}
    (hC : C.IsRealAlong A) (hC' : C'.IsRealAlong A) (f : C ⟶ C')
    (h : ∀ x ∈ A, ∀ v, f.fiberMap x (star v) = star (f.fiberMap x v)) (k : ℕ) :
    (exteriorPower ℂ (DoubleAlong A) k).map (doubleAlongMap hC hC' f h) ≫
        (exteriorPowerDoubleAlongIso C' hC' k).hom =
      (exteriorPowerDoubleAlongIso C hC k).hom ≫
        doubleAlongMap (hC.exteriorPower k) (hC'.exteriorPower k)
          ((exteriorPower ℂ X k).map f) (exteriorPower_fiberMap_star f h k) := by
  apply hom_ext
  intro y
  simp only [fiberMap_comp, fiberMap_exteriorPowerDoubleAlongIso_hom,
    fiberMap_exteriorPower_map, fiberMap_doubleAlongMap]
  have hf : (((exteriorPower ℂ X k).map f).fiberMap :
      X → (Fin (C.rank.choose k) → ℂ) →L[ℂ] (Fin (C'.rank.choose k) → ℂ)) =
      fun x ↦ (f.fiberMap x).exteriorPowerCoords k :=
    funext (fiberMap_exteriorPower_map k f)
  rw [hf]
  change (ContinuousLinearMap.id ℂ (Fin (C'.rank.choose k) → ℂ)).comp
      ((DoubleAlong.conjExtend A f.fiberMap y).exteriorPowerCoords k) =
    (DoubleAlong.conjExtend A (fun x ↦ (f.fiberMap x).exteriorPowerCoords k) y).comp
      (ContinuousLinearMap.id ℂ (Fin (C.rank.choose k) → ℂ))
  rw [id_comp, comp_id]
  exact exteriorPowerCoords_conjExtend k f.fiberMap y

/-- The determinant line of the double is canonically the double of the determinant line. -/
noncomputable def detDoubleAlongIso (C : FiniteRankBundleCore ℂ X) (hC : C.IsRealAlong A) :
    (C.doubleAlong hC).det ≅ C.det.doubleAlong hC.det := by
  simpa only [det_def, rank_doubleAlong] using exteriorPowerDoubleAlongIso C hC C.rank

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

end TauCeti.FiniteRankBundleCore
