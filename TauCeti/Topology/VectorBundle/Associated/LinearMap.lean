/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Associated.Map
public import TauCeti.Topology.VectorBundle.Associated.Basic
public import TauCeti.Topology.VectorBundle.Hom

/-!
# Linear maps of associated bundles

An equivariant continuous linear map `L : F₁ →L[𝕜] F₂` between two representations of `G`
induces a continuous linear map on the fibres of the associated bundles,
`[p, v] ↦ [p, L v]` (`TauCeti.AssociatedBundle.continuousLinearMap`), whatever principal frame `p`
is used (`TauCeti.AssociatedBundle.continuousLinearMap_mk`). Its underlying function is the
equivariant fibre map `TauCeti.AssociatedBundle.map` of `L`
(`TauCeti.AssociatedBundle.coe_continuousLinearMap`), from which it inherits its frame formula,
functoriality (`TauCeti.AssociatedBundle.continuousLinearMap_id`,
`TauCeti.AssociatedBundle.continuousLinearMap_comp`) and chart formula. In the preferred charts of
the associated bundles it is the model map `L` itself
(`TauCeti.AssociatedBundle.trivializationAt_continuousLinearMap_snd`,
`TauCeti.AssociatedBundle.inCoordinates_continuousLinearMap`), so it preserves continuous families
(`Continuous.associatedBundleContinuousLinearMap`) and is a continuous section of the Hom bundle
(`TauCeti.AssociatedBundle.continuous_continuousLinearMap`).

This is the one-variable counterpart of `TauCeti.AssociatedBundle.bilinearMap`. It descends
fibrewise operators built from the frames of a principal bundle, such as the Hodge star of the
bundle of two-vectors of a `Spinᶜ` structure.

More generally, any continuous linear map `φ` of associated fibres over a point of the base set of
a preferred chart is expressed in the preferred charts as `v ↦ [p, -]⁻¹ (φ [p, v])`, for the point
`p` of the principal fibre with coordinate `1` in that chart
(`TauCeti.AssociatedBundle.inCoordinates_apply_eq`). This reads the smoothness of a section of
the Hom bundle as the smoothness of its expression in the moving frame `p`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §10.7.
-/

public section

noncomputable section

open Bundle MulOpposite

namespace TauCeti.AssociatedBundle

variable {𝕜 B G F₁ F₂ F₃ : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [DistribMulAction G F₁] [SMulCommClass G 𝕜 F₁] [ContinuousSMul G F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [DistribMulAction G F₂] [SMulCommClass G 𝕜 F₂] [ContinuousSMul G F₂]
  [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]
  [DistribMulAction G F₃] [SMulCommClass G 𝕜 F₃] [ContinuousSMul G F₃]
  (L : F₁ →L[𝕜] F₂) (hL : ∀ (g : G) v, L (g • v) = g • L v)

/-- The continuous linear map on associated fibres induced by an equivariant continuous linear map
of the models. Its underlying function is the equivariant fibre map `TauCeti.AssociatedBundle.map`
of `L` (`TauCeti.AssociatedBundle.coe_continuousLinearMap`), so it is characterized in every
principal frame by `TauCeti.AssociatedBundle.continuousLinearMap_mk`. -/
def continuousLinearMap (hL : ∀ (g : G) v, L (g • v) = g • L v) (b : B) :
    AssociatedBundle G P F₁ b →L[𝕜] AssociatedBundle G P F₂ b :=
  -- Linearity and continuity are read in one frame, where the map is `L` itself.
  let p := (FiberBundle.homeomorphAt G P b).symm 1
  let e₁ := mkContinuousLinearEquiv 𝕜 G (F := F₁) p
  (e₁.arrowCongr (mkContinuousLinearEquiv 𝕜 G (F := F₂) p) L).copy
    (map (⟨L, hL⟩ : F₁ →[G] F₂)) <| funext fun v ↦ by
      obtain ⟨u, rfl⟩ := e₁.surjective v
      rw [ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.symm_apply_apply,
        mkContinuousLinearEquiv_apply, mkContinuousLinearEquiv_apply]
      exact map_mk _ p u

/-- The descended linear map is the equivariant fibre map of `L`. -/
theorem coe_continuousLinearMap (b : B) :
    ⇑(continuousLinearMap (P := P) L hL b) = map (⟨L, hL⟩ : F₁ →[G] F₂) :=
  (rfl)

/-- **The descended map in a frame**: `[p, v] ↦ [p, L v]` for every point `p` of the principal
fibre. -/
@[simp]
theorem continuousLinearMap_mk {b : B} (p : P b) (v : F₁) :
    continuousLinearMap L hL b (mk G p v) = mk G p (L v) := by
  rw [coe_continuousLinearMap]
  exact map_mk _ p v

/-- The identity of the model descends to the identity. -/
@[simp]
theorem continuousLinearMap_id (b : B) :
    continuousLinearMap (P := P) (ContinuousLinearMap.id 𝕜 F₁) (fun (_ : G) _ ↦ rfl) b =
      ContinuousLinearMap.id 𝕜 _ := by
  ext v
  exact map_id v

/-- Descent is compatible with composition. -/
theorem continuousLinearMap_comp (L' : F₂ →L[𝕜] F₃) (hL' : ∀ (g : G) v, L' (g • v) = g • L' v)
    (b : B) :
    continuousLinearMap (P := P) (L'.comp L) (fun g v ↦ by simp [hL, hL']) b =
      (continuousLinearMap L' hL' b).comp (continuousLinearMap L hL b) := by
  ext v
  exact map_comp (⟨L, hL⟩ : F₁ →[G] F₂) ⟨L', hL'⟩ v

/-- On total spaces, the descended map is the map `TauCeti.AssociatedBundle.totalSpaceMap`
induced by `L`. -/
theorem totalSpaceMap_eq_continuousLinearMap {b : B} (v : AssociatedBundle G P F₁ b) :
    totalSpaceMap (⟨L, hL⟩ : F₁ →[G] F₂) ⟨b, v⟩ = ⟨b, continuousLinearMap L hL b v⟩ := by
  obtain ⟨p, w, rfl⟩ := exists_mk v
  rw [totalSpaceMap_mk, continuousLinearMap_mk]
  rfl

/-- In preferred associated charts, the descended map is the model map. -/
theorem trivializationAt_continuousLinearMap_snd {b b' : B}
    (hb : b ∈ (trivializationAt G P b').baseSet) (v : AssociatedBundle G P F₁ b) :
    (trivializationAt F₂ (AssociatedBundle G P F₂) b' ⟨b, continuousLinearMap L hL b v⟩).2 =
      L (trivializationAt F₁ (AssociatedBundle G P F₁) b' ⟨b, v⟩).2 := by
  obtain ⟨p, w, rfl⟩ := exists_mk v
  have h := congrArg Prod.snd (trivializationAt_totalSpaceMap (⟨L, hL⟩ : F₁ →[G] F₂) hb (mk G p w))
  rw [totalSpaceMap_mk] at h
  rw [continuousLinearMap_mk]
  exact h

section Hom

variable [VectorBundle 𝕜 F₁ (AssociatedBundle G P F₁)]
  [VectorBundle 𝕜 F₂ (AssociatedBundle G P F₂)]

/-- In preferred Hom-bundle coordinates the descended map is the model map. -/
theorem inCoordinates_continuousLinearMap {b b' : B}
    (hb : b ∈ (trivializationAt G P b').baseSet) :
    ContinuousLinearMap.inCoordinates F₁ (AssociatedBundle G P F₁) F₂
      (AssociatedBundle G P F₂) b' b b' b (continuousLinearMap L hL b) = L := by
  ext v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply]
  rw [Trivialization.symmL_apply _ (by simpa only [baseSet_trivializationAt] using hb),
    trivializationAt_continuousLinearMap_snd L hL hb]
  simp [Trivialization.apply_mk_symm, hb, baseSet_trivializationAt]

omit [SMulCommClass G 𝕜 F₁] in
/-- **Hom-bundle coordinates in a principal frame.** Over a point `b` of the base set of the
preferred chart at `b'`, the expression of a fibre map `φ` in the preferred charts at `b'` is `φ`
read in the point `p` of `P` with coordinate `1` in that chart: `v ↦ [p, -]⁻¹ (φ [p, v])`. -/
theorem inCoordinates_apply_eq [∀ b, Nonempty (P b)] {b' b : B}
    (hb : b ∈ (trivializationAt G P b').baseSet)
    (φ : AssociatedBundle G P F₁ b →L[𝕜] AssociatedBundle G P F₂ b) (v : F₁) :
    ContinuousLinearMap.inCoordinates F₁ (AssociatedBundle G P F₁) F₂
        (AssociatedBundle G P F₂) b' b b' b φ v =
      (mkContinuousLinearEquiv 𝕜 G ((trivializationAt G P b').symm b 1)).symm
        (φ (mk G ((trivializationAt G P b').symm b 1) v)) := by
  set p := (trivializationAt G P b').symm b 1
  have hb₁ : b ∈ (trivializationAt F₁ (AssociatedBundle G P F₁) b').baseSet := by
    rwa [baseSet_trivializationAt]
  have hb₂ : b ∈ (trivializationAt F₂ (AssociatedBundle G P F₂) b').baseSet := by
    rwa [baseSet_trivializationAt]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, hb₂,
    ite_true]
  rw [Trivialization.symmL_apply _ hb₁]
  -- The inverse chart sends `v` to `[p, v]`, since `p` has coordinate `1`.
  have h₁ : (trivializationAt F₁ (AssociatedBundle G P F₁) b').symm b v = mk G p v := by
    conv_rhs => rw [← (trivializationAt F₁ (AssociatedBundle G P F₁) b').symm_apply_apply_mk hb₁
      (mk G p v)]
    rw [trivializationAt_mk_snd hb, (trivializationAt G P b').apply_mk_symm hb, one_smul]
  rw [h₁, ContinuousLinearEquiv.eq_symm_apply, mkContinuousLinearEquiv_apply]
  exact mk_symm_one_trivializationAt_snd hb _

/-- The descended maps form a continuous section of the Hom bundle. -/
theorem continuous_continuousLinearMap :
    Continuous (fun b ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) b (continuousLinearMap (P := P) L hL b)) :=
  TauCeti.continuous_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ L) fun _ _ hb _ ↦
      inCoordinates_continuousLinearMap L hL (by simpa only [baseSet_trivializationAt] using hb)

end Hom

end TauCeti.AssociatedBundle

open TauCeti TauCeti.AssociatedBundle

variable {𝕜 B G F₁ F₂ X : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [DistribMulAction G F₁] [SMulCommClass G 𝕜 F₁] [ContinuousSMul G F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [DistribMulAction G F₂] [SMulCommClass G 𝕜 F₂] [ContinuousSMul G F₂]
  [TopologicalSpace X] (L : F₁ →L[𝕜] F₂) (hL : ∀ (g : G) v, L (g • v) = g • L v)
  {f : X → B} {v : ∀ x, AssociatedBundle G P F₁ (f x)} {s : Set X} {x₀ : X}

/-- A descended linear map preserves families continuous within a set at a point. -/
theorem ContinuousWithinAt.associatedBundleContinuousLinearMap
    (hv : ContinuousWithinAt
      (fun x ↦ (⟨f x, v x⟩ : TotalSpace F₁ (AssociatedBundle G P F₁))) s x₀) :
    ContinuousWithinAt (fun x ↦ (⟨f x, continuousLinearMap L hL (f x) (v x)⟩ :
      TotalSpace F₂ (AssociatedBundle G P F₂))) s x₀ := by
  simpa only [Function.comp_def, totalSpaceMap_eq_continuousLinearMap] using
    (continuous_totalSpaceMap (P := P) ⟨L, hL⟩ L.continuous).continuousAt.comp_continuousWithinAt hv

/-- A descended linear map preserves families continuous at a point. -/
theorem ContinuousAt.associatedBundleContinuousLinearMap
    (hv : ContinuousAt
      (fun x ↦ (⟨f x, v x⟩ : TotalSpace F₁ (AssociatedBundle G P F₁))) x₀) :
    ContinuousAt (fun x ↦ (⟨f x, continuousLinearMap L hL (f x) (v x)⟩ :
      TotalSpace F₂ (AssociatedBundle G P F₂))) x₀ := by
  simpa only [Function.comp_def, totalSpaceMap_eq_continuousLinearMap] using
    (continuous_totalSpaceMap (P := P) ⟨L, hL⟩ L.continuous).continuousAt.comp hv

/-- A descended linear map preserves continuous families on a set. -/
theorem ContinuousOn.associatedBundleContinuousLinearMap
    (hv : ContinuousOn
      (fun x ↦ (⟨f x, v x⟩ : TotalSpace F₁ (AssociatedBundle G P F₁))) s) :
    ContinuousOn (fun x ↦ (⟨f x, continuousLinearMap L hL (f x) (v x)⟩ :
      TotalSpace F₂ (AssociatedBundle G P F₂))) s := by
  simpa only [Function.comp_def, totalSpaceMap_eq_continuousLinearMap] using
    (continuous_totalSpaceMap (P := P) ⟨L, hL⟩ L.continuous).comp_continuousOn hv

/-- A descended linear map preserves continuous families, including sections. -/
theorem Continuous.associatedBundleContinuousLinearMap
    (hv : Continuous (fun x ↦ (⟨f x, v x⟩ : TotalSpace F₁ (AssociatedBundle G P F₁)))) :
    Continuous (fun x ↦ (⟨f x, continuousLinearMap L hL (f x) (v x)⟩ :
      TotalSpace F₂ (AssociatedBundle G P F₂))) := by
  simpa only [Function.comp_def, totalSpaceMap_eq_continuousLinearMap] using
    (continuous_totalSpaceMap (P := P) ⟨L, hL⟩ L.continuous).comp hv
