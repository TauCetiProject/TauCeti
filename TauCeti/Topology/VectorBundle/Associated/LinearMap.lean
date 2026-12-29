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
`TauCeti.AssociatedBundle.continuousLinearMap_symmL`,
`TauCeti.AssociatedBundle.inCoordinates_continuousLinearMap`), so it preserves continuous families
(`Continuous.associatedBundleContinuousLinearMap`) and is a continuous section of the Hom bundle
(`TauCeti.AssociatedBundle.continuous_continuousLinearMap`). By functoriality, an equivariant
continuous linear equivalence descends to a continuous linear equivalence of the fibres
(`TauCeti.AssociatedBundle.continuousLinearEquiv`), given with its inverse in a frame by
`TauCeti.AssociatedBundle.continuousLinearEquiv_symm_mk`.

Multiplication by a scalar `c` of an extension of `𝕜` which commutes with the action of `G`, such as
`i` on a complex representation regarded as a real one, descends to multiplication by `c`
(`TauCeti.AssociatedBundle.continuousLinearMap_lsmul`).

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

section Scalar

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] [NormedSpace 𝕜' F₁]
  [IsScalarTower 𝕜 𝕜' F₁] [SMulCommClass G 𝕜' F₁]

omit [TopologicalSpace G] [SMulCommClass G 𝕜 F₁] [ContinuousSMul G F₁] in
variable (𝕜) in
/-- Multiplication by a scalar `c`, as a continuous linear map over a smaller field, commutes with
an action of `G` that is linear over the field of `c`. -/
theorem lsmul_apply_smul (c : 𝕜') (g : G) (v : F₁) :
    ContinuousLinearMap.lsmul 𝕜 𝕜' c (g • v) = g • ContinuousLinearMap.lsmul 𝕜 𝕜' c v :=
  (smul_comm g c v).symm

/-- **Multiplication by a scalar of the model descends to multiplication by that scalar** on the
associated fibres. For a complex representation regarded as a real one, multiplication by `i` on
the model descends to multiplication by `i`. -/
@[simp]
theorem continuousLinearMap_lsmul (c : 𝕜') (b : B) (v : AssociatedBundle G P F₁ b) :
    continuousLinearMap (P := P) (ContinuousLinearMap.lsmul 𝕜 𝕜' c) (lsmul_apply_smul 𝕜 c) b v =
      c • v := by
  obtain ⟨p, w, rfl⟩ := exists_mk v
  rw [continuousLinearMap_mk, ContinuousLinearMap.lsmul_apply, mk_smul_scalar]

end Scalar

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

/-- In preferred associated charts, the descended map sends the chart inverse of a model vector to
the chart inverse of its image under the model map. -/
theorem continuousLinearMap_symmL [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁]
    [FiniteDimensional 𝕜 F₂] {b b' : B} (hb : b ∈ (trivializationAt G P b').baseSet) (v : F₁) :
    continuousLinearMap L hL b ((trivializationAt F₁ (AssociatedBundle G P F₁) b').symmL 𝕜 b v) =
      (trivializationAt F₂ (AssociatedBundle G P F₂) b').symmL 𝕜 b (L v) := by
  have hb₁ : b ∈ (trivializationAt F₁ (AssociatedBundle G P F₁) b').baseSet := by
    rwa [baseSet_trivializationAt]
  have hb₂ : b ∈ (trivializationAt F₂ (AssociatedBundle G P F₂) b').baseSet := by
    rwa [baseSet_trivializationAt]
  -- Read both sides in the chart of the second bundle, where the descended map is `L`.
  rw [Trivialization.symmL_apply _ hb₁, Trivialization.symmL_apply _ hb₂,
    ← Trivialization.symm_apply_apply_mk _ hb₂ (continuousLinearMap L hL b _),
    trivializationAt_continuousLinearMap_snd L hL hb, Trivialization.apply_mk_symm _ hb₁]

/-- The continuous linear equivalence on associated fibres induced by an equivariant continuous
linear equivalence `e` of the models, `[p, v] ↦ [p, e v]`: the descended maps of `e` and `e⁻¹` are
mutually inverse by functoriality of descent. -/
def continuousLinearEquiv (e : F₁ ≃L[𝕜] F₂) (he : ∀ (g : G) v, e (g • v) = g • e v) (b : B) :
    AssociatedBundle G P F₁ b ≃L[𝕜] AssociatedBundle G P F₂ b :=
  have he' : ∀ (g : G) v, (e : F₁ →L[𝕜] F₂) (g • v) = g • (e : F₁ →L[𝕜] F₂) v := he
  have he'' : ∀ (g : G) w, (e.symm : F₂ →L[𝕜] F₁) (g • w) = g • (e.symm : F₂ →L[𝕜] F₁) w :=
    fun g w ↦ by rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_eq, he, e.apply_symm_apply]
  .ofContinuousLinearMap (continuousLinearMap _ he' b) (continuousLinearMap _ he'' b)
    (by
      rw [← continuousLinearMap_comp]
      simp only [ContinuousLinearEquiv.coe_comp_coe_symm, continuousLinearMap_id])
    (by
      rw [← continuousLinearMap_comp]
      simp only [ContinuousLinearEquiv.coe_symm_comp_coe, continuousLinearMap_id])

/-- The descended equivalence is the descended linear map of the underlying linear map. -/
@[simp]
theorem coe_continuousLinearEquiv (e : F₁ ≃L[𝕜] F₂) (he : ∀ (g : G) v, e (g • v) = g • e v)
    (b : B) :
    (continuousLinearEquiv (P := P) e he b : AssociatedBundle G P F₁ b →L[𝕜] _) =
      continuousLinearMap (e : F₁ →L[𝕜] F₂) he b :=
  (rfl)

/-- **The descended equivalence in a frame**: `[p, v] ↦ [p, e v]` for every point `p` of the
principal fibre. -/
@[simp]
theorem continuousLinearEquiv_mk (e : F₁ ≃L[𝕜] F₂) (he : ∀ (g : G) v, e (g • v) = g • e v)
    {b : B} (p : P b) (v : F₁) :
    continuousLinearEquiv e he b (mk G p v) = mk G p (e v) :=
  continuousLinearMap_mk (e : F₁ →L[𝕜] F₂) he p v

/-- **The inverse of the descended equivalence in a frame**: `[p, w] ↦ [p, e⁻¹ w]` for every
point `p` of the principal fibre. -/
@[simp]
theorem continuousLinearEquiv_symm_mk (e : F₁ ≃L[𝕜] F₂) (he : ∀ (g : G) v, e (g • v) = g • e v)
    {b : B} (p : P b) (w : F₂) :
    (continuousLinearEquiv e he b).symm (mk G p w) = mk G p (e.symm w) :=
  continuousLinearMap_mk (e.symm : F₂ →L[𝕜] F₁) _ p w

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

/-- The descended maps form a continuous section of the Hom bundle. -/
theorem continuous_continuousLinearMap :
    Continuous (fun b ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) b (continuousLinearMap (P := P) L hL b)) :=
  TauCeti.continuous_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ L) fun _ _ hb _ ↦
      inCoordinates_continuousLinearMap L hL (by simpa only [baseSet_trivializationAt] using hb)

end Hom

omit [SMulCommClass G 𝕜 F₁] in
/-- **Hom-bundle coordinates in a principal frame.** Over a point `b` of the base set of the
preferred chart at `b'`, the expression of a fibre map `φ` in the preferred charts at `b'` is `φ`
read in the point `p` of `P` with coordinate `1` in that chart: `v ↦ [p, -]⁻¹ (φ [p, v])`.
On the source, any module structure making the bundle charts linear suffices. -/
theorem inCoordinates_apply_eq [∀ b, Module 𝕜 (AssociatedBundle G P F₁ b)]
    [VectorBundle 𝕜 F₁ (AssociatedBundle G P F₁)] [VectorBundle 𝕜 F₂ (AssociatedBundle G P F₂)]
    [∀ b, Nonempty (P b)] {b' b : B}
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
    have h :=
      (trivializationAt F₁ (AssociatedBundle G P F₁) b').symm_apply_apply_mk hb₁ (mk G p v)
    rwa [trivializationAt_mk_symm_one_snd hb] at h
  rw [h₁, ContinuousLinearEquiv.eq_symm_apply, mkContinuousLinearEquiv_apply]
  exact mk_symm_one_trivializationAt_snd hb _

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
