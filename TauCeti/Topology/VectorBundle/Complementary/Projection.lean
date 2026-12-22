/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.VectorBundle.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.LinearAlgebra.Projection
import TauCeti.Topology.ContinuousOn.ClosedGraph
import TauCeti.Analysis.Normed.Operator.IdempotentRange
import TauCeti.Topology.VectorBundle.Coordinates
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Continuity of complementary bundle subspaces

In a finite-dimensional real vector bundle, the projections onto one family of fibre subspaces
along a complementary family are continuous in every linear trivialization as soon as both
families have carriers that are closed in the part of the total space over the indexing subset.
The rank of the first subspace is then locally constant on the indexing subset, and the fibrewise
projection is a continuous map on the part of the total space over that subset
(`TauCeti.BundleSubspace.continuous_mk_projection`).

The proof first shows that the coordinate projections are locally bounded. If their norms were
unbounded near a point, the normalized projections would accumulate, by compactness of the unit
sphere of operators, at a norm-one operator whose values lie in both subspaces at that point,
which meet only in zero. The closed graph theorem for maps into a compact set then gives
continuity.
-/

public section

open Bundle Filter Function Set
open scoped Topology

namespace TauCeti.BundleSubspace

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {Λ : Set B} (V W : ∀ x : Λ, Submodule ℝ (E (x : B)))
  (hcompl : ∀ x, IsCompl (V x) (W x))

variable (F) in
/-- The projection onto a fibre subspace along its complement. The model fibre `F` is explicit
because it only supplies the finite-dimensionality and Hausdorff instances on the fibres. -/
noncomputable def projection (x : Λ) : E (x : B) →L[ℝ] E (x : B) := by
  letI := VectorBundle.finiteDimensional ℝ F E (x : B)
  letI := (VectorBundle.continuousLinearEquivAt ℝ F E (x : B)).toHomeomorph.symm.t2Space
  exact LinearMap.toContinuousLinearMap ((V x).projection (W x) (hcompl x))

variable (F) in
/-- This projection agrees with the algebraic projection onto the first summand. -/
@[simp]
theorem projection_apply (x : Λ) (v : E (x : B)) :
    projection F V W hcompl x v = (V x).projection (W x) (hcompl x) v := by
  let := VectorBundle.finiteDimensional ℝ F E (x : B)
  let := (VectorBundle.continuousLinearEquivAt ℝ F E (x : B)).toHomeomorph.symm.t2Space
  unfold projection
  rw [LinearMap.coe_toContinuousLinearMap']

variable (F) in
/-- The range of the projection is the first subspace. -/
@[simp]
theorem range_projection (x : Λ) : (projection F V W hcompl x).range = V x := by
  rw [← Submodule.range_projection (hcompl x)]
  -- `projection` is `LinearMap.toContinuousLinearMap`, whose underlying linear map is its input.
  rfl

/-- The projection written in a linear trivialization of the bundle. -/
noncomputable def projectionInCoordinates
    (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    (x : Λ) : F →L[ℝ] F :=
  (e.continuousLinearMapAt ℝ x).comp ((projection F V W hcompl x).comp (e.symmL ℝ x))

/-- A coordinate projection evaluates by changing to the fibre, projecting, and changing back. -/
@[simp]
theorem projectionInCoordinates_apply
    (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    (x : Λ) (v : F) :
    projectionInCoordinates V W hcompl e x v = e.continuousLinearMapAt ℝ x
      ((V x).projection (W x) (hcompl x) (e.symmL ℝ x v)) := by
  unfold projectionInCoordinates
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, projection_apply]

/-- Returning a coordinate projection to the fibre gives the fibre projection. -/
@[simp↓]
theorem symmL_projectionInCoordinates_apply
    (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    {x : Λ} (hx : (x : B) ∈ e.baseSet) (v : F) :
    e.symmL ℝ x (projectionInCoordinates V W hcompl e x v) =
      projection F V W hcompl x (e.symmL ℝ x v) := by
  rw [projectionInCoordinates_apply, e.symmL_continuousLinearMapAt hx, projection_apply]

/-- In the trivialization at a base point, the coordinate projection is the coordinate
expression `ContinuousLinearMap.inCoordinates` of the fibre projection. -/
theorem projectionInCoordinates_trivializationAt (x₀ : B) (x : Λ) :
    projectionInCoordinates V W hcompl (trivializationAt F E x₀) x =
      ContinuousLinearMap.inCoordinates F E F E x₀ x x₀ x (projection F V W hcompl x) := by
  unfold projectionInCoordinates ContinuousLinearMap.inCoordinates
  rfl

/-- A coordinate projection is idempotent on the domain of the trivialization. -/
theorem isIdempotentElem_projectionInCoordinates
    (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    {x : Λ} (hx : (x : B) ∈ e.baseSet) :
    IsIdempotentElem (projectionInCoordinates V W hcompl e x) := by
  rw [isIdempotentElem_iff]
  ext v
  simp only [mul_apply_eq_comp, projectionInCoordinates_apply,
    e.symmL_continuousLinearMapAt hx,
    Submodule.projection_apply_of_mem_left _ (Submodule.projection_apply_mem _ _)]

/-- Characterization of a coordinate projection over the base set: an operator `A` is the
coordinate projection exactly when, back in the fibre, every `A v` lies in the first subspace and
every `v - A v` in the second. -/
theorem projectionInCoordinates_eq_iff
    (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    {x : Λ} (hx : (x : B) ∈ e.baseSet) (A : F →L[ℝ] F) :
    projectionInCoordinates V W hcompl e x = A ↔ ∀ v : F,
      e.symmL ℝ x (A v) ∈ V x ∧
      e.symmL ℝ x (v - A v) ∈ W x := by
  constructor
  · rintro rfl v
    rw [map_sub, symmL_projectionInCoordinates_apply V W hcompl e hx, projection_apply]
    exact ⟨Submodule.projection_apply_mem _ _, Submodule.sub_projection_mem _ _⟩
  · intro h
    ext v
    obtain ⟨hs, hu⟩ := h v
    rw [map_sub] at hu
    have heq := Submodule.projection_apply_eq_of_mem_of_sub_mem (hcompl x) hs hu
    have hv := (symmL_projectionInCoordinates_apply V W hcompl e hx v).trans
      ((projection_apply F V W hcompl x _).trans heq)
    have h := congrArg (e.continuousLinearMapAt ℝ x) hv
    simpa only [e.continuousLinearMapAt_symmL hx] using h

section Closed

variable
  (hV : IsClosed {v : {v : TotalSpace F E // v.proj ∈ Λ} | v.val.snd ∈ V ⟨v.val.proj, v.property⟩})
  (hW : IsClosed {v : {v : TotalSpace F E // v.proj ∈ Λ} | v.val.snd ∈ W ⟨v.val.proj, v.property⟩})

omit [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [VectorBundle ℝ F E] in
include hV hW in
/-- Over the base set of a linear trivialization, the triples `(x, t, A)` for which every `A v`
lies in the first subspace and every `t • v - A v` in the second form a closed set. -/
private theorem isClosed_setOf_mem_mem
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] :
    IsClosed {z : {x : Λ | (x : B) ∈ e.baseSet} × ℝ × (F →L[ℝ] F) | ∀ v : F,
      e.symmL ℝ (z.1 : Λ) (z.2.2 v) ∈ V z.1 ∧
        e.symmL ℝ (z.1 : Λ) (z.2.1 • v - z.2.2 v) ∈ W z.1} := by
  have hb : Continuous fun z : {x : Λ | (x : B) ∈ e.baseSet} × ℝ × (F →L[ℝ] F) ↦
      ((z.1 : Λ) : B) :=
    continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_fst)
  have hA : Continuous fun z : {x : Λ | (x : B) ∈ e.baseSet} × ℝ × (F →L[ℝ] F) ↦ z.2.2 :=
    continuous_snd.comp continuous_snd
  have hL (v : F) := (e.continuous_mk_symmL (𝕜 := ℝ) hb
    (v := fun z ↦ z.2.2 v) (hA.clm_apply continuous_const) fun z ↦ z.1.property).subtype_mk
      (p := (·.proj ∈ Λ)) fun z ↦ (z.1 : Λ).property
  have hN (v : F) := (e.continuous_mk_symmL (𝕜 := ℝ) hb (v := fun z ↦ z.2.1 • v - z.2.2 v)
    (((continuous_fst.comp continuous_snd).smul continuous_const).sub
      (hA.clm_apply continuous_const)) fun z ↦ z.1.property).subtype_mk
      (p := (·.proj ∈ Λ)) fun z ↦ (z.1 : Λ).property
  convert isClosed_iInter fun v ↦ (hV.preimage (hL v)).inter (hW.preimage (hN v)) using 1
  ext z
  simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_preimage]

include hV hW in
/-- Coordinate projections are locally bounded near every point of the base set. -/
private theorem exists_eventually_norm_projectionInCoordinates_le
    (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    {x₀ : Λ} (hx₀ : (x₀ : B) ∈ e.baseSet) :
    ∃ R, ∀ᶠ x in 𝓝 x₀, ‖projectionInCoordinates V W hcompl e x‖ ≤ R := by
  let U : Set Λ := {x | (x : B) ∈ e.baseSet}
  let S := Metric.sphere (0 : F →L[ℝ] F) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let g : (U × ℝ) × S → U × ℝ × (F →L[ℝ] F) := fun z ↦ (z.1.1, z.1.2, z.2)
  have hg : Continuous g := (continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd))
  let Z := g ⁻¹' {z | ∀ v : F, e.symmL ℝ (z.1 : Λ) (z.2.2 v) ∈ V z.1 ∧
    e.symmL ℝ (z.1 : Λ) (z.2.1 • v - z.2.2 v) ∈ W z.1}
  have hZ : IsClosed (Prod.fst '' Z) :=
    isClosedMap_fst_of_compactSpace _ ((isClosed_setOf_mem_mem V W hV hW e).preimage hg)
  -- At `x₀` with `t = 0`, a norm-one operator would take values in `V x₀ ⊓ W x₀ = ⊥`.
  have h0 : ((⟨x₀, hx₀⟩, 0) : U × ℝ) ∉ Prod.fst '' Z := by
    rintro ⟨⟨_, Q, hQ1⟩, hQ, rfl⟩
    refine one_ne_zero (α := ℝ) ?_
    rw [← mem_sphere_zero_iff_norm.mp hQ1, norm_eq_zero]
    ext v
    obtain ⟨h₁, h₂⟩ := hQ v
    rw [zero_smul, zero_sub, map_neg, neg_mem_iff] at h₂
    rw [← e.continuousLinearMapAt_symmL (R := ℝ) hx₀ (Q v),
      Submodule.disjoint_def.mp (hcompl x₀).disjoint _ h₁ h₂, map_zero,
      zero_apply]
  have hc : (Prod.fst '' Z)ᶜ ∈ 𝓝 (⟨x₀, hx₀⟩ : U) ×ˢ 𝓝 (0 : ℝ) := by
    rw [← nhds_prod_eq]
    exact hZ.isOpen_compl.mem_nhds h0
  obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := mem_prod_iff.mp hc
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht₂
  have hU : ∀ᶠ x in 𝓝 x₀, x ∈ U := (e.open_baseSet.preimage continuous_subtypeVal).mem_nhds hx₀
  refine ⟨ε⁻¹, ?_⟩
  filter_upwards [map_nhds_subtypeVal_eq_nhds (p := (· ∈ U)) hx₀ hU ▸ image_mem_map ht₁]
  rintro _ ⟨x, hx, rfl⟩
  by_contra! hlt
  set P := projectionInCoordinates V W hcompl e x
  have hP : 0 < ‖P‖ := (inv_pos.mpr hε).trans hlt
  have ht : ‖P‖⁻¹ ∈ t₂ := hball <| by
    rw [Metric.mem_ball, dist_zero_right, norm_inv, norm_norm]
    exact inv_lt_of_inv_lt₀ hε hlt
  refine hsub (show (x, ‖P‖⁻¹) ∈ t₁ ×ˢ t₂ from ⟨hx, ht⟩)
    ⟨((x, ‖P‖⁻¹), ⟨‖P‖⁻¹ • P, ?_⟩), fun v ↦ ?_, rfl⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hP.ne']
  · obtain ⟨h₁, h₂⟩ := (projectionInCoordinates_eq_iff V W hcompl e x.property P).mp rfl v
    simp only [g, smul_apply, ← smul_sub, map_smul]
    exact ⟨Submodule.smul_mem _ _ h₁, Submodule.smul_mem _ _ h₂⟩

include hV hW in
/-- Coordinate projections are continuous on any part of the base set where they are bounded. -/
private theorem continuousOn_projectionInCoordinates_of_bound
    (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    (U : Set Λ) (hU : ∀ x ∈ U, (x : B) ∈ e.baseSet)
    (R : ℝ) (hR : ∀ x ∈ U, ‖projectionInCoordinates V W hcompl e x‖ ≤ R) :
    ContinuousOn (projectionInCoordinates V W hcompl e) U := by
  let P : U → F →L[ℝ] F := fun x ↦ projectionInCoordinates V W hcompl e x
  let g : U × (F →L[ℝ] F) → {x : Λ | (x : B) ∈ e.baseSet} × ℝ × (F →L[ℝ] F) :=
    fun z ↦ (⟨z.1, hU _ z.1.property⟩, 1, z.2)
  have hg : Continuous g := ((continuous_subtypeVal.comp continuous_fst).subtype_mk _).prodMk
    (continuous_const.prodMk continuous_snd)
  have hp : IsClosed (univ.graphOn P) := by
    convert (isClosed_setOf_mem_mem V W hV hW e).preimage hg using 1
    ext ⟨x, A⟩
    simp only [mem_graphOn, mem_univ, true_and, mem_preimage, mem_ofPred_eq, one_smul, g, P]
    exact projectionInCoordinates_eq_iff V W hcompl e (hU x x.property) A
  exact continuousOn_iff_continuous_domRestrict.mpr <| continuousOn_univ.mp <|
    TauCeti.continuousOn_of_closure_graphOn_inter_subset
      (Set.inter_subset_left.trans hp.closure_subset) (isCompact_closedBall 0 R)
      (fun x _ ↦ by
        simpa only [Set.domRestrict_apply, Metric.mem_closedBall, dist_zero_right]
          using hR x x.property)

include hV hW in
/-- In a linear trivialization, the coordinate projection is continuous at every indexing point
of its base set. -/
theorem continuousAt_projectionInCoordinates
    (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    {x₀ : Λ} (hx₀ : (x₀ : B) ∈ e.baseSet) :
    ContinuousAt (projectionInCoordinates V W hcompl e) x₀ := by
  obtain ⟨R, hR⟩ := exists_eventually_norm_projectionInCoordinates_le V W hcompl hV hW e hx₀
  have hbase : ∀ᶠ x : Λ in 𝓝 x₀, (x : B) ∈ e.baseSet :=
    (e.open_baseSet.preimage continuous_subtypeVal).mem_nhds hx₀
  have hnhds : ∀ᶠ x : Λ in 𝓝 x₀,
      (x : B) ∈ e.baseSet ∧ ‖projectionInCoordinates V W hcompl e x‖ ≤ R :=
    hbase.and hR
  exact (continuousOn_projectionInCoordinates_of_bound V W hcompl hV hW e
    {x | (x : B) ∈ e.baseSet ∧ ‖projectionInCoordinates V W hcompl e x‖ ≤ R}
    (fun _ hx ↦ hx.1) R (fun _ hx ↦ hx.2) x₀ hnhds.self_of_nhds).continuousAt hnhds

include hV hW in
/-- In any linear trivialization of the bundle, the coordinate projections are continuous on the
indexing points lying in its base set. -/
theorem continuousOn_projectionInCoordinates
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] :
    ContinuousOn (projectionInCoordinates V W hcompl e) {x : Λ | (x : B) ∈ e.baseSet} :=
  fun _ hx ↦ (continuousAt_projectionInCoordinates V W hcompl hV hW e hx).continuousWithinAt

include hV hW in
/-- **The fibrewise projection is continuous on the total space.** If both complementary families
have closed carriers over the indexing subset, then `v ↦ P_x v`, where `P_x` is the projection of
the fibre over `x` onto the first subspace along the second, is continuous on the part of the total
space over that subset. -/
theorem continuous_mk_projection :
    Continuous fun v : {v : TotalSpace F E // v.proj ∈ Λ} ↦
      TotalSpace.mk' F v.val.proj (projection F V W hcompl ⟨v.val.proj, v.property⟩ v.val.snd) := by
  refine continuous_iff_continuousAt.2 fun v₀ ↦ ?_
  let e := trivializationAt F E v₀.val.proj
  let U : Set {v : TotalSpace F E // v.proj ∈ Λ} := {v | v.val.proj ∈ e.baseSet}
  have hp : Continuous fun v : {v : TotalSpace F E // v.proj ∈ Λ} ↦ v.val.proj :=
    (FiberBundle.continuous_proj F E).comp continuous_subtypeVal
  have hU : U ∈ 𝓝 v₀ :=
    (e.open_baseSet.preimage hp).mem_nhds (mem_baseSet_trivializationAt F E v₀.val.proj)
  refine ContinuousOn.continuousAt ?_ hU
  -- Over the base set of `e` the map is `v ↦ e⁻¹ (P^e_x (e v))`.
  have hP : ContinuousOn (fun v : {v : TotalSpace F E // v.proj ∈ Λ} ↦
      projectionInCoordinates V W hcompl e ⟨v.val.proj, v.property⟩ (e v.val).2) U :=
    ((continuousOn_projectionInCoordinates V W hcompl hV hW e).comp
      (hp.subtype_mk _).continuousOn fun _ hv ↦ hv).clm_apply
      (continuous_snd.comp_continuousOn (e.continuousOn.comp continuous_subtypeVal.continuousOn
        fun v hv ↦ e.mem_source.2 hv))
  rw [continuousOn_iff_continuous_domRestrict] at hP ⊢
  refine (e.continuous_mk_symmL (𝕜 := ℝ) (hp.comp continuous_subtypeVal) hP
    fun v ↦ v.property).congr fun v ↦ ?_
  refine congrArg (TotalSpace.mk' F v.val.val.proj) ?_
  have hv : v.val.val.proj ∈ e.baseSet := v.property
  refine (symmL_projectionInCoordinates_apply V W hcompl e
    (x := ⟨v.val.val.proj, v.val.property⟩) hv (e v.val.val).2).trans (congrArg _ ?_)
  -- `e⁻¹ (e v) = v` over the base set of `e`.
  rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hv, e.symmL_continuousLinearMapAt hv]

include hcompl hV hW in
/-- If both complementary families have closed carriers over the indexing subset, the first
subspace has locally constant rank on the indexing subset. -/
theorem isLocallyConstant_finrank :
    IsLocallyConstant fun x : Λ ↦ Module.finrank ℝ (V x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  let e := trivializationAt F E (x : B)
  let U : Set Λ := {y | (y : B) ∈ e.baseSet}
  have hx : x ∈ U := FiberBundle.mem_baseSet_trivializationAt' x.val
  have hproj := TauCeti.isLocallyConstant_finrank_range
    (continuousOn_projectionInCoordinates V W hcompl hV hW e).domRestrict
    (fun y : U ↦ isIdempotentElem_projectionInCoordinates V W hcompl e y.property)
  have hrank (y : U) : Module.finrank ℝ (projectionInCoordinates V W hcompl e y).range =
      Module.finrank ℝ (V y) := by
    rw [projectionInCoordinates_trivializationAt,
      ContinuousLinearMap.finrank_range_inCoordinates y.property y.property, range_projection]
  have hlocal : ∀ᶠ y : U in 𝓝 (⟨x, hx⟩ : U),
      Module.finrank ℝ (V y.val) = Module.finrank ℝ (V x) := by
    filter_upwards [hproj.eventually_eq ⟨x, hx⟩] with y hy
    exact (hrank y).symm.trans (hy.trans (hrank ⟨x, hx⟩))
  have hU : IsOpen U := e.open_baseSet.preimage continuous_subtypeVal
  rw [← hU.nhdsWithin_eq hx]
  exact (eventually_nhds_subtype_iff U ⟨x, hx⟩ _).mp hlocal

end Closed

end TauCeti.BundleSubspace
