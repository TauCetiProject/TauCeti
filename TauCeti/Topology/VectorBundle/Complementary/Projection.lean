/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.VectorBundle.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.LinearAlgebra.Projection.SplittingEquiv
import TauCeti.Topology.ContinuousOn.ClosedGraph
import TauCeti.Analysis.Normed.Operator.IdempotentRange
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Continuity of complementary bundle subspaces

In a finite-dimensional real Riemannian vector bundle, closed complementary subspace carriers
and locally bounded fibre projection norms give continuous projections in every linear
trivialization. The rank of the first subspace is locally constant on the indexing subset.
-/

public section

open Bundle Filter Function Set
open scoped Topology

namespace TauCeti.BundleSubspace

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {Λ : Set B} (V W : ∀ x : Λ, Submodule ℝ (E (x : B)))
  (hcompl : ∀ x, IsCompl (V x) (W x))

/-- The projection onto a fibre subspace along its complement. -/
noncomputable def projection (x : Λ) : E (x : B) →L[ℝ] E (x : B) := by
  letI := VectorBundle.finiteDimensional ℝ F E (x : B)
  exact LinearMap.toContinuousLinearMap ((V x).projection (W x) (hcompl x))

/-- This projection agrees with the algebraic projection onto the first summand. -/
@[simp]
theorem projection_apply (x : Λ) (v : E (x : B)) :
    projection (F := F) V W hcompl x v = (V x).projection (W x) (hcompl x) v := by
  let := VectorBundle.finiteDimensional ℝ F E (x : B)
  unfold projection
  rw [LinearMap.coe_toContinuousLinearMap']

/-- The projection written in a linear trivialization of the bundle. -/
noncomputable def projectionInCoordinates
    (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    (x : Λ) : F →L[ℝ] F :=
  (e.continuousLinearMapAt ℝ x).comp ((projection (F := F) V W hcompl x).comp (e.symmL ℝ x))

/-- A coordinate projection evaluates by changing to the fibre, projecting, and changing back. -/
@[simp]
theorem projectionInCoordinates_apply
    (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    (x : Λ) (v : F) :
    projectionInCoordinates V W hcompl e x v = e.continuousLinearMapAt ℝ x
      ((V x).projection (W x) (hcompl x) (e.symmL ℝ x v)) := by
  unfold projectionInCoordinates
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, projection_apply V W hcompl]

/-- Returning a coordinate projection to the fibre gives the fibre projection. -/
@[simp↓]
theorem symmL_projectionInCoordinates_apply
    (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    {x : Λ} (hx : (x : B) ∈ e.baseSet) (v : F) :
    e.symmL ℝ x (projectionInCoordinates V W hcompl e x v) =
      projection (F := F) V W hcompl x (e.symmL ℝ x v) := by
  rw [projectionInCoordinates_apply, e.symmL_continuousLinearMapAt hx, projection_apply]

private theorem projectionInCoordinates_graph_iff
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
      ((projection_apply (F := F) V W hcompl x _).trans heq)
    have h := congrArg (e.continuousLinearMapAt ℝ x) hv
    simpa only [e.continuousLinearMapAt_symmL hx] using h

private theorem continuousOn_projectionInCoordinates_of_bound
    (hV : IsClosed {v : TotalSpace F E | ∃ hx : v.proj ∈ Λ, v.snd ∈ V ⟨v.proj, hx⟩})
    (hW : IsClosed {v : TotalSpace F E | ∃ hx : v.proj ∈ Λ, v.snd ∈ W ⟨v.proj, hx⟩})
    (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    (U : Set Λ) (hU : ∀ x ∈ U, (x : B) ∈ e.baseSet)
    (R : ℝ) (hR : ∀ x ∈ U, ‖projectionInCoordinates V W hcompl e x‖ ≤ R) :
    ContinuousOn (projectionInCoordinates V W hcompl e) U := by
  let P : U → F →L[ℝ] F := fun x ↦ projectionInCoordinates V W hcompl e x
  have hp : IsClosed (univ.graphOn P) := by
    let b : U × (F →L[ℝ] F) → B := fun z ↦ z.1
    have hb : Continuous b := continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_fst)
    let L (v : F) (z : U × (F →L[ℝ] F)) : TotalSpace F E :=
      ⟨b z, e.symmL ℝ (b z) (z.2 v)⟩
    let N (v : F) (z : U × (F →L[ℝ] F)) : TotalSpace F E :=
      ⟨b z, e.symmL ℝ (b z) (v - z.2 v)⟩
    have hL (v : F) : Continuous (L v) :=
      e.continuous_mk_symmL hb (continuous_snd.clm_apply continuous_const)
        (fun z ↦ hU z.1 z.1.property)
    have hN (v : F) : Continuous (N v) :=
      e.continuous_mk_symmL hb (continuous_const.sub (continuous_snd.clm_apply continuous_const))
        (fun z ↦ hU z.1 z.1.property)
    have heq : univ.graphOn P = ⋂ v : F,
        ((L v) ⁻¹' {w : TotalSpace F E | ∃ h : w.proj ∈ Λ,
          w.snd ∈ V ⟨w.proj, h⟩}) ∩
        ((N v) ⁻¹' {w : TotalSpace F E | ∃ h : w.proj ∈ Λ,
          w.snd ∈ W ⟨w.proj, h⟩}) := by
      ext ⟨x, A⟩
      simp only [mem_graphOn, mem_univ, true_and, mem_iInter, mem_inter_iff, mem_preimage,
        mem_ofPred_eq, P, L, N, b]
      exact (projectionInCoordinates_graph_iff V W hcompl e (hU x x.property) A).trans
        ⟨fun h v ↦ ⟨⟨x.val.property, (h v).1⟩, ⟨x.val.property, (h v).2⟩⟩,
          fun h v ↦ ⟨(h v).1.choose_spec, (h v).2.choose_spec⟩⟩
    rw [heq]
    exact isClosed_iInter fun v ↦ (hV.preimage (hL v)).inter (hW.preimage (hN v))
  exact continuousOn_iff_continuous_domRestrict.mpr <| continuousOn_univ.mp <|
    TauCeti.continuousOn_of_isClosed_graphOn hp (isCompact_closedBall 0 R)
      (fun x _ ↦ by
        simpa only [Set.domRestrict_apply, Metric.mem_closedBall, dist_zero_right]
          using hR x x.property)

section Riemannian

variable [IsContinuousRiemannianBundle F E]
  (hV : IsClosed {v : TotalSpace F E | ∃ hx : v.proj ∈ Λ, v.snd ∈ V ⟨v.proj, hx⟩})
  (hW : IsClosed {v : TotalSpace F E | ∃ hx : v.proj ∈ Λ, v.snd ∈ W ⟨v.proj, hx⟩})
  (hbound : ∀ x₀ : Λ, ∃ K, ∀ᶠ x in 𝓝 x₀, ‖projection (F := F) V W hcompl x‖ ≤ K)

include hV hW hbound in
/-- In the trivialization at the indexing point, the coordinate projection is continuous there. -/
theorem continuousAt_projectionInCoordinates (x₀ : Λ) :
    ContinuousAt (projectionInCoordinates V W hcompl (trivializationAt F E (x₀ : B))) x₀ := by
  let e := trivializationAt F E (x₀ : B)
  obtain ⟨C, hC, hCe⟩ := eventually_norm_trivializationAt_lt F E (x₀ : B)
  obtain ⟨D, _, hDe⟩ := eventually_norm_symmL_trivializationAt_lt F E (x₀ : B)
  obtain ⟨K, hKe⟩ := hbound x₀
  have hK : 0 ≤ K := (norm_nonneg _).trans (mem_of_mem_nhds hKe)
  let U : Set Λ := {x | (x : B) ∈ e.baseSet ∧
    ‖e.continuousLinearMapAt ℝ x‖ < C ∧ ‖e.symmL ℝ x‖ < D ∧
    ‖projection (F := F) V W hcompl x‖ ≤ K}
  have hnhds : U ∈ 𝓝 x₀ := by
    have hbase : ∀ᶠ x in 𝓝 (x₀ : B), x ∈ e.baseSet := e.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) (x₀ : B))
    exact (continuous_subtypeVal.continuousAt.tendsto.eventually
      (hbase.and (hCe.and hDe))).and hKe |>.mono fun _ h ↦
        ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
  refine (continuousOn_projectionInCoordinates_of_bound V W hcompl hV hW e U (fun _ hx ↦ hx.1)
    (C * (K * D)) ?_ x₀ (mem_of_mem_nhds hnhds)).continuousAt hnhds
  intro x hx
  calc
    ‖projectionInCoordinates V W hcompl e x‖ ≤
        ‖e.continuousLinearMapAt ℝ x‖ *
          (‖projection (F := F) V W hcompl x‖ * ‖e.symmL ℝ x‖) := by
      unfold projectionInCoordinates
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ C * (K * D) := by
      gcongr
      · exact hx.2.1.le
      · exact hx.2.2.2
      · exact hx.2.2.1.le

end Riemannian

/-- Coordinate projections are conjugated by the linear change of coordinates. -/
theorem projectionInCoordinates_eq_coordChangeL_comp
    (e d : Trivialization F (π F E))
    [e.IsLinear ℝ] [d.IsLinear ℝ] {x : Λ}
    (hx : (x : B) ∈ e.baseSet ∩ d.baseSet) :
    projectionInCoordinates V W hcompl e x =
      (d.coordChangeL ℝ e x : F →L[ℝ] F).comp
        ((projectionInCoordinates V W hcompl d x).comp (e.coordChangeL ℝ d x : F →L[ℝ] F)) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    e.coordChangeL_apply_eq_continuousLinearMapAt_symmL d hx,
    d.coordChangeL_apply_eq_continuousLinearMapAt_symmL e ⟨hx.2, hx.1⟩,
    d.symmL_continuousLinearMapAt hx.2, projectionInCoordinates_apply]

section Riemannian

variable [IsContinuousRiemannianBundle F E]
  (hV : IsClosed {v : TotalSpace F E | ∃ hx : v.proj ∈ Λ, v.snd ∈ V ⟨v.proj, hx⟩})
  (hW : IsClosed {v : TotalSpace F E | ∃ hx : v.proj ∈ Λ, v.snd ∈ W ⟨v.proj, hx⟩})
  (hbound : ∀ x₀ : Λ, ∃ K, ∀ᶠ x in 𝓝 x₀, ‖projection (F := F) V W hcompl x‖ ≤ K)

include hV hW hbound in
/-- In any linear tangent trivialization, the first projections are continuous over the part of
the base set covered by the trivialization. -/
theorem continuousOn_projectionInCoordinates
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] :
    ContinuousOn (projectionInCoordinates V W hcompl e) {x : Λ | (x : B) ∈ e.baseSet} := by
  intro x hx
  let d := trivializationAt F E (x : B)
  have hxd : (x : B) ∈ d.baseSet := FiberBundle.mem_baseSet_trivializationAt' x.val
  have hab : (x : B) ∈ e.baseSet ∩ d.baseSet := ⟨hx, hxd⟩
  have hn : {y : Λ | (y : B) ∈ e.baseSet ∩ d.baseSet} ∈ 𝓝 x :=
    ((e.open_baseSet.inter d.open_baseSet).preimage continuous_subtypeVal).mem_nhds hab
  have hc (a b : Trivialization F (π F E))
      [a.IsLinear ℝ] [b.IsLinear ℝ] (hm : (x : B) ∈ a.baseSet ∩ b.baseSet) :
      ContinuousAt (fun y : Λ ↦ (a.coordChangeL ℝ b y : F →L[ℝ] F)) x :=
    ((Trivialization.continuousOn_coordChangeL ℝ a b).continuousAt
      ((a.open_baseSet.inter b.open_baseSet).mem_nhds hm)).comp continuous_subtypeVal.continuousAt
  have h := (hc d e ⟨hxd, hx⟩).clm_comp
    ((continuousAt_projectionInCoordinates V W hcompl hV hW hbound x).clm_comp (hc e d hab))
  refine (h.congr ?_).continuousWithinAt
  filter_upwards [hn] with y hy
  exact (projectionInCoordinates_eq_coordChangeL_comp V W hcompl e d hy).symm

end Riemannian

/-- A coordinate projection is idempotent on the domain of the trivialization. -/
theorem isIdempotentElem_projectionInCoordinates
    (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    {x : Λ} (hx : (x : B) ∈ e.baseSet) :
    IsIdempotentElem (projectionInCoordinates V W hcompl e x) := by
  rw [isIdempotentElem_iff]
  ext v
  rw [mul_apply_eq_comp, projectionInCoordinates_apply,
    symmL_projectionInCoordinates_apply V W hcompl e hx, projection_apply,
    Submodule.projection_apply_of_mem_left _ (Submodule.projection_apply_mem _ _)]
  exact (projectionInCoordinates_apply V W hcompl e x v).symm

/-- The range of the coordinate projection is the first subspace expressed in the
trivialization. -/
theorem range_projectionInCoordinates
    (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    {x : Λ} (hx : (x : B) ∈ e.baseSet) :
    (projectionInCoordinates V W hcompl e x).range =
      (V x).map (e.continuousLinearEquivAt ℝ x hx).toLinearEquiv.toLinearMap := by
  ext v
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_map,
    LinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_toLinearEquiv, e.coe_continuousLinearEquivAt_eq hx]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, Submodule.projection_apply_mem _ _,
      (projectionInCoordinates_apply V W hcompl e x w).symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨e.continuousLinearMapAt ℝ x w, by
      simp only [projectionInCoordinates_apply, e.symmL_continuousLinearMapAt hx,
        Submodule.projection_apply_of_mem_left _ hw]⟩

private theorem finrank_range_projectionInCoordinates
    (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    {x : Λ} (hx : (x : B) ∈ e.baseSet) :
    Module.finrank ℝ (projectionInCoordinates V W hcompl e x).range = Module.finrank ℝ (V x) := by
  rw [range_projectionInCoordinates V W hcompl e hx]
  exact LinearEquiv.finrank_map_eq (e.continuousLinearEquivAt ℝ x hx).toLinearEquiv (V x)

section Riemannian

variable [IsContinuousRiemannianBundle F E]
  (hV : IsClosed {v : TotalSpace F E | ∃ hx : v.proj ∈ Λ, v.snd ∈ V ⟨v.proj, hx⟩})
  (hW : IsClosed {v : TotalSpace F E | ∃ hx : v.proj ∈ Λ, v.snd ∈ W ⟨v.proj, hx⟩})
  (hbound : ∀ x₀ : Λ, ∃ K, ∀ᶠ x in 𝓝 x₀, ‖projection (F := F) V W hcompl x‖ ≤ K)

include hV hW hbound in
/-- Under the closedness and local boundedness assumptions, the first subspace has locally
constant rank on the indexing subset. -/
theorem isLocallyConstant_finrank :
    IsLocallyConstant fun x : Λ ↦ Module.finrank ℝ (V x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  let e := trivializationAt F E (x : B)
  let U : Set Λ := {y | (y : B) ∈ e.baseSet}
  have hx : x ∈ U := FiberBundle.mem_baseSet_trivializationAt' x.val
  have hproj := TauCeti.isLocallyConstant_finrank_range
    (continuousOn_projectionInCoordinates V W hcompl hV hW hbound e).domRestrict
    (fun y : U ↦ isIdempotentElem_projectionInCoordinates V W hcompl e y.property)
  have hlocal : ∀ᶠ y : U in 𝓝 (⟨x, hx⟩ : U),
      Module.finrank ℝ (V y.val) = Module.finrank ℝ (V x) := by
    filter_upwards [hproj.eventually_eq ⟨x, hx⟩] with y hy
    exact (finrank_range_projectionInCoordinates V W hcompl e y.property).symm.trans
      (hy.trans (finrank_range_projectionInCoordinates V W hcompl e hx))
  have hU : IsOpen U := e.open_baseSet.preimage continuous_subtypeVal
  rw [← hU.nhdsWithin_eq hx]
  exact (eventually_nhds_subtype_iff U ⟨x, hx⟩ _).mp hlocal

end Riemannian

end TauCeti.BundleSubspace
