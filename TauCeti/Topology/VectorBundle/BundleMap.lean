/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.VectorBundle.Constructions
public import TauCeti.Topology.FiberBundle.Trivial

import TauCeti.Topology.VectorBundle.Section.Basic

/-!
# Bundle maps continuous in charts

Let `E → M` and `E' → N` be vector bundles and `ψ : N → M` a map of the bases. A family of
continuous linear maps `A y : E (ψ y) →L[𝕜] E' y` is a *bundle map covering `ψ`*. It is
*continuous in charts* (`TauCeti.IsContinuousBundleMap`) when, for every vector `v` of the model
fibre and every pair of atlas charts, the coordinates of `A y` applied to the chart section through
`v` depend continuously on `y`. The map `ψ` itself is not required to be continuous.

## Main definitions

* `TauCeti.IsContinuousBundleMap`: a bundle map covering `ψ` is continuous in charts.

## Main results

* `TauCeti.isContinuousBundleMap_id`: the identity bundle map is continuous in charts.
* `TauCeti.isContinuousBundleMap_of_continuous`: a bundle map covering a continuous map is
  continuous in charts when it is the restriction to fibres of a continuous map of total spaces;
  `TauCeti.isContinuousBundleMap_id_of_continuous` is the case of the identity of the base.
* `TauCeti.IsContinuousBundleMap.comp`: the composite of bundle maps continuous in charts, the
  second covering a continuous map, is continuous in charts when the middle bundle has finite rank.
* `TauCeti.IsContinuousBundleMap.continuous_section`: a bundle map continuous in charts, covering a
  continuous map, carries continuous sections to continuous sections when the source bundle has
  finite rank.
* `TauCeti.isContinuousBundleMap_trivial_iff`: for trivial bundles, continuity in charts is
  continuity of `y ↦ A y v` for every vector `v`.
* `TauCeti.isContinuousBundleMap_of_continuous_apply`: a bundle map out of a trivial bundle is
  continuous in charts when it carries constant sections to continuous sections.
-/

public section

open Bundle Set
open scoped Topology

namespace TauCeti

variable {𝕜 M N P F F' F'' : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [NormedAddCommGroup F''] [NormedSpace 𝕜 F'']
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {E' : N → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ y, NormedAddCommGroup (E' y)]
  [∀ y, NormedSpace 𝕜 (E' y)] [FiberBundle F' E'] [VectorBundle 𝕜 F' E']
  {E'' : P → Type*} [TopologicalSpace (TotalSpace F'' E'')] [∀ z, NormedAddCommGroup (E'' z)]
  [∀ z, NormedSpace 𝕜 (E'' z)] [FiberBundle F'' E''] [VectorBundle 𝕜 F'' E'']
  {ψ : N → M}

variable (𝕜 F F') in
/-- A family of continuous linear maps `A y : E (ψ y) →L[𝕜] E' y`, a bundle map covering
`ψ : N → M`, is *continuous in charts* when, for every atlas chart `e` of `E`, every atlas chart
`e'` of `E'` and every vector `v` of the model fibre of `E`, the coordinates in `e'` of `A y`
applied to the vector of `E (ψ y)` with coordinates `v` in `e` depend continuously on `y` wherever
both charts are defined. -/
def IsContinuousBundleMap (ψ : N → M) (A : ∀ y, E (ψ y) →L[𝕜] E' y) : Prop :=
  ∀ (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
    (e' : Trivialization F' (π F' E')) [MemTrivializationAtlas e'] (v : F),
    ContinuousOn (fun y ↦ e'.continuousLinearMapAt 𝕜 y (A y (e.symmL 𝕜 (ψ y) v)))
      (ψ ⁻¹' e.baseSet ∩ e'.baseSet)

theorem isContinuousBundleMap_iff {A : ∀ y, E (ψ y) →L[𝕜] E' y} :
    IsContinuousBundleMap 𝕜 F F' ψ A ↔
      ∀ (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
        (e' : Trivialization F' (π F' E')) [MemTrivializationAtlas e'] (v : F),
        ContinuousOn (fun y ↦ e'.continuousLinearMapAt 𝕜 y (A y (e.symmL 𝕜 (ψ y) v)))
          (ψ ⁻¹' e.baseSet ∩ e'.baseSet) :=
  Iff.rfl

variable (𝕜 F E) in
/-- The identity bundle map is continuous in charts: its chart expressions are the coordinate
changes of the bundle. -/
theorem isContinuousBundleMap_id :
    IsContinuousBundleMap 𝕜 F F id (fun x ↦ ContinuousLinearMap.id 𝕜 (E x)) := by
  intro e _ e' _ v
  refine ((continuousOn_coordChange 𝕜 e e').clm_apply (continuousOn_const (c := v))).congr
    fun x hx ↦ ?_
  simp only [ContinuousLinearMap.id_apply, id, e.symmL_apply hx.1,
    e'.continuousLinearMapAt_apply_of_mem (R := 𝕜) hx.2, ContinuousLinearEquiv.coe_coe,
    e.coordChangeL_apply e' hx]

/-- A bundle map `A y : E (ψ y) →L[𝕜] E' y` covering a continuous map `ψ` is continuous in charts as
soon as its fibre maps are the restrictions of a continuous map `Φ` of total spaces. -/
theorem isContinuousBundleMap_of_continuous (hψ : Continuous ψ) {A : ∀ y, E (ψ y) →L[𝕜] E' y}
    {Φ : TotalSpace F E → TotalSpace F' E'} (hΦ : Continuous Φ)
    (h : ∀ y v, Φ ⟨ψ y, v⟩ = ⟨y, A y v⟩) : IsContinuousBundleMap 𝕜 F F' ψ A := by
  refine isContinuousBundleMap_iff.2 fun e _ e' _ v ↦ ?_
  -- The image under `Φ` of the chart section through `v` is a continuous section.
  have hs : ContinuousOn (fun y ↦ TotalSpace.mk' F' y (A y (e.symm (ψ y) v)))
      (ψ ⁻¹' e.baseSet ∩ e'.baseSet) :=
    (hΦ.comp_continuousOn (e.continuousOn_symm.comp
      (hψ.prodMk (continuous_const (y := v))).continuousOn
      fun y (hy : y ∈ ψ ⁻¹' e.baseSet ∩ e'.baseSet) ↦ ⟨hy.1, mem_univ _⟩)).congr
      fun y _ ↦ (h y (e.symm (ψ y) v)).symm
  refine ((e'.continuousOn_section_iff inter_subset_right).1 hs).congr fun y hy ↦ ?_
  have hy₁ : ψ y ∈ e.baseSet := hy.1
  simp [e'.continuousLinearMapAt_apply_of_mem 𝕜 hy.2, e.symmL_apply hy₁]

/-- A family of continuous linear maps `A x : E x →L[𝕜] E₂ x` between vector bundles over the same
base, a bundle map over the identity, is continuous in charts as soon as it is continuous on total
spaces. -/
theorem isContinuousBundleMap_id_of_continuous {E₂ : M → Type*}
    [TopologicalSpace (TotalSpace F' E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
    [∀ x, NormedSpace 𝕜 (E₂ x)] [FiberBundle F' E₂] [VectorBundle 𝕜 F' E₂]
    {A : ∀ x, E x →L[𝕜] E₂ x}
    (hA : Continuous fun z : TotalSpace F E ↦ TotalSpace.mk' F' z.proj (A z.proj z.snd)) :
    IsContinuousBundleMap 𝕜 F F' id A :=
  isContinuousBundleMap_of_continuous continuous_id hA fun _ _ ↦ rfl

/-- The composite `z ↦ A₂ z ∘ A (ψ₂ z)` of a bundle map `A` covering `ψ` and a bundle map `A₂`
covering a continuous map `ψ₂`, both continuous in charts, is continuous in charts when the middle
bundle has finite rank. -/
theorem IsContinuousBundleMap.comp [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F'] {ψ₂ : P → N}
    (hψ₂ : Continuous ψ₂) {A : ∀ y, E (ψ y) →L[𝕜] E' y} {A₂ : ∀ z, E' (ψ₂ z) →L[𝕜] E'' z}
    (hA : IsContinuousBundleMap 𝕜 F F' ψ A) (hA₂ : IsContinuousBundleMap 𝕜 F' F'' ψ₂ A₂) :
    IsContinuousBundleMap 𝕜 F F'' (ψ ∘ ψ₂) fun z ↦ (A₂ z).comp (A (ψ₂ z)) := by
  -- Near a point, insert the chart of the middle bundle at its image under `ψ₂`: the chart
  -- expressions of `A₂` are then a family of linear maps on a finite-dimensional space, continuous
  -- in the point, applied to the continuous chart coordinates of `A`.
  intro e _ e'' _ v
  refine continuousOn_of_locally_continuousOn fun z₀ _ ↦ ?_
  set e' := trivializationAt F' E' (ψ₂ z₀)
  refine ⟨ψ₂ ⁻¹' e'.baseSet, e'.open_baseSet.preimage hψ₂,
    mem_baseSet_trivializationAt F' E' (ψ₂ z₀), ?_⟩
  -- The chart expressions of `A₂` from `e'` to `e''`, as continuous linear maps.
  have h₂ : ContinuousOn
      (fun z ↦ (e''.continuousLinearMapAt 𝕜 z).comp ((A₂ z).comp (e'.symmL 𝕜 (ψ₂ z))))
      (ψ₂ ⁻¹' e'.baseSet ∩ e''.baseSet) :=
    continuousOn_clm_apply.2 (hA₂ e' e'')
  have h₁ := (hA e e' v).comp hψ₂.continuousOn (mapsTo_preimage _ _)
  have hU : (ψ ∘ ψ₂) ⁻¹' e.baseSet ∩ e''.baseSet ∩ ψ₂ ⁻¹' e'.baseSet ⊆
      ψ₂ ⁻¹' e'.baseSet ∩ e''.baseSet ∩ ψ₂ ⁻¹' (ψ ⁻¹' e.baseSet ∩ e'.baseSet) :=
    fun z hz ↦ ⟨⟨hz.2, hz.1.2⟩, hz.1.1, hz.2⟩
  refine (((h₂.mono inter_subset_left).clm_apply (h₁.mono inter_subset_right)).mono hU).congr
    fun z hz ↦ ?_
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    e'.symmL_continuousLinearMapAt hz.2]

/-- **Transport of continuous sections.** A bundle map `A y : E (ψ y) →L[𝕜] E' y` continuous in
charts, covering a continuous map `ψ`, carries a continuous section `s` of `E` to the continuous
section `y ↦ A y (s (ψ y))` of `E'`, when the model fibre of `E` is finite-dimensional. -/
theorem IsContinuousBundleMap.continuous_section [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    (hψ : Continuous ψ) {A : ∀ y, E (ψ y) →L[𝕜] E' y} (hA : IsContinuousBundleMap 𝕜 F F' ψ A)
    {s : ∀ x, E x} (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) :
    Continuous fun y ↦ TotalSpace.mk' F' y (A y (s (ψ y))) := by
  -- Near `y₀`, in the charts at `ψ y₀` and at `y₀`, the coordinates of the transported section are
  -- the chart expression of `A`, a continuous family of linear maps on the finite-dimensional
  -- model fibre, applied to the continuous coordinates of `s ∘ ψ`.
  refine continuous_iff_continuousAt.2 fun y₀ ↦ ?_
  set e := trivializationAt F E (ψ y₀)
  set e' := trivializationAt F' E' y₀
  have hU : ψ ⁻¹' e.baseSet ∩ e'.baseSet ∈ 𝓝 y₀ :=
    Filter.inter_mem (hψ.continuousAt.preimage_mem_nhds
        (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (ψ y₀))))
      (e'.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' y₀))
  have hchart : ContinuousOn
      (fun y ↦ (e'.continuousLinearMapAt 𝕜 y).comp ((A y).comp (e.symmL 𝕜 (ψ y))))
      (ψ ⁻¹' e.baseSet ∩ e'.baseSet) :=
    continuousOn_clm_apply.2 (hA e e')
  have hcoord : ContinuousOn (fun y ↦ (e ⟨ψ y, s (ψ y)⟩).2) (ψ ⁻¹' e.baseSet ∩ e'.baseSet) :=
    ((e.continuousOn_section_iff subset_rfl).1 hs.continuousOn).comp hψ.continuousOn
      fun _ hy ↦ hy.1
  rw [e'.continuousAt_section_iff (FiberBundle.mem_baseSet_trivializationAt' y₀)]
  refine ((hchart.clm_apply hcoord).continuousAt hU).congr
    (Filter.eventually_of_mem hU fun y hy ↦ ?_)
  have hb : ψ y ∈ e.baseSet := hy.1
  dsimp only
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← e.continuousLinearMapAt_apply_of_mem 𝕜 hb, e.symmL_continuousLinearMapAt hb,
    e'.continuousLinearMapAt_apply_of_mem 𝕜 hy.2]

variable (𝕜 F F' ψ) in
/-- For trivial bundles, a bundle map is continuous in charts exactly when it is strongly
continuous: `y ↦ A y v` is continuous for every vector `v`. -/
theorem isContinuousBundleMap_trivial_iff {A : ∀ y, Trivial M F (ψ y) →L[𝕜] Trivial N F' y} :
    IsContinuousBundleMap 𝕜 F F' ψ A ↔ ∀ v : F, Continuous fun y ↦ A y v := by
  -- In the trivial charts, the chart expression of `A` is `y ↦ A y v` on all of `N`.
  have key (v : F) :
      ContinuousOn (fun y ↦ (Trivial.trivialization N F').continuousLinearMapAt 𝕜 y
          (A y ((Trivial.trivialization M F).symmL 𝕜 (ψ y) v)))
        (ψ ⁻¹' (Trivial.trivialization M F).baseSet ∩ (Trivial.trivialization N F').baseSet) ↔
        Continuous fun y ↦ A y v := by
    simp only [Trivial.trivialization_baseSet, preimage_univ, inter_self, continuousOn_univ,
      Trivial.continuousLinearMapAt_trivialization, Trivial.symmL_trivialization,
      ContinuousLinearMap.id_apply]
  refine ⟨fun h v ↦ (key v).1 (h _ _ v), fun h e _ e' _ v ↦ ?_⟩
  obtain rfl := Trivial.eq_trivialization M F e
  obtain rfl := Trivial.eq_trivialization N F' e'
  exact (key v).2 (h v)

/-- **Bundle maps out of a trivial bundle.** A bundle map from the trivial bundle `M × F` is
continuous in charts as soon as it carries every constant section to a continuous section: for each
vector `v`, `y ↦ A y v` is continuous into the total space. For a finite-dimensional `F` and a
continuous `ψ`, the converse is `TauCeti.IsContinuousBundleMap.continuous_section`. -/
theorem isContinuousBundleMap_of_continuous_apply {A : ∀ y, Trivial M F (ψ y) →L[𝕜] E' y}
    (hA : ∀ v : F, Continuous fun y ↦ TotalSpace.mk' F' y (A y v)) :
    IsContinuousBundleMap 𝕜 F F' ψ A := by
  -- In the chart of the trivial bundle, the chart expression of `A` is the coordinate of the
  -- continuous section `y ↦ A y v` in the chart `e'`.
  intro e _ e' _ v
  obtain rfl := Trivial.eq_trivialization M F e
  simp only [Trivial.trivialization_baseSet, preimage_univ, univ_inter,
    Trivial.symmL_trivialization, ContinuousLinearMap.id_apply]
  exact ((e'.continuousOn_section_iff subset_rfl).1 (hA v).continuousOn).congr fun y hy ↦
    e'.continuousLinearMapAt_apply_of_mem (R := 𝕜) hy _

variable (𝕜 F ψ) in
/-- The identity fibre maps of a trivial bundle, covering any map of the bases, are continuous in
charts. -/
theorem isContinuousBundleMap_trivial_id :
    IsContinuousBundleMap 𝕜 F F ψ (E := Trivial M F) (E' := Trivial N F)
      fun _ ↦ (LinearIsometry.id : F →ₗᵢ[𝕜] F).toContinuousLinearMap :=
  (isContinuousBundleMap_trivial_iff 𝕜 F F ψ).2 fun _ ↦ continuous_const

end TauCeti
