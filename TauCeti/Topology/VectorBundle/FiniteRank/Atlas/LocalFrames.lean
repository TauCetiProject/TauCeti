/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Chart

/-!
# Variable-rank bundle atlases from local frames

Let `V` be a family of topological vector spaces over the points of a space `X`, with no topology on
the total space. *Local frames* of `V` (`TauCeti.FiniteRankAtlas.LocalFrames`) are, for each point
`z`, a frame of `V` over an open neighbourhood of `z`, that is an isomorphism of `V x` with a
coordinate space for each `x` in the neighbourhood, such that any two frames differ by a continuous
family of matrices. They make `V` a vector bundle of locally constant rank, given by the atlas
`LocalFrames.atlas` and the fibre isomorphisms `LocalFrames.fiberEquiv`. This is the variable-rank
counterpart of Mathlib's `VectorPrebundle`, with point-indexed charts.

The frames are the charts of the atlas (`LocalFrames.frame_chartCLM`). Hence a bundle over a space
`Z`, whose fibres are identified with those of `V` along a map `p : Z → X`, is the pullback
of the atlas of `V` as soon as the frames of `V` pull back to continuous frames of it
(`LocalFrames.pullbackIso`). In this way a bundle over `X` with prescribed pullbacks is constructed.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Springer GTM 20 (1994), Chapter 5, §§2–3, for the
  reconstruction of a bundle from its transition functions.
-/

public section

open Bundle CategoryTheory Filter Topology

namespace TauCeti.FiniteRankAtlas

universe u v w w'

variable (𝕜 : Type v) [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]
  (V : X → Type w) [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]

/-- Local frames of a family `V` of topological vector spaces over a space `X`: for each point `z`,
an isomorphism of a coordinate space with `V x` for each `x` in an open neighbourhood `domain z` of
`z`, such that the transition matrices between any two frames are continuous. -/
structure LocalFrames where
  /-- The number of vectors in the frame at `z`. -/
  rank : X → ℕ
  /-- The domain of the frame at `z`. -/
  domain : X → Set X
  isOpen_domain : ∀ z, IsOpen (domain z)
  mem_domain_self : ∀ z, z ∈ domain z
  /-- The frame at `z` over a point `x` of its domain. -/
  frame : ∀ z (x : domain z), (Fin (rank z) → 𝕜) ≃L[𝕜] V x
  continuous_transition : ∀ z w, Continuous fun x : ↥(domain z ∩ domain w) ↦
    ((frame z ⟨x, x.property.1⟩).trans (frame w ⟨x, x.property.2⟩).symm :
      (Fin (rank z) → 𝕜) →L[𝕜] (Fin (rank w) → 𝕜))

namespace LocalFrames

variable {𝕜 V} (F : LocalFrames 𝕜 V)

/-- The rank is constant on the domain of each frame. -/
theorem rank_eq_of_mem_domain {z x : X} (hx : x ∈ F.domain z) : F.rank x = F.rank z := by
  simpa using ((F.frame x ⟨x, F.mem_domain_self x⟩).trans
    (F.frame z ⟨x, hx⟩).symm).toLinearEquiv.finrank_eq

/-- The rank of a family with local frames is locally constant. -/
theorem isLocallyConstant_rank : IsLocallyConstant F.rank :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun z ↦
    mem_of_superset ((F.isOpen_domain z).mem_nhds (F.mem_domain_self z))
      fun _ ↦ F.rank_eq_of_mem_domain

open Classical in
/-- The transition from the frame at `z` to the frame at `w` over any point `x`, extended by zero
outside the common domain, for frames at points of rank `n`. -/
private noncomputable def transition {n : ℕ} (z w : {x // F.rank x = n}) (x : X) :
    (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜) :=
  if h : x ∈ F.domain z ∩ F.domain w then
    ((FiniteRankBundleCore.rankCongr 𝕜 z.property.symm).trans <| (F.frame z ⟨x, h.1⟩).trans <|
      (F.frame w ⟨x, h.2⟩).symm.trans (FiniteRankBundleCore.rankCongr 𝕜 w.property) :
        (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜))
  else 0

private theorem transition_apply {n : ℕ} {z w : {x // F.rank x = n}} {x : X}
    (hz : x ∈ F.domain z) (hw : x ∈ F.domain w) (v : Fin n → 𝕜) :
    F.transition z w x v = FiniteRankBundleCore.rankCongr 𝕜 w.property ((F.frame w ⟨x, hw⟩).symm
      (F.frame z ⟨x, hz⟩ (FiniteRankBundleCore.rankCongr 𝕜 z.property.symm v))) := by
  rw [transition, dite_eq_left ⟨hz, hw⟩]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply]

/-- The vector-bundle core of the frames at the points of rank `n`. -/
noncomputable def stratumCharts (n : ℕ) : VectorBundleCore 𝕜 {x // F.rank x = n} (Fin n → 𝕜)
    {x // F.rank x = n} where
  baseSet z := Subtype.val ⁻¹' F.domain z
  isOpen_baseSet z := (F.isOpen_domain z).preimage continuous_subtypeVal
  indexAt := id
  mem_baseSet_at z := F.mem_domain_self z
  coordChange z w x := F.transition z w x
  coordChange_self z x hx v := by
    rw [F.transition_apply hx hx, ContinuousLinearEquiv.symm_apply_apply,
      ← FiniteRankBundleCore.rankCongr_symm 𝕜 z.property, ContinuousLinearEquiv.apply_symm_apply]
  continuousOn_coordChange z w := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_const.clm_comp (((F.continuous_transition z w).comp
      (f := fun x : ↥(Subtype.val ⁻¹' F.domain z ∩ Subtype.val ⁻¹' F.domain w) ↦
        (⟨x.val.val, x.property⟩ : ↥(F.domain z ∩ F.domain w))) (by fun_prop)).clm_comp
      continuous_const)).congr (f := fun x ↦
        (FiniteRankBundleCore.rankCongr 𝕜 w.property : (Fin (F.rank w) → 𝕜) →L[𝕜] (Fin n → 𝕜)).comp
          (((F.frame z ⟨x.val.val, x.property.1⟩).trans (F.frame w ⟨x.val.val, x.property.2⟩).symm :
            (Fin (F.rank z) → 𝕜) →L[𝕜] (Fin (F.rank w) → 𝕜)).comp
              (FiniteRankBundleCore.rankCongr 𝕜 z.property.symm :
                (Fin n → 𝕜) →L[𝕜] (Fin (F.rank z) → 𝕜)))) fun x ↦ ?_
    ext1 v
    exact (F.transition_apply x.property.1 x.property.2 v).symm
  coordChange_comp z w y x hx v := by
    rw [F.transition_apply hx.1.1 hx.1.2, F.transition_apply hx.1.2 hx.2,
      F.transition_apply hx.1.1 hx.2, ← FiniteRankBundleCore.rankCongr_symm 𝕜 w.property,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- The chart of `F.stratumCharts n` preferred at a point is the frame at that point. -/
@[simp] theorem indexAt_stratumCharts (n : ℕ) (x : {x // F.rank x = n}) :
    (F.stratumCharts n).indexAt x = x := (rfl)

/-- The chart of `F.stratumCharts n` at `z` has the domain of the frame at `z`. -/
-- `simp` writes `(F.stratumCharts n).baseSet z` as this base set (`VectorBundleCore.baseSet_at`).
@[simp] theorem baseSet_localTriv_stratumCharts (n : ℕ) (z : {x // F.rank x = n}) :
    ((F.stratumCharts n).localTriv z).baseSet = Subtype.val ⁻¹' F.domain z := (rfl)

/-- The transitions of `F.stratumCharts n` are those of the frames: the coordinates of a vector in
the frame at `z` are sent to its coordinates in the frame at `w`. -/
@[simp] theorem coordChange_stratumCharts_apply {n : ℕ} {z w x : {x // F.rank x = n}}
    (hz : x.val ∈ F.domain z) (hw : x.val ∈ F.domain w) (v : Fin n → 𝕜) :
    (F.stratumCharts n).coordChange z w x v =
      FiniteRankBundleCore.rankCongr 𝕜 w.property ((F.frame w ⟨x, hw⟩).symm
        (F.frame z ⟨x, hz⟩ (FiniteRankBundleCore.rankCongr 𝕜 z.property.symm v))) :=
  F.transition_apply hz hw v

/-- The variable-rank atlas of a family of vector spaces with local frames. Its chart at `z` is
the frame at `z`. -/
-- Expose the rank so that the fibres of the atlas reduce to coordinate spaces.
@[expose] noncomputable def atlas : FiniteRankAtlas 𝕜 X where
  rank := ⟨F.rank, F.isLocallyConstant_rank⟩
  charts n := F.stratumCharts n
  indexAt_eq := F.indexAt_stratumCharts

@[simp] theorem rank_atlas (x : X) : F.atlas.rank x = F.rank x := (rfl)

@[simp] theorem chartBaseSet_atlas (z : X) : F.atlas.chartBaseSet z = F.domain z := by
  ext x
  exact mem_chartBaseSet_iff.trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨F.rank_eq_of_mem_domain h, h⟩⟩

/-- The fibre of the atlas of `F` at `x` is `V x`, by the frame at `x`. -/
noncomputable def fiberEquiv (x : X) : F.atlas.Fiber x ≃L[𝕜] V x :=
  F.frame x ⟨x, F.mem_domain_self x⟩

/-- The identification of the fibre of the atlas at `x` with `V x` is the frame at `x`. -/
theorem fiberEquiv_apply (x : X) (v : F.atlas.Fiber x) :
    F.fiberEquiv x v = F.frame x ⟨x, F.mem_domain_self x⟩ v := (rfl)

/-- The chart of the atlas at `z` is the frame at `z`: the vector with coordinates
`F.atlas.chartCLM z x v` in the frame at `z` is the vector of `V x` given by `v`. -/
@[simp] theorem frame_chartCLM {z x : X} (hx : x ∈ F.domain z) (v : F.atlas.Fiber x) :
    F.frame z ⟨x, hx⟩ (F.atlas.chartCLM z x v) = F.fiberEquiv x v := by
  have h : F.atlas.rank x = F.atlas.rank z := F.rank_eq_of_mem_domain hx
  -- The transitions of the atlas are by definition those of the frames.
  have hc : F.atlas.chartCLM z x v =
      F.transition ⟨x, h⟩ ⟨z, rfl⟩ x (F.atlas.stratumFiberEquiv h v) :=
    congrArg (· v) (chartCLM_of_rank_eq h)
  refine (congrArg (F.frame z ⟨x, hx⟩)
    (hc.trans (F.transition_apply (F.mem_domain_self x) hx _))).trans ?_
  have hr (w : Fin (F.rank z) → 𝕜) : FiniteRankBundleCore.rankCongr 𝕜 (rfl : F.rank z = _) w = w :=
    funext fun i ↦ FiniteRankBundleCore.rankCongr_apply 𝕜 rfl w i
  refine (congrArg _ (hr _)).trans (((F.frame z ⟨x, hx⟩).apply_symm_apply _).trans ?_)
  refine congrArg (F.frame x ⟨x, F.mem_domain_self x⟩) (funext fun i ↦ ?_)
  rw [FiniteRankBundleCore.rankCongr_apply]
  exact F.atlas.stratumFiberEquiv_apply h v _

/-- The inverse chart of the atlas at `z` is the frame at `z`: it sends the coordinates `w` to the
vector with these coordinates in the frame at `z`. -/
@[simp] theorem fiberEquiv_chartSymmCLM {z x : X} (hx : x ∈ F.domain z)
    (w : Fin (F.atlas.rank z) → 𝕜) :
    F.fiberEquiv x (F.atlas.chartSymmCLM z x w) = F.frame z ⟨x, hx⟩ w :=
  (F.frame_chartCLM hx _).symm.trans <| congrArg (F.frame z ⟨x, hx⟩) <|
    DFunLike.congr_fun (chartCLM_comp_chartSymmCLM (F.chartBaseSet_atlas z ▸ hx)) w

open Classical in
/-- The frame at `z` over any point `x`, extended by zero outside its domain. -/
private noncomputable def frameAt (z x : X) : (Fin (F.rank z) → 𝕜) →L[𝕜] V x :=
  if hx : x ∈ F.domain z then F.frame z ⟨x, hx⟩ else 0

private theorem frameAt_of_mem {z x : X} (hx : x ∈ F.domain z) :
    F.frameAt z x = F.frame z ⟨x, hx⟩ :=
  dite_eq_left hx

/-- Let `E` be a bundle over `Z` whose fibre over `y` is identified by `ε y` with `V (p y)`, for a
continuous map `p : Z → X`. If the frames of `F` pull back to continuous frames of `E`, then `E` is
the pullback along `p` of the atlas of `F`. -/
noncomputable def pullbackIso {Z : Type w'} [TopologicalSpace Z] (p : C(Z, X))
    {E : FiniteRankAtlas 𝕜 Z} (ε : ∀ y, E.Fiber y ≃L[𝕜] V (p y))
    (h : ∀ z k, Continuous fun y : p ⁻¹' F.domain z ↦
      (⟨y, (ε y).symm (F.frame z ⟨p y, y.property⟩ (Pi.single k 1))⟩ : TotalSpace Unit E.Fiber)) :
    F.atlas.pullback p ≅ E :=
  isoOfContinuousEquiv (fun y ↦ (F.fiberEquiv (p y)).trans (ε y).symm) <| by
    refine (continuous_totalSpaceMap_iff (A := F.atlas.pullback p)
      (φ := fun y ↦ ((F.fiberEquiv (p y)).trans (ε y).symm :
        F.atlas.Fiber (p y) →L[𝕜] E.Fiber y))).2
        fun y₀ ↦ ?_
    have hU : IsOpen (p ⁻¹' F.domain (p y₀)) := (F.isOpen_domain _).preimage p.continuous
    have hy₀ : y₀ ∈ p ⁻¹' F.domain (p y₀) := F.mem_domain_self _
    refine ⟨fun y ↦ (E.chartCLM y₀ y).comp
      (((ε y).symm : V (p y) →L[𝕜] E.Fiber y).comp (F.frameAt (p y₀) (p y))),
      (continuousAt_chartCLM_comp_iff (b := id) continuousAt_id).2 fun k ↦ ?_, ?_⟩
    · have hv (y : p ⁻¹' F.domain (p y₀)) (v : Fin (F.rank (p y₀)) → 𝕜) :
          ((ε y).symm : V (p y) →L[𝕜] E.Fiber y).comp (F.frameAt (p y₀) (p y)) v =
            (ε y).symm (F.frame (p y₀) ⟨p y, y.property⟩ v) := by
        rw [F.frameAt_of_mem y.property, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe]
      refine (hU.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨y₀, hy₀⟩)).1
        ((h (p y₀) k).continuousAt.congr (.of_forall fun y ↦ ?_))
      exact congrArg (TotalSpace.mk y.val) (hv y _).symm
    · filter_upwards [hU.mem_nhds hy₀] with y hy
      rw [chartCLM_pullback, F.frameAt_of_mem hy]
      ext1 v
      exact congrArg (fun w ↦ E.chartCLM y₀ y ((ε y).symm w)) (F.frame_chartCLM hy v).symm

/-- On the fibre over `y`, the isomorphism `F.pullbackIso p ε h` is the identification of the fibre
of the atlas with `V (p y)`, followed by the inverse of `ε y`. -/
@[simp] theorem fiberMap_pullbackIso_hom {Z : Type w'} [TopologicalSpace Z] (p : C(Z, X))
    {E : FiniteRankAtlas 𝕜 Z} (ε : ∀ y, E.Fiber y ≃L[𝕜] V (p y)) (h) (y : Z)
    (v : F.atlas.Fiber (p y)) :
    (F.pullbackIso p ε h).hom.fiberMap y v = (ε y).symm (F.fiberEquiv (p y) v) :=
  ((F.pullbackIso p ε h).hom.fiberCLM_apply y v).symm.trans
    (DFunLike.congr_fun (fiberCLM_isoOfContinuousEquiv_hom (A := F.atlas.pullback p) _ _ y) v)

/-- On the fibre over `y`, the inverse of `F.pullbackIso p ε h` is `ε y`, followed by the
identification of `V (p y)` with the fibre of the atlas. -/
@[simp] theorem fiberMap_pullbackIso_inv {Z : Type w'} [TopologicalSpace Z] (p : C(Z, X))
    {E : FiniteRankAtlas 𝕜 Z} (ε : ∀ y, E.Fiber y ≃L[𝕜] V (p y)) (h) (y : Z) (v : E.Fiber y) :
    (F.pullbackIso p ε h).inv.fiberMap y v = (F.fiberEquiv (p y)).symm (ε y v) :=
  ((F.pullbackIso p ε h).inv.fiberCLM_apply y v).symm.trans
    (DFunLike.congr_fun (fiberCLM_isoOfContinuousEquiv_inv (A := F.atlas.pullback p) _ _ y) v)

end LocalFrames

end TauCeti.FiniteRankAtlas
