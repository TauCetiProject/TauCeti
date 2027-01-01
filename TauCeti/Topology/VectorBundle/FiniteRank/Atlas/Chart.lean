/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.CoordinateHom
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Pullback
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Basic
import TauCeti.Topology.Compactness.Compact

/-!
# Chart coordinates of variable-rank bundle atlases

The preferred chart of `A : FiniteRankAtlas 𝕜 X` centred at a point `z` is the chart at `z` of the
point-indexed core on the rank stratum of `z`. On the fibre over `x` it is read by the coordinate
map `A.chartCLM z x : A.Fiber x →L[𝕜] (Fin (A.rank z) → 𝕜)`, the transition of the stratum core
from the chart at `x` to the chart at `z`, with inverse `A.chartSymmCLM z x` over the chart domain
`A.chartBaseSet z`. Both are `0` over points of another rank.

These coordinates describe the topology of the reconstructed total space: a map into it is
continuous at a point exactly when its base map is, and its coordinates in the chart at the base
point are (`FiniteRankAtlas.continuousAt_mk_iff`). Consequently a family of continuous linear maps
between the fibres of two atlases is a bundle map exactly when, near each point `z`, it is given in
the charts at `z` by a family of matrices continuous at `z`
(`FiniteRankAtlas.continuous_totalSpaceMap_iff`). This recognizes bundle maps defined fibrewise by
coordinate formulas, such as tensor products of bundle maps, and `FiniteRankAtlas.isoOfChart`
builds the isomorphisms of atlases that are given near each point by a single matrix, the
variable-rank form of `TauCeti.FiniteRankBundleCore.constIso`.

## Main definitions

* `FiniteRankAtlas.chartCLM`, `FiniteRankAtlas.chartSymmCLM`: the coordinates in the preferred
  charts and their inverses.
* `FiniteRankAtlas.inChartCoordinates`: the expression of an operator between two fibres in the
  preferred charts centred at a point.
* `FiniteRankAtlas.isoOfContinuousEquiv`: the isomorphism of atlases given by a continuous family of
  fibre isomorphisms.
* `FiniteRankAtlas.isoOfChart`: the isomorphism of atlases given near each point by a fixed matrix
  in the charts at that point.

## Main results

* `FiniteRankAtlas.continuousOn_chartCLM_apply`: the chart coordinates vary continuously over the
  chart domain.
* `FiniteRankAtlas.continuousAt_mk_iff`: continuity into the total space, read in a chart.
* `FiniteRankAtlas.continuousAt_chartCLM_comp_iff`, `FiniteRankAtlas.continuousAt_inverse_comp`:
  continuity of frames, read in a chart, and of the transition between two frames.
* `FiniteRankAtlas.isOpen_setOf_isInvertible`: a continuous family of operators into the fibres is
  invertible over an open set.
* `FiniteRankAtlas.continuous_totalSpaceMap_iff`: the local matrix criterion for bundle maps, and
  `FiniteRankAtlas.Hom.exists_continuousAt_chartCLM_comp`, its form for atlas morphisms.
* `FiniteRankAtlas.continuousOn_inChartCoordinates_of_pullback`: the expressions of a bundle map
  between pullbacks, in charts of the original bundles, vary continuously.
* `FiniteRankAtlas.isOpen_setOf_bijective_fiberMap`: the points where a morphism is bijective on the
  fibre form an open set. Hence, over a compact base, a family of morphisms is invertible for an
  open set of parameters (`FiniteRankAtlas.isOpen_setOf_isIso_sliceHom`), for instance `f + t g`
  for an open set of scalars `t` (`FiniteRankAtlas.isOpen_setOf_isIso_add_smul`).

## References

* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), §1.1.
* D. Husemoller, *Fibre Bundles*, 3rd ed., Springer GTM 20 (1994), Chapter 3.
-/

public section

open Bundle CategoryTheory Filter Topology

namespace TauCeti.FiniteRankAtlas

universe u v w

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]
  (A : FiniteRankAtlas 𝕜 X)

/-- The coordinates of the fibre over `x` in the preferred chart of `A` centred at `z`: the
transition of the stratum core from the chart at `x` to the chart at `z`, after reindexing the
fibre along `A.rank x = A.rank z`. It is `0` when `x` and `z` have different ranks, and a linear
isomorphism over the chart domain `A.chartBaseSet z`, with inverse `A.chartSymmCLM z x`. -/
def chartCLM (z x : X) : A.Fiber x →L[𝕜] (Fin (A.rank z) → 𝕜) :=
  if h : A.rank x = A.rank z then
    ((A.charts (A.rank z)).coordChange ⟨x, h⟩ ⟨z, rfl⟩ ⟨x, h⟩).comp
      (A.stratumFiberEquiv h : A.Fiber x →L[𝕜] (Fin (A.rank z) → 𝕜))
  else 0

/-- The inverse of the chart coordinates `A.chartCLM z x` over the chart domain
`A.chartBaseSet z`: the transition of the stratum core from the chart at `z` to the chart at `x`,
read on the fibre over `x`. It is `0` when `x` and `z` have different ranks. -/
def chartSymmCLM (z x : X) : (Fin (A.rank z) → 𝕜) →L[𝕜] A.Fiber x :=
  if h : A.rank x = A.rank z then
    ((A.stratumFiberEquiv h).symm : (Fin (A.rank z) → 𝕜) →L[𝕜] A.Fiber x).comp
      ((A.charts (A.rank z)).coordChange ⟨z, rfl⟩ ⟨x, h⟩ ⟨x, h⟩)
  else 0

variable {A}

/-- Over a point of the rank of `z`, the chart coordinates are the reindexed stratum transition. -/
theorem chartCLM_of_rank_eq {z x : X} (h : A.rank x = A.rank z) :
    A.chartCLM z x = ((A.charts (A.rank z)).coordChange ⟨x, h⟩ ⟨z, rfl⟩ ⟨x, h⟩).comp
      (A.stratumFiberEquiv h : A.Fiber x →L[𝕜] (Fin (A.rank z) → 𝕜)) :=
  dite_eq_left h

/-- Over a point of another rank than `z`, the chart coordinates vanish. -/
@[simp] theorem chartCLM_of_rank_ne {z x : X} (h : A.rank x ≠ A.rank z) : A.chartCLM z x = 0 :=
  dite_eq_right h

/-- Over a point of the rank of `z`, the inverse chart coordinates are the stratum transition
followed by the reindexing. -/
theorem chartSymmCLM_of_rank_eq {z x : X} (h : A.rank x = A.rank z) :
    A.chartSymmCLM z x =
      ((A.stratumFiberEquiv h).symm : (Fin (A.rank z) → 𝕜) →L[𝕜] A.Fiber x).comp
        ((A.charts (A.rank z)).coordChange ⟨z, rfl⟩ ⟨x, h⟩ ⟨x, h⟩) :=
  dite_eq_left h

/-- Over a point of another rank than `z`, the inverse chart coordinates vanish. -/
@[simp] theorem chartSymmCLM_of_rank_ne {z x : X} (h : A.rank x ≠ A.rank z) :
    A.chartSymmCLM z x = 0 :=
  dite_eq_right h

/-- Over the chart domain, `A.chartSymmCLM z x` undoes the chart coordinates `A.chartCLM z x`. -/
@[simp] theorem chartSymmCLM_comp_chartCLM {z x : X} (hx : x ∈ A.chartBaseSet z) :
    (A.chartSymmCLM z x).comp (A.chartCLM z x) = ContinuousLinearMap.id 𝕜 (A.Fiber x) := by
  obtain ⟨h, hmem⟩ := mem_chartBaseSet_iff.1 hx
  have hc := (A.charts (A.rank z)).localTriv_continuousLinearMapAt (R := 𝕜) hmem
  have hs := (A.charts (A.rank z)).localTriv_symmL (R := 𝕜) hmem
  rw [A.indexAt_eq] at hc hs
  ext v : 1
  rw [chartSymmCLM_of_rank_eq h, chartCLM_of_rank_eq h, ← hc, ← hs]
  exact (congrArg (A.stratumFiberEquiv h).symm
    (Trivialization.symmL_continuousLinearMapAt _ hmem _)).trans
    ((A.stratumFiberEquiv h).symm_apply_apply v)

/-- Over the chart domain, the chart coordinates `A.chartCLM z x` undo `A.chartSymmCLM z x`. -/
@[simp] theorem chartCLM_comp_chartSymmCLM {z x : X} (hx : x ∈ A.chartBaseSet z) :
    (A.chartCLM z x).comp (A.chartSymmCLM z x) = ContinuousLinearMap.id 𝕜 _ := by
  obtain ⟨h, hmem⟩ := mem_chartBaseSet_iff.1 hx
  have hc := (A.charts (A.rank z)).localTriv_continuousLinearMapAt (R := 𝕜) hmem
  have hs := (A.charts (A.rank z)).localTriv_symmL (R := 𝕜) hmem
  rw [A.indexAt_eq] at hc hs
  ext v : 1
  rw [chartSymmCLM_of_rank_eq h, chartCLM_of_rank_eq h, ← hc, ← hs]
  exact (congrArg _ ((A.stratumFiberEquiv h).apply_symm_apply _)).trans
    (Trivialization.continuousLinearMapAt_symmL _ hmem v)

/-- Over the chart domain, the chart coordinates `A.chartCLM z x` are invertible. -/
theorem isInvertible_chartCLM {z x : X} (hx : x ∈ A.chartBaseSet z) :
    (A.chartCLM z x).IsInvertible :=
  .of_inverse (chartCLM_comp_chartSymmCLM hx) (chartSymmCLM_comp_chartCLM hx)

/-- Over the chart domain, the inverse chart coordinates `A.chartSymmCLM z x` are invertible. -/
theorem isInvertible_chartSymmCLM {z x : X} (hx : x ∈ A.chartBaseSet z) :
    (A.chartSymmCLM z x).IsInvertible :=
  .of_inverse (chartSymmCLM_comp_chartCLM hx) (chartCLM_comp_chartSymmCLM hx)

/-- Over the chart domain, the chart coordinates are bijective on the fibre. -/
theorem bijective_chartCLM {z x : X} (hx : x ∈ A.chartBaseSet z) :
    Function.Bijective (A.chartCLM z x) :=
  (isInvertible_chartCLM hx).bijective

/-! ### Continuity in charts -/

/-- The coordinates in the chart centred at `z` vary continuously over the chart domain in the
reconstructed total space. -/
theorem continuousOn_chartCLM_apply (z : X) :
    ContinuousOn (fun q : TotalSpace Unit A.Fiber ↦ A.chartCLM z q.proj q.snd)
      (TotalSpace.proj ⁻¹' A.chartBaseSet z) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hb : Continuous fun q : ↥(TotalSpace.proj (F := Unit) (E := A.Fiber) ⁻¹'
      A.chartBaseSet z) ↦ q.val.proj := A.continuous_proj.comp continuous_subtypeVal
  have hr (q : ↥(TotalSpace.proj (F := Unit) (E := A.Fiber) ⁻¹' A.chartBaseSet z)) :
      A.rank q.val.proj = A.rank z := rank_eq_of_mem_chartBaseSet q.property
  -- The chart domain lies in the stratum of `z`, where the coordinates are the chart at `z`.
  have hG := ((A.continuous_mk_iff_rankStrata hb fun q ↦ q.val.snd).1 continuous_subtypeVal
    (A.rank z)).comp (continuous_id.subtype_mk hr)
  refine (((A.charts (A.rank z)).localTriv ⟨z, rfl⟩).continuousOn.comp_continuous hG
    fun q ↦ ?_).snd.congr fun q ↦ ?_
  · rw [VectorBundleCore.mem_localTriv_source]
    exact mem_baseSet_charts_iff.2 q.property
  · rw [Set.domRestrict_apply, chartCLM_of_rank_eq (hr q)]
    simp only [Function.comp_apply, VectorBundleCore.localTriv_apply, A.indexAt_eq,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    exact congrArg _ (funext fun i ↦ (A.stratumFiberEquiv_apply (hr q) _ i).symm)

/-- The coordinates in the chart centred at the base point of `p` vary continuously near `p` in
the reconstructed total space. -/
theorem continuousAt_chartCLM_apply (p : TotalSpace Unit A.Fiber) :
    ContinuousAt (fun q : TotalSpace Unit A.Fiber ↦ A.chartCLM p.proj q.proj q.snd) p :=
  (A.continuousOn_chartCLM_apply p.proj).continuousAt <|
    ((A.isOpen_chartBaseSet _).preimage A.continuous_proj).mem_nhds (A.mem_chartBaseSet_self _)

/-- Reading coordinates in the chart centred at `z` back into the fibres is continuous over the
chart domain. -/
theorem continuousOn_mk_chartSymmCLM (z : X) :
    ContinuousOn (fun q : X × (Fin (A.rank z) → 𝕜) ↦
        (⟨q.1, A.chartSymmCLM z q.1 q.2⟩ : TotalSpace Unit A.Fiber))
      (A.chartBaseSet z ×ˢ Set.univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (A.continuous_mk_iff_rankStrata (continuous_fst.comp continuous_subtypeVal) _).2
    fun n ↦ ?_
  rcases eq_or_ne (A.rank z) n with rfl | hn
  · -- On the stratum of `z` this is the inverse of the stratum chart at `z`.
    refine (((A.charts (A.rank z)).localTriv ⟨z, rfl⟩).toOpenPartialHomeomorph.continuousOn_symm
      |>.comp_continuous
      (f := fun q : {q : ↥(A.chartBaseSet z ×ˢ (Set.univ : Set (Fin (A.rank z) → 𝕜))) //
          A.rank q.val.1 = A.rank z} ↦
        ((⟨q.val.val.1, q.property⟩ : {x : X // A.rank x = A.rank z}), q.val.val.2))
      (by fun_prop) fun q ↦ ?_).congr fun q ↦ ?_
    · rw [VectorBundleCore.mem_localTriv_target, ← VectorBundleCore.baseSet_at,
        mem_baseSet_charts_iff]
      exact q.val.property.1
    · simp only [Function.comp_apply, VectorBundleCore.localTriv_symm_fst,
        A.indexAt_eq, chartSymmCLM_of_rank_eq q.property, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, stratumFiberEquiv_symm_apply, Fin.cast_cast,
        Fin.cast_eq_self]
  · -- Points of the chart domain have the rank of `z`, so this stratum is empty.
    exact continuous_iff_continuousAt.2 fun q ↦
      (hn ((rank_eq_of_mem_chartBaseSet q.val.property.1).symm.trans q.property)).elim

variable {Y : Type w} [TopologicalSpace Y]

/-- The vector with constant coordinates `v` in the chart centred at `z` is a continuous section
over the chart domain. -/
theorem continuousOn_mk_chartSymmCLM_const (z : X) (v : Fin (A.rank z) → 𝕜) :
    ContinuousOn (fun x ↦ (⟨x, A.chartSymmCLM z x v⟩ : TotalSpace Unit A.Fiber))
      (A.chartBaseSet z) :=
  (A.continuousOn_mk_chartSymmCLM z).comp (f := fun x ↦ (x, v)) (by fun_prop)
    fun _ hx ↦ ⟨hx, Set.mem_univ _⟩

/-- **Continuity in a chart.** A map into the reconstructed total space of `A` is continuous at
`y₀` exactly when its base map is, and its coordinates in the chart of `A` centred at the base
point over `y₀` are. -/
theorem continuousAt_mk_iff {b : Y → X} {s : ∀ y, A.Fiber (b y)} {y₀ : Y} :
    ContinuousAt (fun y ↦ (⟨b y, s y⟩ : TotalSpace Unit A.Fiber)) y₀ ↔
      ContinuousAt b y₀ ∧ ContinuousAt (fun y ↦ A.chartCLM (b y₀) (b y) (s y)) y₀ := by
  refine ⟨fun h ↦ ⟨A.continuous_proj.continuousAt.comp h,
    (A.continuousAt_chartCLM_apply ⟨b y₀, s y₀⟩).comp_of_eq h rfl⟩, fun ⟨hb, hc⟩ ↦ ?_⟩
  have hU : A.chartBaseSet (b y₀) ∈ 𝓝 (b y₀) :=
    (A.isOpen_chartBaseSet _).mem_nhds (A.mem_chartBaseSet_self _)
  refine (((A.continuousOn_mk_chartSymmCLM (b y₀)).continuousAt
    (prod_mem_nhds hU univ_mem)).comp_of_eq (hb.prodMk hc) rfl).congr ?_
  filter_upwards [hb.preimage_mem_nhds hU] with y hy
  exact congrArg (TotalSpace.mk (b y)) (DFunLike.congr_fun (chartSymmCLM_comp_chartCLM hy) (s y))

section Frames

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {b : Y → X} {y₀ : Y}

/-- Let `b : Y → X` be continuous at `y₀`. A family of operators from a finite-dimensional
coordinate space to the fibres of `A` over `b y` is continuous at `y₀` in the chart of `A` centred
at `b y₀` exactly when it sends the basis vectors to maps into the total space that are continuous
at `y₀`. -/
theorem continuousAt_chartCLM_comp_iff [Finite ι] (hb : ContinuousAt b y₀)
    {φ : ∀ y, (ι → 𝕜) →L[𝕜] A.Fiber (b y)} :
    ContinuousAt (fun y ↦ (A.chartCLM (b y₀) (b y)).comp (φ y)) y₀ ↔
      ∀ i, ContinuousAt
        (fun y ↦ (⟨b y, φ y (Pi.single i 1)⟩ : TotalSpace Unit A.Fiber)) y₀ :=
  TauCeti.continuousAt_pi_clm_iff_apply_single_one.trans <| forall_congr' fun _ ↦
    ((and_iff_right hb).symm.trans continuousAt_mk_iff.symm)

/-- **Continuity of transitions.** Let `φ y` and `ψ y` be operators from coordinate spaces, that of
`φ` being finite-dimensional, to the fibres of `A` over `b y` that send the basis vectors to maps
into the total space continuous at `y₀`. If `ψ y₀` is invertible, then the operators `(ψ y)⁻¹ ∘ φ y`
between coordinate spaces are continuous at `y₀`. -/
theorem continuousAt_inverse_comp [Finite ι]
    {φ : ∀ y, (ι → 𝕜) →L[𝕜] A.Fiber (b y)} {ψ : ∀ y, (κ → 𝕜) →L[𝕜] A.Fiber (b y)}
    (hφ : ∀ i, ContinuousAt
      (fun y ↦ (⟨b y, φ y (Pi.single i 1)⟩ : TotalSpace Unit A.Fiber)) y₀)
    (hψ : ∀ j, ContinuousAt
      (fun y ↦ (⟨b y, ψ y (Pi.single j 1)⟩ : TotalSpace Unit A.Fiber)) y₀)
    (h₀ : (ψ y₀).IsInvertible) : ContinuousAt (fun y ↦ (ψ y).inverse.comp (φ y)) y₀ := by
  obtain _ | ⟨⟨j⟩⟩ := isEmpty_or_nonempty κ
  · exact (continuous_of_const fun _ _ ↦ Subsingleton.elim _ _).continuousAt
  have hb : ContinuousAt b y₀ := (continuousAt_mk_iff.1 (hψ j)).1
  have hU : A.chartBaseSet (b y₀) ∈ 𝓝 (b y₀) :=
    (A.isOpen_chartBaseSet _).mem_nhds (A.mem_chartBaseSet_self _)
  have := h₀.finite_of_pi
  have hψ₀ := (isInvertible_chartCLM (A.mem_chartBaseSet_self (b y₀))).comp h₀
  have hψ' := ((continuousAt_chartCLM_comp_iff hb).2 hψ).pi_clm_inverse hψ₀.bijective
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  refine (hψ'.clm_comp ((continuousAt_chartCLM_comp_iff hb).2 hφ)).congr ?_
  filter_upwards [hb.preimage_mem_nhds hU] with y hy
  exact (isInvertible_chartCLM hy).inverse_comp_comp_comp _ _

/-- Let `φ` be a family of operators from a coordinate space to the fibres of a bundle that sends
the basis vectors to continuous sections. The points over which `φ` is invertible form an open
set. -/
theorem isOpen_setOf_isInvertible {φ : ∀ x, (ι → 𝕜) →L[𝕜] A.Fiber x}
    (hφ : ∀ i, Continuous (fun x ↦ (⟨x, φ x (Pi.single i 1)⟩ : TotalSpace Unit A.Fiber))) :
    IsOpen {x | (φ x).IsInvertible} := by
  refine isOpen_iff_mem_nhds.2 fun x₀ h₀ ↦ ?_
  have := h₀.finite_of_pi
  have := Fintype.ofFinite ι
  -- Read `φ` in the chart at `x₀`, as a family `T` of operators between coordinate spaces.
  let T (x : X) := (A.chartCLM x₀ x).comp (φ x)
  have hT₀ : (T x₀).IsInvertible := (isInvertible_chartCLM (A.mem_chartBaseSet_self x₀)).comp h₀
  have hT : ContinuousAt T x₀ := (continuousAt_chartCLM_comp_iff (b := id) continuousAt_id).2
    fun i ↦ (hφ i).continuousAt
  have hev : ∀ᶠ x in 𝓝 x₀, (T x).IsInvertible :=
    hT.eventually_isInvertible_pi_clm hT₀.bijective
  filter_upwards [hev, (A.isOpen_chartBaseSet x₀).mem_nhds (A.mem_chartBaseSet_self x₀)]
    with x hx hxU
  exact ((ContinuousLinearMap.isInvertible_comp_iff_of_injective_left
    (bijective_chartCLM hxU).injective).1 hx).1

end Frames

/-! ### Operators in charts -/

variable {C D : FiniteRankAtlas 𝕜 X}

/-- The expression of an operator between the fibres of `A` and `D` over `x` in the charts centred
at `z`. It is linear in the operator. -/
def inChartCoordinates (z x : X) : (A.Fiber x →L[𝕜] D.Fiber x) →ₗ[𝕜]
    ((Fin (A.rank z) → 𝕜) →L[𝕜] (Fin (D.rank z) → 𝕜)) where
  toFun T := (D.chartCLM z x).comp (T.comp (A.chartSymmCLM z x))
  map_add' S T := by rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  map_smul' c T := by
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, RingHom.id_apply]

/-- The expression of `T` in the charts at `z` is its composite with the inverse chart coordinates
of the source and the chart coordinates of the target. -/
theorem inChartCoordinates_def (z x : X) (T : A.Fiber x →L[𝕜] D.Fiber x) :
    inChartCoordinates z x T = (D.chartCLM z x).comp (T.comp (A.chartSymmCLM z x)) := (rfl)

/-- The expression of `T` in the charts at `z` sends a coordinate vector to the coordinates of the
image under `T` of the vector with these coordinates. -/
@[simp] theorem inChartCoordinates_apply (z x : X) (T : A.Fiber x →L[𝕜] D.Fiber x)
    (v : Fin (A.rank z) → 𝕜) :
    inChartCoordinates z x T v = D.chartCLM z x (T (A.chartSymmCLM z x v)) := (rfl)

/-- Over the chart domain, the identity is expressed by the identity. -/
@[simp] theorem inChartCoordinates_id {z x : X} (hx : x ∈ A.chartBaseSet z) :
    inChartCoordinates z x (ContinuousLinearMap.id 𝕜 (A.Fiber x)) = ContinuousLinearMap.id 𝕜 _ := by
  rw [inChartCoordinates_def, ContinuousLinearMap.id_comp, chartCLM_comp_chartSymmCLM hx]

/-- Over the chart domain of the target, reading the values of the expression of an operator in
charts back into the fibre recovers the operator on the vectors with the given coordinates. -/
theorem chartSymmCLM_comp_inChartCoordinates {z x : X} (hx : x ∈ D.chartBaseSet z)
    (T : A.Fiber x →L[𝕜] D.Fiber x) :
    (D.chartSymmCLM z x).comp (inChartCoordinates z x T) = T.comp (A.chartSymmCLM z x) := by
  rw [inChartCoordinates_def, ← ContinuousLinearMap.comp_assoc, chartSymmCLM_comp_chartCLM hx,
    ContinuousLinearMap.id_comp]

/-- Over the chart domain of the middle bundle, the expression of a composite in charts is the
composite of the expressions. -/
theorem inChartCoordinates_comp {z x : X} (hx : x ∈ D.chartBaseSet z)
    (S : D.Fiber x →L[𝕜] C.Fiber x) (T : A.Fiber x →L[𝕜] D.Fiber x) :
    inChartCoordinates z x (S.comp T) =
      (inChartCoordinates z x S).comp (inChartCoordinates z x T) := by
  rw [inChartCoordinates_def z x S, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    chartSymmCLM_comp_inChartCoordinates hx, inChartCoordinates_def, ContinuousLinearMap.comp_assoc]

/-- Over the chart domain, the expression of an operator in charts maps the coordinates of a
vector to those of its image. -/
theorem inChartCoordinates_comp_chartCLM {z x : X} (hx : x ∈ A.chartBaseSet z)
    (T : A.Fiber x →L[𝕜] D.Fiber x) :
    (inChartCoordinates z x T).comp (A.chartCLM z x) = (D.chartCLM z x).comp T := by
  rw [inChartCoordinates_def, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    chartSymmCLM_comp_chartCLM hx, ContinuousLinearMap.comp_id]

/-- Over the chart domain, the expression of an operator in charts is the only operator between the
coordinate spaces that maps the coordinates of each vector to those of its image. -/
theorem inChartCoordinates_eq_iff {z x : X} (hx : x ∈ A.chartBaseSet z)
    {T : A.Fiber x →L[𝕜] D.Fiber x} {S : (Fin (A.rank z) → 𝕜) →L[𝕜] (Fin (D.rank z) → 𝕜)} :
    inChartCoordinates z x T = S ↔ (D.chartCLM z x).comp T = S.comp (A.chartCLM z x) := by
  refine ⟨fun h ↦ h ▸ (inChartCoordinates_comp_chartCLM hx T).symm, fun h ↦ ?_⟩
  rw [inChartCoordinates_def, ← ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.comp_assoc,
    chartCLM_comp_chartSymmCLM hx, ContinuousLinearMap.comp_id]

/-- Over the chart domains, an operator between the fibres is bijective exactly when its
expression in charts is. -/
theorem bijective_inChartCoordinates_iff {z x : X} (hA : x ∈ A.chartBaseSet z)
    (hD : x ∈ D.chartBaseSet z) (T : A.Fiber x →L[𝕜] D.Fiber x) :
    Function.Bijective (inChartCoordinates z x T) ↔ Function.Bijective T := by
  rw [inChartCoordinates_def, ContinuousLinearMap.coe_comp, (bijective_chartCLM hD).of_comp_iff',
    ContinuousLinearMap.coe_comp, (isInvertible_chartSymmCLM hA).bijective.of_comp_iff]

/-- **Local matrix criterion for bundle maps.** Continuous linear maps between the fibres of two
atlases induce a continuous map of total spaces exactly when, near each point `z`, they are given
in the charts at `z` by a family of matrices continuous at `z`. -/
theorem continuous_totalSpaceMap_iff {φ : ∀ x, A.Fiber x →L[𝕜] D.Fiber x} :
    Continuous (fun p : TotalSpace Unit A.Fiber ↦
        (⟨p.proj, φ p.proj p.snd⟩ : TotalSpace Unit D.Fiber)) ↔
      ∀ z, ∃ T : X → (Fin (A.rank z) → 𝕜) →L[𝕜] (Fin (D.rank z) → 𝕜), ContinuousAt T z ∧
        ∀ᶠ x in 𝓝 z, (D.chartCLM z x).comp (φ x) = (T x).comp (A.chartCLM z x) := by
  refine ⟨fun hφ z ↦ ?_, fun h ↦ continuous_iff_continuousAt.2 fun p ↦ ?_⟩
  · have hU : A.chartBaseSet z ∈ 𝓝 z :=
      (A.isOpen_chartBaseSet z).mem_nhds (A.mem_chartBaseSet_self z)
    refine ⟨fun x ↦ inChartCoordinates z x (φ x), ?_, ?_⟩
    · classical
      refine (continuousAt_chartCLM_comp_iff continuousAt_id).2 fun k ↦ ?_
      exact hφ.continuousAt.comp (f := fun x ↦
        (⟨x, A.chartSymmCLM z x (Pi.single k 1)⟩ : TotalSpace Unit A.Fiber)) <|
        (A.continuousOn_mk_chartSymmCLM_const z _).continuousAt hU
    · filter_upwards [hU] with x hx
      exact (inChartCoordinates_comp_chartCLM hx (φ x)).symm
  · obtain ⟨T, hT, hev⟩ := h p.proj
    refine continuousAt_mk_iff.2 ⟨A.continuous_proj.continuousAt, ?_⟩
    refine ((hT.comp A.continuous_proj.continuousAt).clm_apply
      (A.continuousAt_chartCLM_apply p)).congr ?_
    filter_upwards [(A.continuous_proj.tendsto p).eventually hev] with q hq
    exact (DFunLike.congr_fun hq q.snd).symm

/-- Continuous linear maps between the fibres of two atlases that are given, near each point `z`,
by the single matrix `φ z` in the charts at `z` induce a continuous map of total spaces. -/
theorem continuous_totalSpaceMap_of_chart {φ : ∀ x, A.Fiber x →L[𝕜] D.Fiber x}
    (h : ∀ z, ∀ᶠ x in 𝓝 z, (D.chartCLM z x).comp (φ x) =
      (φ z : (Fin (A.rank z) → 𝕜) →L[𝕜] (Fin (D.rank z) → 𝕜)).comp (A.chartCLM z x)) :
    Continuous fun p : TotalSpace Unit A.Fiber ↦
      (⟨p.proj, φ p.proj p.snd⟩ : TotalSpace Unit D.Fiber) :=
  continuous_totalSpaceMap_iff.2 fun z ↦ ⟨fun _ ↦ φ z, continuousAt_const, h z⟩

/-- Near each point `z`, an atlas morphism is given in the charts at `z` by a family of matrices
continuous at `z`. -/
theorem Hom.exists_continuousAt_chartCLM_comp (f : A ⟶ D) (z : X) :
    ∃ T : X → (Fin (A.rank z) → 𝕜) →L[𝕜] (Fin (D.rank z) → 𝕜), ContinuousAt T z ∧
      ∀ᶠ x in 𝓝 z, (D.chartCLM z x).comp (f.fiberCLM x) = (T x).comp (A.chartCLM z x) :=
  continuous_totalSpaceMap_iff.1
    (f.continuous_totalSpaceMap.congr fun p ↦ by rw [Hom.fiberCLM_apply]) z

/-- The points over which an atlas morphism is bijective on the fibre form an open set. -/
theorem isOpen_setOf_bijective_fiberMap (f : A ⟶ D) :
    IsOpen {x | Function.Bijective (f.fiberMap x)} := by
  refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
  obtain ⟨T, hT, hev⟩ := f.exists_continuousAt_chartCLM_comp z
  -- Over the chart domains at `z`, `T x` is the expression of the fibre map.
  have h : ∀ᶠ x in 𝓝 z, Function.Bijective (T x) ↔ Function.Bijective (f.fiberMap x) := by
    filter_upwards [hev, (A.isOpen_chartBaseSet z).mem_nhds (A.mem_chartBaseSet_self z),
      (D.isOpen_chartBaseSet z).mem_nhds (D.mem_chartBaseSet_self z)] with x hx hA hD
    rw [← (inChartCoordinates_eq_iff hA).2 hx, bijective_inChartCoordinates_iff hA hD,
      ← f.coe_fiberCLM, ContinuousLinearMap.coe_coe]
  filter_upwards [h, hT.eventually_isInvertible_pi_clm (h.self_of_nhds.2 hz)] with x hx hTx
  exact hx.1 hTx.bijective

/-- Over a compact base `X`, a morphism over `X × T` between pullbacks from `X` restricts to an
isomorphism on the slices `X × {t}` for an open set of parameters `t`. -/
theorem isOpen_setOf_isIso_sliceHom [CompactSpace X] {T : Type*} [TopologicalSpace T]
    (ψ : A.pullback (ContinuousMap.fst : C(X × T, X)) ⟶ D.pullback ContinuousMap.fst) :
    IsOpen {t | IsIso (sliceHom t ψ)} := by
  simp only [isIso_iff_bijective, fiberMap_sliceHom]
  -- The fibres of the pullbacks over `(x, t)` are those of `A` and `D` over `x` by unfolding
  -- `pullback`, so the lemma on bijective fibre maps is applied by unification.
  exact isOpen_forall_prodMk_mem continuous_id
    ((isOpen_setOf_bijective_fiberMap ψ).preimage continuous_swap)

/-- Over a compact base, `f + t g` is an isomorphism for an open set of scalars `t`. -/
theorem isOpen_setOf_isIso_add_smul [CompactSpace X] (f g : A ⟶ D) :
    IsOpen {t : 𝕜 | IsIso (f + algebraMap 𝕜 C(X, 𝕜) t • g)} := by
  -- The maps `f + t g` are the slices of a bundle map over `X × 𝕜`.
  let ψ : A.pullback (ContinuousMap.fst : C(X × 𝕜, X)) ⟶ D.pullback ContinuousMap.fst :=
    pullbackMap .fst f + (.snd : C(X × 𝕜, 𝕜)) • pullbackMap .fst g
  have h (t : 𝕜) : sliceHom t ψ = f + algebraMap 𝕜 C(X, 𝕜) t • g := by
    have ht : (.snd : C(X × 𝕜, 𝕜)).comp ((ContinuousMap.id X).prodMk (.const X t)) =
        algebraMap 𝕜 C(X, 𝕜) t := by
      ext x
      simp
    rw [map_add, sliceHom_smul, sliceHom_pullbackMap, sliceHom_pullbackMap, ht]
  simpa only [h] using isOpen_setOf_isIso_sliceHom ψ

/-- The isomorphism of atlases with the continuous linear fibre isomorphisms `e x`, when these form
a continuous map of total spaces. Continuity of the inverse is automatic. This is the variable-rank
form of `TauCeti.FiniteRankBundleCore.isoOfContinuousEquiv`. -/
def isoOfContinuousEquiv (e : ∀ x, A.Fiber x ≃L[𝕜] D.Fiber x)
    (h : Continuous fun p : TotalSpace Unit A.Fiber ↦
      (⟨p.proj, e p.proj p.snd⟩ : TotalSpace Unit D.Fiber)) : A ≅ D :=
  isoMk (fun x ↦ (e x).toLinearEquiv) h
    ((continuous_inv_of_bijective ⟨fun x ↦ (e x).toLinearEquiv.toLinearMap, h⟩
      fun x ↦ (e x).bijective).congr fun p ↦ congrArg (TotalSpace.mk p.proj)
        ((LinearEquiv.ofBijective _ _).symm_apply_eq.2 ((e p.proj).apply_symm_apply p.snd).symm))

/-- The isomorphism `isoOfContinuousEquiv e h` is `e x` on the fibre over `x`. -/
@[simp] theorem fiberCLM_isoOfContinuousEquiv_hom (e : ∀ x, A.Fiber x ≃L[𝕜] D.Fiber x) (h) (x : X) :
    (isoOfContinuousEquiv e h).hom.fiberCLM x = e x :=
  ContinuousLinearMap.ext fun v ↦ (Hom.fiberCLM_apply _ x v).trans
    (LinearMap.congr_fun (fiberMap_isoMk_hom (fun x ↦ (e x).toLinearEquiv) _ _ x) v)

/-- The inverse of `isoOfContinuousEquiv e h` is the inverse of `e x` on the fibre over `x`. -/
@[simp] theorem fiberCLM_isoOfContinuousEquiv_inv (e : ∀ x, A.Fiber x ≃L[𝕜] D.Fiber x) (h) (x : X) :
    (isoOfContinuousEquiv e h).inv.fiberCLM x = (e x).symm :=
  ContinuousLinearMap.ext fun v ↦ (Hom.fiberCLM_apply _ x v).trans
    (LinearMap.congr_fun (fiberMap_isoMk_inv (fun x ↦ (e x).toLinearEquiv) _ _ x) v)

/-- The isomorphism of atlases with the continuous linear fibre isomorphisms `e x`, when near each
point `z` these are given in the charts at `z` by the single matrix `e z`. This is the
variable-rank form of `TauCeti.FiniteRankBundleCore.constIso`. -/
def isoOfChart (e : ∀ x, A.Fiber x ≃L[𝕜] D.Fiber x)
    (h : ∀ z, ∀ᶠ x in 𝓝 z, (D.chartCLM z x).comp (e x : A.Fiber x →L[𝕜] D.Fiber x) =
      (e z : (Fin (A.rank z) → 𝕜) →L[𝕜] (Fin (D.rank z) → 𝕜)).comp (A.chartCLM z x)) :
    A ≅ D :=
  isoOfContinuousEquiv e <|
    continuous_totalSpaceMap_of_chart (φ := fun x ↦ (e x : A.Fiber x →L[𝕜] D.Fiber x)) h

/-- The isomorphism `isoOfChart e h` is `e x` on the fibre over `x`. -/
@[simp] theorem fiberCLM_isoOfChart_hom (e : ∀ x, A.Fiber x ≃L[𝕜] D.Fiber x) (h) (x : X) :
    (isoOfChart e h).hom.fiberCLM x = e x :=
  fiberCLM_isoOfContinuousEquiv_hom e _ x

/-- The inverse of `isoOfChart e h` is the inverse of `e x` on the fibre over `x`. -/
@[simp] theorem fiberCLM_isoOfChart_inv (e : ∀ x, A.Fiber x ≃L[𝕜] D.Fiber x) (h) (x : X) :
    (isoOfChart e h).inv.fiberCLM x = (e x).symm :=
  fiberCLM_isoOfContinuousEquiv_inv e _ x

/-! ### Charts of trivial and pulled-back atlases -/

/-- The chart coordinates of a trivial atlas only reindex the fibre. -/
theorem chartCLM_trivial (r : LocallyConstant X ℕ) {z x : X} (h : r x = r z) :
    (trivial 𝕜 X r).chartCLM z x =
      ((trivial 𝕜 X r).stratumFiberEquiv h : (trivial 𝕜 X r).Fiber x →L[𝕜] (Fin (r z) → 𝕜)) :=
  (chartCLM_of_rank_eq h).trans (ContinuousLinearMap.id_comp _)

/-- The inverse chart coordinates of a trivial atlas only reindex the fibre. -/
theorem chartSymmCLM_trivial (r : LocallyConstant X ℕ) {z x : X} (h : r x = r z) :
    (trivial 𝕜 X r).chartSymmCLM z x =
      (((trivial 𝕜 X r).stratumFiberEquiv h).symm :
        (Fin (r z) → 𝕜) →L[𝕜] (trivial 𝕜 X r).Fiber x) :=
  (chartSymmCLM_of_rank_eq h).trans (ContinuousLinearMap.comp_id _)

/-- The chart coordinates of the trivial line bundle are the identity. -/
@[simp] theorem chartCLM_trivial_one (z x : X) :
    (trivial 𝕜 X 1).chartCLM z x = ContinuousLinearMap.id 𝕜 (Fin 1 → 𝕜) :=
  (chartCLM_trivial 1 rfl).trans <| ContinuousLinearMap.ext fun v ↦ funext fun i ↦
    ((trivial 𝕜 X 1).stratumFiberEquiv_apply rfl v i).trans (congrArg v (Fin.ext rfl))

/-- The inverse chart coordinates of the trivial line bundle are the identity. -/
@[simp] theorem chartSymmCLM_trivial_one (z x : X) :
    (trivial 𝕜 X 1).chartSymmCLM z x = ContinuousLinearMap.id 𝕜 (Fin 1 → 𝕜) :=
  (chartSymmCLM_trivial 1 rfl).trans <| ContinuousLinearMap.ext fun v ↦ funext fun i ↦
    ((trivial 𝕜 X 1).stratumFiberEquiv_symm_apply rfl v i).trans (congrArg v (Fin.ext rfl))

/-- The reindexing of the fibre of a pulled-back atlas is the reindexing of the fibre of the
original atlas at the image point. -/
theorem stratumFiberEquiv_pullback (A : FiniteRankAtlas 𝕜 Y) (f : C(X, Y)) {x : X} {n : ℕ}
    (h : A.rank (f x) = n) : (A.pullback f).stratumFiberEquiv h = A.stratumFiberEquiv h :=
  ContinuousLinearEquiv.ext <| funext fun v ↦ funext fun i ↦
    ((A.pullback f).stratumFiberEquiv_apply h v i).trans (A.stratumFiberEquiv_apply h v i).symm

/-- The chart coordinates of a pulled-back atlas are the chart coordinates of the original atlas
at the image points. -/
@[simp] theorem chartCLM_pullback (A : FiniteRankAtlas 𝕜 Y) (f : C(X, Y)) (z x : X) :
    (A.pullback f).chartCLM z x = A.chartCLM (f z) (f x) := by
  by_cases h : A.rank (f x) = A.rank (f z)
  · rw [chartCLM_of_rank_eq (A := A.pullback f) h, chartCLM_of_rank_eq h]
    -- The stratum cores of `A.pullback f` are by definition the pullbacks of those of `A`
    -- (`stratumCore_pullback`), so their transitions are those of `A` at the image points.
    exact congrArg₂ ContinuousLinearMap.comp
      ((A.stratumCore (A.rank (f z))).coordChange_pullback
        (f.restrictPreimage {y | A.rank y = A.rank (f z)}) ⟨x, h⟩ ⟨z, rfl⟩ ⟨x, h⟩)
      (congrArg ContinuousLinearEquiv.toContinuousLinearMap (stratumFiberEquiv_pullback A f h))
  · -- Both sides vanish; the two zero maps have the same type after unfolding `pullback`.
    exact (chartCLM_of_rank_ne (A := A.pullback f) h).trans (chartCLM_of_rank_ne h).symm

/-- The inverse chart coordinates of a pulled-back atlas are the inverse chart coordinates of the
original atlas at the image points. -/
@[simp] theorem chartSymmCLM_pullback (A : FiniteRankAtlas 𝕜 Y) (f : C(X, Y)) (z x : X) :
    (A.pullback f).chartSymmCLM z x = A.chartSymmCLM (f z) (f x) := by
  by_cases h : A.rank (f x) = A.rank (f z)
  · rw [chartSymmCLM_of_rank_eq (A := A.pullback f) h, chartSymmCLM_of_rank_eq h]
    -- As for `chartCLM_pullback`, by `stratumCore_pullback` and `coordChange_pullback`.
    exact congrArg₂ ContinuousLinearMap.comp
      (congrArg (fun e ↦ ContinuousLinearEquiv.toContinuousLinearMap e.symm)
        (stratumFiberEquiv_pullback A f h))
      ((A.stratumCore (A.rank (f z))).coordChange_pullback
        (f.restrictPreimage {y | A.rank y = A.rank (f z)}) ⟨z, rfl⟩ ⟨x, h⟩ ⟨x, h⟩)
  · -- Both sides vanish, as for `chartCLM_pullback`.
    exact (chartSymmCLM_of_rank_ne (A := A.pullback f) h).trans (chartSymmCLM_of_rank_ne h).symm

/-- The vector with constant coordinates `v` in the chart of `A` at `z` is a continuous section of
the pullback of `A` along `f`, over the points that `f` maps to the chart domain. -/
theorem continuousOn_mk_pullback_chartSymmCLM_const (A : FiniteRankAtlas 𝕜 Y) (f : C(X, Y)) (z : Y)
    (v : Fin (A.rank z) → 𝕜) :
    ContinuousOn (fun x ↦ (⟨x, A.chartSymmCLM z (f x) v⟩ : TotalSpace Unit (A.pullback f).Fiber))
      (f ⁻¹' A.chartBaseSet z) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (A.continuous_mk_pullback_iff f continuous_subtypeVal fun x ↦
    A.chartSymmCLM z (f x.val) v).2 ?_
  exact (A.continuousOn_mk_chartSymmCLM_const z v).comp_continuous
    (f := fun x : f ⁻¹' A.chartBaseSet z ↦ f x.val) (by fun_prop) fun x ↦ x.property

/-- Let `φ x` be operators between the fibres of `A` and `D` over `f x` that form a bundle map `a`
between the pullbacks along `f`. Their expressions in the charts of `A` and `D` centred at `z` are
continuous over the points that `f` maps to the chart domains. -/
theorem continuousOn_inChartCoordinates_of_pullback {A D : FiniteRankAtlas 𝕜 Y} (f : C(X, Y))
    {φ : ∀ x, A.Fiber (f x) →L[𝕜] D.Fiber (f x)} (a : A.pullback f ⟶ D.pullback f)
    (ha : ∀ x, a.fiberMap x = (φ x).toLinearMap) (z : Y) :
    ContinuousOn (fun x ↦ inChartCoordinates z (f x) (φ x))
      (f ⁻¹' (A.chartBaseSet z ∩ D.chartBaseSet z)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_pi_clm_iff_apply_single_one.2 fun k ↦ ?_
  -- Apply `a` to the section of `A` that is the `k`th basis vector in the chart at `z`.
  have hA := continuousOn_iff_continuous_domRestrict.1 <|
    (A.continuousOn_mk_pullback_chartSymmCLM_const f z (Pi.single k 1)).mono
      (t := f ⁻¹' (A.chartBaseSet z ∩ D.chartBaseSet z)) fun _ hx ↦ hx.1
  have hD : Continuous fun x : ↥(f ⁻¹' (A.chartBaseSet z ∩ D.chartBaseSet z)) ↦
      (⟨f x, φ x (A.chartSymmCLM z (f x) (Pi.single k 1))⟩ : TotalSpace Unit D.Fiber) :=
    -- The fibres of the pullbacks over `x` are those of `A` and `D` over `f x` only by unfolding
    -- `pullback`, so the two lemmas are applied by unification.
    ((D.continuous_pullbackLift f).comp (a.continuous_totalSpaceMap.comp hA)).congr fun x ↦
      (D.pullbackLift_mk f x _).trans <|
        congrArg (TotalSpace.mk (f x)) (LinearMap.congr_fun (ha x) _)
  exact (D.continuousOn_chartCLM_apply z).comp_continuous hD fun x ↦ x.property.2

end TauCeti.FiniteRankAtlas
