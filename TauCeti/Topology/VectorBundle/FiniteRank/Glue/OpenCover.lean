/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Pullback

/-!
# Gluing finite-rank bundle cores over two open sets

Two point-indexed finite-rank cores over open sets covering the base glue along
an isomorphism over their overlap. The glued chart at a point is the original
left chart when the point belongs to the left open set, and the original right
chart otherwise. Mixed chart transitions read the overlap isomorphism in the
two original charts. The restriction isomorphisms recover both original cores
on their full open sets, and their comparison recovers the prescribed overlap
isomorphism.

The construction works over an arbitrary nontrivially normed field. It uses a
fixed common rank, including rank zero and an empty overlap.
-/

public section

noncomputable section

open Bundle CategoryTheory Set TopologicalSpace VectorBundleCore

namespace TopologicalSpace.Opens

variable {B : Type*} [TopologicalSpace B]

/-- The inclusion of an open intersection into its first open set. -/
abbrev infLELeftContinuousMap (U V : Opens B) : C(↥(U ⊓ V), U) :=
  ContinuousMap.inclusion inter_subset_left

/-- The inclusion of an open intersection into its second open set. -/
abbrev infLERightContinuousMap (U V : Opens B) : C(↥(U ⊓ V), V) :=
  ContinuousMap.inclusion inter_subset_right

end TopologicalSpace.Opens

namespace TauCeti.FiniteRankBundleCore

variable {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]

/-- Bundle data on a two-set open cover with an isomorphism on the actual overlap. -/
structure OpenCoverData (𝕜 B : Type*) [NontriviallyNormedField 𝕜] [TopologicalSpace B] where
  /-- The first open set of the cover. -/
  left : Opens B
  /-- The second open set of the cover. -/
  right : Opens B
  /-- Every point lies in at least one of the two open sets. -/
  covers : left ⊔ right = ⊤
  /-- The original finite-rank core over the first open set. -/
  leftCore : FiniteRankBundleCore 𝕜 left
  /-- The original finite-rank core over the second open set. -/
  rightCore : FiniteRankBundleCore 𝕜 right
  /-- The two local cores have a common rank, even when the overlap is empty. -/
  rank_eq : leftCore.rank = rightCore.rank
  /-- The overlap isomorphism between the actual pullbacks of the two cores. -/
  overlapIso : leftCore.pullback (Opens.infLELeftContinuousMap left right) ≅
    rightCore.pullback (Opens.infLERightContinuousMap left right)

namespace OpenCoverData

variable (D : OpenCoverData 𝕜 B)

/-- The model fibre used in the original left charts and the glued charts. -/
abbrev LeftModel := Fin D.leftCore.rank → 𝕜

/-- The model fibre used in the original right charts. -/
abbrev RightModel := Fin D.rightCore.rank → 𝕜

private abbrev Label := D.left ⊕ D.right

/-- Reindex the right coordinates so every chart has the same model fibre. -/
def rightModelEquiv : D.RightModel ≃L[𝕜] D.LeftModel :=
  rankCongr 𝕜 D.rank_eq.symm

/-- Reindexing a right coordinate reads the corresponding coordinate of the original model. -/
@[simp] theorem rightModelEquiv_apply (v : D.RightModel) (i : Fin D.leftCore.rank) :
    D.rightModelEquiv v i = v (Fin.cast D.rank_eq i) :=
  rankCongr_apply 𝕜 D.rank_eq.symm v i

private def base : D.Label → Set B
  | .inl i => Subtype.val '' D.leftCore.core.baseSet i
  | .inr i => Subtype.val '' D.rightCore.core.baseSet i

private theorem isOpen_base (i : D.Label) : IsOpen (D.base i) := by
  cases i with
  | inl i => exact D.left.isOpen.isOpenMap_subtypeVal _ (D.leftCore.core.isOpen_baseSet i)
  | inr i => exact D.right.isOpen.isOpenMap_subtypeVal _ (D.rightCore.core.isOpen_baseSet i)

private theorem mem_left {i : D.left} {x : B} (h : x ∈ D.base (.inl i)) : x ∈ D.left := by
  rcases h with ⟨y, _, rfl⟩
  exact y.property

private theorem mem_right {i : D.right} {x : B} (h : x ∈ D.base (.inr i)) : x ∈ D.right := by
  rcases h with ⟨y, _, rfl⟩
  exact y.property

private theorem left_chart {i : D.left} {x : B} (h : x ∈ D.base (.inl i)) :
    (⟨x, D.mem_left h⟩ : D.left) ∈ D.leftCore.core.baseSet i := by
  rcases h with ⟨y, hy, rfl⟩
  exact hy

private theorem right_chart {i : D.right} {x : B} (h : x ∈ D.base (.inr i)) :
    (⟨x, D.mem_right h⟩ : D.right) ∈ D.rightCore.core.baseSet i := by
  rcases h with ⟨y, hy, rfl⟩
  exact hy

private def selected (x : B) : D.Label := by
  classical
  exact if hx : x ∈ D.left then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, by
    have h : x ∈ D.left ⊔ D.right := D.covers ▸ (show x ∈ (⊤ : Opens B) by trivial)
    exact (show x ∈ D.left ∨ x ∈ D.right from h).resolve_left hx⟩

private theorem self_mem (x : B) : x ∈ D.base (D.selected x) := by
  classical
  unfold selected
  split
  next h => exact ⟨⟨x, h⟩, D.leftCore.mem_baseSet_self _, rfl⟩
  next h => exact ⟨⟨x, _⟩, D.rightCore.mem_baseSet_self _, rfl⟩

private def overlapEquiv (x : ↥(D.left ⊓ D.right)) : D.LeftModel ≃L[𝕜] D.RightModel :=
  ContinuousLinearEquiv.ofContinuousLinearMap (D.overlapIso.hom.fiberMap x)
    (D.overlapIso.inv.fiberMap x)
    (ContinuousLinearMap.ext (D.overlapIso.fiberMap_inv_hom_id_apply x))
    (ContinuousLinearMap.ext (D.overlapIso.fiberMap_hom_inv_id_apply x))

private theorem overlapEquiv_apply (x : ↥(D.left ⊓ D.right)) (v : D.LeftModel) :
    D.overlapEquiv x v = D.overlapIso.hom.fiberMap x v := by
  rw [overlapEquiv, ContinuousLinearEquiv.coe_ofContinuousLinearMap]

private theorem overlapEquiv_symm_apply (x : ↥(D.left ⊓ D.right)) (v : D.RightModel) :
    (D.overlapEquiv x).symm v = D.overlapIso.inv.fiberMap x v := by
  rw [overlapEquiv, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap]

private def leftRead (i : D.left) (x : B) (h : x ∈ D.base (.inl i)) :
    D.LeftModel ≃L[𝕜] D.LeftModel :=
  (D.leftCore.core.localTriv i).coordChangeL 𝕜 (D.leftCore.core.localTriv ⟨x, D.mem_left h⟩)
    ⟨x, D.mem_left h⟩

private theorem leftRead_apply (i : D.left) (x : B) (h : x ∈ D.base (.inl i))
    (v : D.LeftModel) :
    D.leftRead i x h v = D.leftCore.core.coordChange i ⟨x, D.mem_left h⟩ ⟨x, D.mem_left h⟩ v :=
  D.leftCore.core.localTriv_coordChange_eq _ _
    ⟨D.left_chart h, D.leftCore.mem_baseSet_self _⟩ v

private theorem leftRead_symm_apply (i : D.left) (x : B) (h : x ∈ D.base (.inl i))
    (v : D.LeftModel) :
    (D.leftRead i x h).symm v =
      D.leftCore.core.coordChange ⟨x, D.mem_left h⟩ i ⟨x, D.mem_left h⟩ v := by
  have hh := D.leftCore.mem_baseSet_self (⟨x, D.mem_left h⟩ : D.left)
  rw [leftRead, Trivialization.symm_coordChangeL _ _ ⟨hh, D.left_chart h⟩]
  exact D.leftCore.core.localTriv_coordChange_eq _ _ ⟨hh, D.left_chart h⟩ v

private def rightRead (i : D.right) (x : B) (h : x ∈ D.base (.inr i)) :
    D.LeftModel ≃L[𝕜] D.RightModel :=
  D.rightModelEquiv.symm.trans ((D.rightCore.core.localTriv i).coordChangeL 𝕜
    (D.rightCore.core.localTriv ⟨x, D.mem_right h⟩) ⟨x, D.mem_right h⟩)

private theorem rightRead_apply (i : D.right) (x : B) (h : x ∈ D.base (.inr i))
    (v : D.LeftModel) :
    D.rightRead i x h v =
      D.rightCore.core.coordChange i ⟨x, D.mem_right h⟩ ⟨x, D.mem_right h⟩
        (D.rightModelEquiv.symm v) :=
  D.rightCore.core.localTriv_coordChange_eq _ _
    ⟨D.right_chart h, D.rightCore.mem_baseSet_self _⟩ (D.rightModelEquiv.symm v)

private theorem rightRead_symm_apply (i : D.right) (x : B) (h : x ∈ D.base (.inr i))
    (v : D.RightModel) :
    (D.rightRead i x h).symm v =
      D.rightModelEquiv
        (D.rightCore.core.coordChange ⟨x, D.mem_right h⟩ i ⟨x, D.mem_right h⟩ v) := by
  have hh := D.rightCore.mem_baseSet_self (⟨x, D.mem_right h⟩ : D.right)
  rw [rightRead, ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_symm,
    Trivialization.symm_coordChangeL _ _ ⟨hh, D.right_chart h⟩,
    D.rightCore.core.localTriv_coordChange_eq _ _ ⟨hh, D.right_chart h⟩]

private def read : ∀ i : D.Label, ∀ x : B, x ∈ D.base i → D.LeftModel ≃L[𝕜] D.LeftModel
  | .inl i, x, h => D.leftRead i x h
  | .inr i, x, h => by
    classical
    exact if hx : x ∈ D.left then
      (D.rightRead i x h).trans (D.overlapEquiv ⟨x, hx, D.mem_right h⟩).symm
    else (D.rightRead i x h).trans D.rightModelEquiv

private def onOverlap (i j : D.Label) (x : B) (hi : x ∈ D.base i) (hj : x ∈ D.base j) :
    D.LeftModel ≃L[𝕜] D.LeftModel :=
  (D.read i x hi).trans (D.read j x hj).symm

private def transfer (i j : D.Label) (x : B) : D.LeftModel →L[𝕜] D.LeftModel := by
  classical
  exact if h : x ∈ D.base i ∩ D.base j then
    (D.onOverlap i j x h.left h.right).toContinuousLinearMap else 0

private theorem transfer_apply {i j : D.Label} {x : B}
    (hi : x ∈ D.base i) (hj : x ∈ D.base j) (v : D.LeftModel) :
    D.transfer i j x v = (D.read j x hj).symm (D.read i x hi v) := by
  classical
  simp [transfer, show x ∈ D.base i ∩ D.base j from ⟨hi,hj⟩, onOverlap]

private theorem transfer_self {i : D.Label} {x : B} (hx : x ∈ D.base i) (v : D.LeftModel) :
    D.transfer i i x v = v := by
  rw [D.transfer_apply hx hx, ContinuousLinearEquiv.symm_apply_apply]

private theorem transfer_comp {i j k : D.Label} {x : B}
    (h : x ∈ D.base i ∩ D.base j ∩ D.base k) (v : D.LeftModel) :
    D.transfer j k x (D.transfer i j x v) = D.transfer i k x v := by
  rw [D.transfer_apply h.left.left h.left.right, D.transfer_apply h.left.right h.right,
    D.transfer_apply h.left.left h.right,
    ContinuousLinearEquiv.apply_symm_apply]

private theorem transfer_compatible {i i' j j' : D.Label} {x : B}
    (hi : x ∈ D.base i) (hi' : x ∈ D.base i')
    (hj : x ∈ D.base j) (hj' : x ∈ D.base j') (v : D.LeftModel) :
    D.transfer j j' x (D.transfer i j x v) = D.transfer i' j' x (D.transfer i i' x v) := by
  rw [D.transfer_comp ⟨⟨hi, hj⟩, hj'⟩, D.transfer_comp ⟨⟨hi, hi'⟩, hj'⟩]

private theorem transfer_left_left {i j : D.left} {x : B}
    (hi : x ∈ D.base (.inl i)) (hj : x ∈ D.base (.inl j)) (v : D.LeftModel) :
    D.transfer (.inl i) (.inl j) x v = D.leftCore.core.coordChange i j ⟨x, D.mem_left hi⟩ v := by
  rw [D.transfer_apply hi hj]
  simp only [read, D.leftRead_apply, D.leftRead_symm_apply]
  exact D.leftCore.core.coordChange_comp i _ j _ ⟨⟨D.left_chart hi, D.leftCore.mem_baseSet_self _⟩,
    D.left_chart hj⟩ v

private theorem transfer_right_right {i j : D.right} {x : B}
    (hi : x ∈ D.base (.inr i)) (hj : x ∈ D.base (.inr j)) (v : D.LeftModel) :
    D.transfer (.inr i) (.inr j) x v =
      D.rightModelEquiv
        (D.rightCore.core.coordChange i j ⟨x, D.mem_right hi⟩ (D.rightModelEquiv.symm v)) := by
  classical
  rw [D.transfer_apply hi hj]
  have h : (D.rightRead j x hj).symm (D.rightRead i x hi v) =
      D.rightModelEquiv
        (D.rightCore.core.coordChange i j ⟨x, D.mem_right hi⟩ (D.rightModelEquiv.symm v)) := by
    simp only [D.rightRead_apply, D.rightRead_symm_apply]
    rw [D.rightCore.core.coordChange_comp i _ j _
      ⟨⟨D.right_chart hi, D.rightCore.mem_baseSet_self _⟩, D.right_chart hj⟩]
  by_cases hx : x ∈ D.left <;>
    simpa [read, hx, ContinuousLinearEquiv.symm_trans_apply] using h

private theorem transfer_left_right {i : D.left} {j : D.right} {x : B}
    (hi : x ∈ D.base (.inl i)) (hj : x ∈ D.base (.inr j)) (v : D.LeftModel) :
    D.transfer (.inl i) (.inr j) x v =
      D.rightModelEquiv (D.rightCore.core.coordChange ⟨x, D.mem_right hj⟩ j ⟨x, D.mem_right hj⟩
        (D.overlapIso.hom.fiberMap ⟨x, D.mem_left hi, D.mem_right hj⟩
          (D.leftCore.core.coordChange i ⟨x, D.mem_left hi⟩ ⟨x, D.mem_left hi⟩ v))) := by
  classical
  rw [D.transfer_apply hi hj]
  simp only [read, dite_eq_left (D.mem_left hi), ContinuousLinearEquiv.symm_trans_apply,
    ContinuousLinearEquiv.symm_symm, D.leftRead_apply, D.rightRead_symm_apply, D.overlapEquiv_apply]

private theorem transfer_right_left {i : D.right} {j : D.left} {x : B}
    (hi : x ∈ D.base (.inr i)) (hj : x ∈ D.base (.inl j)) (v : D.LeftModel) :
    D.transfer (.inr i) (.inl j) x v =
      D.leftCore.core.coordChange ⟨x, D.mem_left hj⟩ j ⟨x, D.mem_left hj⟩
        (D.overlapIso.inv.fiberMap ⟨x, D.mem_left hj, D.mem_right hi⟩
          (D.rightCore.core.coordChange i ⟨x, D.mem_right hi⟩ ⟨x, D.mem_right hi⟩
            (D.rightModelEquiv.symm v))) := by
  classical
  rw [D.transfer_apply hi hj]
  simp only [read, dite_eq_left (D.mem_left hj), ContinuousLinearEquiv.trans_apply,
    D.leftRead_symm_apply, D.rightRead_apply, D.overlapEquiv_symm_apply]

private theorem continuousOn_transfer_left_left (i : D.left) (j : D.left) :
    ContinuousOn (D.transfer (.inl i) (.inl j)) (D.base (.inl i) ∩ D.base (.inl j)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let p : ↥(D.base (.inl i) ∩ D.base (.inl j)) → D.left :=
    fun x ↦ ⟨x.val,D.mem_left x.property.left⟩
  have hp : Continuous p := continuous_subtypeVal.subtype_mk _
  refine ((D.leftCore.core.continuousOn_coordChange i j).comp_continuous hp
    (fun x ↦ ⟨D.left_chart x.property.left, D.left_chart x.property.right⟩)).congr ?_
  intro x
  apply ContinuousLinearMap.ext
  intro v
  exact (D.transfer_left_left x.property.left x.property.right v).symm

private theorem continuousOn_transfer_left_right (i : D.left) (j : D.right) :
    ContinuousOn (D.transfer (.inl i) (.inr j)) (D.base (.inl i) ∩ D.base (.inr j)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let p : ↥(D.base (.inl i) ∩ D.base (.inr j)) → ↥(D.left ⊓ D.right) :=
    fun x ↦ ⟨x.val,D.mem_left x.property.left,D.mem_right x.property.right⟩
  have hp : Continuous p := continuous_subtypeVal.subtype_mk _
  have hc := (continuousOn_pullback_inChartCoordinates D.overlapIso.hom i j).comp_continuous hp
    (fun x ↦ ⟨D.left_chart x.property.left, D.right_chart x.property.right⟩)
  refine ((continuous_const (y := D.rightModelEquiv.toContinuousLinearMap)).clm_comp
    hc).congr ?_
  intro x
  apply ContinuousLinearMap.ext
  intro v
  exact (D.transfer_left_right x.property.left x.property.right v).symm

private theorem continuousOn_transfer_right_left (i : D.right) (j : D.left) :
    ContinuousOn (D.transfer (.inr i) (.inl j)) (D.base (.inr i) ∩ D.base (.inl j)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let p : ↥(D.base (.inr i) ∩ D.base (.inl j)) → ↥(D.left ⊓ D.right) :=
    fun x ↦ ⟨x.val,D.mem_left x.property.right,D.mem_right x.property.left⟩
  have hp : Continuous p := continuous_subtypeVal.subtype_mk _
  have hc := (continuousOn_pullback_inChartCoordinates D.overlapIso.inv i j).comp_continuous hp
    (fun x ↦ ⟨D.right_chart x.property.left, D.left_chart x.property.right⟩)
  refine (hc.clm_comp
    (continuous_const (y := D.rightModelEquiv.symm.toContinuousLinearMap))).congr ?_
  intro x
  apply ContinuousLinearMap.ext
  intro v
  exact (D.transfer_right_left x.property.left x.property.right v).symm

private theorem continuousOn_transfer_right_right (i : D.right) (j : D.right) :
    ContinuousOn (D.transfer (.inr i) (.inr j)) (D.base (.inr i) ∩ D.base (.inr j)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let p : ↥(D.base (.inr i) ∩ D.base (.inr j)) → D.right :=
    fun x ↦ ⟨x.val,D.mem_right x.property.left⟩
  have hp : Continuous p := continuous_subtypeVal.subtype_mk _
  have hc := (D.rightCore.core.continuousOn_coordChange i j).comp_continuous hp
    (fun x ↦ ⟨D.right_chart x.property.left, D.right_chart x.property.right⟩)
  refine ((continuous_const (y := D.rightModelEquiv.toContinuousLinearMap)).clm_comp
    (hc.clm_comp (continuous_const (y := D.rightModelEquiv.symm.toContinuousLinearMap)))).congr ?_
  intro x
  apply ContinuousLinearMap.ext
  intro v
  exact (D.transfer_right_right x.property.left x.property.right v).symm

private theorem continuousOn_transfer (i j : D.Label) :
    ContinuousOn (D.transfer i j) (D.base i ∩ D.base j) := by
  rcases i with i | i <;> rcases j with j | j
  · exact D.continuousOn_transfer_left_left i j
  · exact D.continuousOn_transfer_left_right i j
  · exact D.continuousOn_transfer_right_left i j
  · exact D.continuousOn_transfer_right_right i j

/-- The coordinate data of the glued bundle, with the original left model fibre. -/
def glueCore : VectorBundleCore 𝕜 B D.LeftModel B where
  baseSet := fun i ↦ D.base (D.selected i)
  isOpen_baseSet := fun i ↦ D.isOpen_base (D.selected i)
  indexAt := id
  mem_baseSet_at := D.self_mem
  coordChange := fun i j ↦ D.transfer (D.selected i) (D.selected j)
  coordChange_self := fun _ _ ↦ D.transfer_self
  continuousOn_coordChange := fun _ _ ↦ D.continuousOn_transfer _ _
  coordChange_comp := fun _ _ _ _ ↦ D.transfer_comp

/-- The glued core uses the chart centred at the point being read. -/
theorem glueCore_indexAt (x : B) : D.glueCore.indexAt x = x := by
  simp [glueCore]

/-- Glue the local cores by using the left chart at points of the left open set and the
right chart elsewhere. On a mixed chart overlap the transition is the supplied bundle iso. -/
@[expose, implicit_reducible]
def glue : FiniteRankBundleCore 𝕜 B where
  rank := D.leftCore.rank
  core := D.glueCore
  indexAt_eq := D.glueCore_indexAt

@[simp]
theorem rank_glue : D.glue.rank = D.leftCore.rank := rfl

private theorem glue_baseSet_eq (i : B) : D.glue.core.baseSet i = D.base (D.selected i) := rfl

private theorem glue_coordChange_eq (i j x : B) :
    D.glue.core.coordChange i j x = D.transfer (D.selected i) (D.selected j) x := rfl

/-- Inclusion of the left open set into the covered base. -/
abbrev leftInclusion : C(D.left, B) := ContinuousMap.subtypeVal (D.left : Set B)

/-- Inclusion of the right open set into the covered base. -/
abbrev rightInclusion : C(D.right, B) := ContinuousMap.subtypeVal (D.right : Set B)

private theorem selected_of_mem_left {x : B} (hx : x ∈ D.left) :
    D.selected x = .inl ⟨x, hx⟩ := by
  classical
  simp [selected, hx]

private theorem selected_of_notMem_left {x : B} (hx : x ∉ D.left) (hy : x ∈ D.right) :
    D.selected x = .inr ⟨x, hy⟩ := by
  classical
  simp [selected, hx]

private theorem mem_base_left (j : D.left) {x : D.left}
    (hx : x ∈ D.leftCore.core.baseSet j) : x.val ∈ D.base (.inl j) :=
  ⟨x, hx, rfl⟩

private theorem mem_base_right (j : D.right) {x : D.right}
    (hx : x ∈ D.rightCore.core.baseSet j) : x.val ∈ D.base (.inr j) :=
  ⟨x, hx, rfl⟩

/-- A chart of the glued core centred in the left open set has the original left chart
domain embedded in the base. -/
theorem glue_baseSet_left (i : D.left) :
    D.glue.core.baseSet i.val = Subtype.val '' D.leftCore.core.baseSet i := by
  rw [D.glue_baseSet_eq, D.selected_of_mem_left i.property]
  rfl

/-- A chart centred off the left open set has the original right chart domain embedded in
the base. -/
theorem glue_baseSet_right (j : D.right) (hj : j.val ∉ D.left) :
    D.glue.core.baseSet j.val = Subtype.val '' D.rightCore.core.baseSet j := by
  rw [D.glue_baseSet_eq,
    D.selected_of_notMem_left hj j.property]
  rfl

/-- The original left coordinate changes are retained whenever both chart centres belong
to the left open set. -/
theorem glue_coordChange_left_left (i j x : D.left)
    (hi : x ∈ D.leftCore.core.baseSet i) (hj : x ∈ D.leftCore.core.baseSet j) (v : D.LeftModel) :
    D.glue.core.coordChange i.val j.val x.val v = D.leftCore.core.coordChange i j x v := by
  rw [D.glue_coordChange_eq, D.selected_of_mem_left i.property,
    D.selected_of_mem_left j.property]
  exact D.transfer_left_left (D.mem_base_left i hi) (D.mem_base_left j hj) v

/-- Between chart centres outside the left open set the right coordinate changes are retained
with the fixed model reindexing. -/
theorem glue_coordChange_right_right (i j x : D.right)
    (hi : i.val ∉ D.left) (hj : j.val ∉ D.left)
    (hix : x ∈ D.rightCore.core.baseSet i) (hjx : x ∈ D.rightCore.core.baseSet j)
    (v : D.LeftModel) :
    D.glue.core.coordChange i.val j.val x.val v =
      D.rightModelEquiv (D.rightCore.core.coordChange i j x (D.rightModelEquiv.symm v)) := by
  rw [D.glue_coordChange_eq, D.selected_of_notMem_left hi i.property,
    D.selected_of_notMem_left hj j.property]
  exact D.transfer_right_right (D.mem_base_right i hix) (D.mem_base_right j hjx) v

/-- The actual transition from a selected left chart to a selected right chart is the
supplied overlap map in those charts, followed by the constant model reindexing. -/
theorem glue_coordChange_left_right (i : D.left) (j : D.right) (hj : j.val ∉ D.left)
    (x : ↥(D.left ⊓ D.right))
    (hix : D.left.infLELeftContinuousMap D.right x ∈ D.leftCore.core.baseSet i)
    (hjx : D.left.infLERightContinuousMap D.right x ∈ D.rightCore.core.baseSet j)
    (v : D.LeftModel) :
    D.glue.core.coordChange i.val j.val x.val v =
      D.rightModelEquiv (D.rightCore.core.coordChange (D.left.infLERightContinuousMap D.right x) j
        (D.left.infLERightContinuousMap D.right x) (D.overlapIso.hom.fiberMap x
          (D.leftCore.core.coordChange i (D.left.infLELeftContinuousMap D.right x)
            (D.left.infLELeftContinuousMap D.right x) v))) := by
  rw [D.glue_coordChange_eq, D.selected_of_mem_left i.property,
    D.selected_of_notMem_left hj j.property]
  exact D.transfer_left_right (D.mem_base_left i hix) (D.mem_base_right j hjx) v

/-- The transition from a selected right chart to a selected left chart uses the inverse of
the supplied overlap map in those charts. -/
theorem glue_coordChange_right_left (i : D.right) (j : D.left) (hi : i.val ∉ D.left)
    (x : ↥(D.left ⊓ D.right))
    (hix : D.left.infLERightContinuousMap D.right x ∈ D.rightCore.core.baseSet i)
    (hjx : D.left.infLELeftContinuousMap D.right x ∈ D.leftCore.core.baseSet j)
    (v : D.LeftModel) :
    D.glue.core.coordChange i.val j.val x.val v =
      D.leftCore.core.coordChange (D.left.infLELeftContinuousMap D.right x) j
        (D.left.infLELeftContinuousMap D.right x) (D.overlapIso.inv.fiberMap x
          (D.rightCore.core.coordChange i (D.left.infLERightContinuousMap D.right x)
            (D.left.infLERightContinuousMap D.right x) (D.rightModelEquiv.symm v))) := by
  rw [D.glue_coordChange_eq, D.selected_of_notMem_left hi i.property,
    D.selected_of_mem_left j.property]
  exact D.transfer_right_left (D.mem_base_right i hix) (D.mem_base_left j hjx) v

private theorem continuous_transfer_restrict_left (i j : D.left) :
    Continuous (fun x : ↥((D.glue.pullback D.leftInclusion).core.baseSet i ∩
      D.leftCore.core.baseSet j) ↦ D.transfer (D.selected i.val) (.inl j) x.val.val) :=
  (D.continuousOn_transfer _ _).comp_continuous
    (continuous_subtypeVal.comp continuous_subtypeVal)
    (fun x ↦ ⟨x.property.left, D.mem_base_left j x.property.right⟩)

private theorem continuous_transfer_restrict_right (i j : D.right) :
    Continuous (fun x : ↥((D.glue.pullback D.rightInclusion).core.baseSet i ∩
      D.rightCore.core.baseSet j) ↦ D.transfer (D.selected i.val) (.inr j) x.val.val) :=
  (D.continuousOn_transfer _ _).comp_continuous
    (continuous_subtypeVal.comp continuous_subtypeVal)
    (fun x ↦ ⟨x.property.left, D.mem_base_right j x.property.right⟩)

/-- Restrict the actual glued bundle to the left open set and read its original coordinates. -/
def restrictLeftHom : D.glue.pullback D.leftInclusion ⟶ D.leftCore where
  operator i j := ⟨_, D.continuous_transfer_restrict_left i j⟩
  compatible i i' j j' x hi hi' hj hj' v := by
    have hm := D.mem_base_left j hj
    have hm' := D.mem_base_left j' hj'
    -- Read every glued chart change via the common transfer operator.
    change D.leftCore.core.coordChange j j' x
      (D.transfer (D.selected i.val) (.inl j) x.val v) =
      D.transfer (D.selected i'.val) (.inl j') x.val
        (D.transfer (D.selected i.val) (D.selected i'.val) x.val v)
    rw [← D.transfer_left_left hm hm']
    exact D.transfer_compatible hi hi' hm hm' v

/-- Restrict the glued bundle on the entire right open set, including points whose preferred
glued chart comes from the left bundle. -/
def restrictRightHom : D.glue.pullback D.rightInclusion ⟶ D.rightCore where
  operator i j := ⟨_, (continuous_const (y := D.rightModelEquiv.symm.toContinuousLinearMap))
    |>.clm_comp (D.continuous_transfer_restrict_right i j)⟩
  compatible i i' j j' x hi hi' hj hj' v := by
    have hm := D.mem_base_right j hj
    have hm' := D.mem_base_right j' hj'
    -- Return to the common left model to compare the two transfer composites.
    change D.rightCore.core.coordChange j j' x
      (D.rightModelEquiv.symm (D.transfer (D.selected i.val) (.inr j) x.val v)) =
      D.rightModelEquiv.symm (D.transfer (D.selected i'.val) (.inr j') x.val
        (D.transfer (D.selected i.val) (D.selected i'.val) x.val v))
    apply D.rightModelEquiv.injective
    rw [D.rightModelEquiv.apply_symm_apply, ← D.transfer_right_right hm hm']
    exact D.transfer_compatible hi hi' hm hm' v

private theorem restrictLeftHom_operator_apply (i j : D.left)
    (x : ↥((D.glue.pullback D.leftInclusion).core.baseSet i ∩ D.leftCore.core.baseSet j))
    (v : D.LeftModel) :
    D.restrictLeftHom.operator i j x v = D.transfer (D.selected i.val) (.inl j) x.val.val v := rfl

private theorem restrictRightHom_operator_apply (i j : D.right)
    (x : ↥((D.glue.pullback D.rightInclusion).core.baseSet i ∩ D.rightCore.core.baseSet j))
    (v : D.LeftModel) :
    D.restrictRightHom.operator i j x v =
      D.rightModelEquiv.symm (D.transfer (D.selected i.val) (.inr j) x.val.val v) := rfl

/-- The left comparison is the identity in the preferred coordinates at every left point. -/
@[simp] theorem restrictLeftHom_fiberMap_apply (x : D.left) (v : D.LeftModel) :
    D.restrictLeftHom.fiberMap x v = v := by
  rw [← operator_self D.restrictLeftHom x, D.restrictLeftHom_operator_apply]
  rw [D.selected_of_mem_left x.property]
  exact D.transfer_self (D.mem_base_left x (D.leftCore.mem_baseSet_self x)) v

/-- The right comparison reads the overlap isomorphism at points in both opens. -/
theorem restrictRightHom_fiberMap_of_mem_left (x : D.right) (hx : x.val ∈ D.left)
    (v : D.LeftModel) :
    D.restrictRightHom.fiberMap x v = D.overlapIso.hom.fiberMap ⟨x.val, hx, x.property⟩ v := by
  rw [← operator_self D.restrictRightHom x, D.restrictRightHom_operator_apply]
  rw [D.selected_of_mem_left hx, D.transfer_left_right
      (D.mem_base_left ⟨x.val,hx⟩ (D.leftCore.mem_baseSet_self _))
      (D.mem_base_right x (D.rightCore.mem_baseSet_self x)), D.rightModelEquiv.symm_apply_apply]
  simp only [FiniteRankBundleCore.coordChange_self, ContinuousLinearMap.id_apply]

/-- Away from the left open set the right comparison is only the fixed model reindexing. -/
theorem restrictRightHom_fiberMap_of_notMem_left (x : D.right) (hx : x.val ∉ D.left)
    (v : D.LeftModel) :
    D.restrictRightHom.fiberMap x v = D.rightModelEquiv.symm v := by
  rw [← operator_self D.restrictRightHom x, D.restrictRightHom_operator_apply]
  rw [D.selected_of_notMem_left hx x.property,
    D.transfer_self (D.mem_base_right x (D.rightCore.mem_baseSet_self x))]

private def restrictLeftInv : D.leftCore ⟶ D.glue.pullback D.leftInclusion where
  operator i j := ⟨fun x ↦ D.transfer (.inl i) (D.selected j.val) x.val.val,
    (D.continuousOn_transfer _ _).comp_continuous
      (continuous_subtypeVal.comp continuous_subtypeVal)
      (fun x ↦ ⟨D.mem_base_left i x.property.left, x.property.right⟩)⟩
  compatible i i' j j' x hi hi' hj hj' v := by
    have hm := D.mem_base_left i hi
    have hm' := D.mem_base_left i' hi'
    -- In the inverse comparison the target chart is a glued chart.
    change D.transfer (D.selected j.val) (D.selected j'.val) x.val
      (D.transfer (.inl i) (D.selected j.val) x.val v) =
      D.transfer (.inl i') (D.selected j'.val) x.val (D.leftCore.core.coordChange i i' x v)
    rw [← D.transfer_left_left hm hm']
    exact D.transfer_compatible hm hm' hj hj' v

private def restrictRightInv : D.rightCore ⟶ D.glue.pullback D.rightInclusion where
  operator i j := ⟨fun x ↦
      (D.transfer (.inr i) (D.selected j.val) x.val.val).comp
        D.rightModelEquiv.toContinuousLinearMap,
    ((D.continuousOn_transfer _ _).comp_continuous
      (continuous_subtypeVal.comp continuous_subtypeVal)
      (fun x ↦ ⟨D.mem_base_right i x.property.left, x.property.right⟩)).clm_comp continuous_const⟩
  compatible i i' j j' x hi hi' hj hj' v := by
    have hm := D.mem_base_right i hi
    have hm' := D.mem_base_right i' hi'
    -- The original vector enters the common model via the fixed reindexing.
    change D.transfer (D.selected j.val) (D.selected j'.val) x.val
      (D.transfer (.inr i) (D.selected j.val) x.val (D.rightModelEquiv v)) =
      D.transfer (.inr i') (D.selected j'.val) x.val
        (D.rightModelEquiv (D.rightCore.core.coordChange i i' x v))
    have hcomp := D.transfer_right_right hm hm' (D.rightModelEquiv v)
    rw [D.rightModelEquiv.symm_apply_apply] at hcomp
    rw [← hcomp]
    exact D.transfer_compatible hm hm' hj hj' (D.rightModelEquiv v)

private theorem restrictLeftInv_operator_apply (i j : D.left)
    (x : ↥(D.leftCore.core.baseSet i ∩ (D.glue.pullback D.leftInclusion).core.baseSet j))
    (v : D.LeftModel) :
    D.restrictLeftInv.operator i j x v = D.transfer (.inl i) (D.selected j.val) x.val.val v := rfl

private theorem restrictRightInv_operator_apply (i j : D.right)
    (x : ↥(D.rightCore.core.baseSet i ∩ (D.glue.pullback D.rightInclusion).core.baseSet j))
    (v : D.RightModel) :
    D.restrictRightInv.operator i j x v =
      D.transfer (.inr i) (D.selected j.val) x.val.val (D.rightModelEquiv v) := rfl

private theorem restrictLeftInv_fiberMap_apply (x : D.left) (v : D.LeftModel) :
    D.restrictLeftInv.fiberMap x v = v := by
  rw [← operator_self D.restrictLeftInv x, D.restrictLeftInv_operator_apply]
  rw [D.selected_of_mem_left x.property]
  exact D.transfer_self (D.mem_base_left x (D.leftCore.mem_baseSet_self x)) v

private theorem restrictRightInv_fiberMap_of_mem_left (x : D.right) (hx : x.val ∈ D.left)
    (v : D.RightModel) :
    D.restrictRightInv.fiberMap x v = D.overlapIso.inv.fiberMap ⟨x.val, hx, x.property⟩ v := by
  rw [← operator_self D.restrictRightInv x, D.restrictRightInv_operator_apply]
  rw [D.selected_of_mem_left hx, D.transfer_right_left
      (D.mem_base_right x (D.rightCore.mem_baseSet_self x))
      (D.mem_base_left ⟨x.val,hx⟩ (D.leftCore.mem_baseSet_self _)),
    D.rightModelEquiv.symm_apply_apply]
  simp only [FiniteRankBundleCore.coordChange_self, ContinuousLinearMap.id_apply]

private theorem restrictRightInv_fiberMap_of_notMem_left (x : D.right)
    (hx : x.val ∉ D.left) (v : D.RightModel) :
    D.restrictRightInv.fiberMap x v = D.rightModelEquiv v := by
  rw [← operator_self D.restrictRightInv x, D.restrictRightInv_operator_apply]
  rw [D.selected_of_notMem_left hx x.property,
    D.transfer_self (D.mem_base_right x (D.rightCore.mem_baseSet_self x))]

/-- The glued core recovers the original core by pullback to the full left open set. -/
def restrictLeftIso : D.glue.pullback D.leftInclusion ≅ D.leftCore where
  hom := D.restrictLeftHom
  inv := D.restrictLeftInv
  hom_inv_id := hom_ext fun x ↦ ContinuousLinearMap.ext fun v ↦ by
    simp only [fiberMap_comp, fiberMap_id, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, D.restrictLeftHom_fiberMap_apply,
      D.restrictLeftInv_fiberMap_apply]
  inv_hom_id := hom_ext fun x ↦ ContinuousLinearMap.ext fun v ↦ by
    simp only [fiberMap_comp, fiberMap_id, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, D.restrictLeftHom_fiberMap_apply,
      D.restrictLeftInv_fiberMap_apply]

/-- The glued core recovers the original core by pullback to the full right open set. -/
def restrictRightIso : D.glue.pullback D.rightInclusion ≅ D.rightCore where
  hom := D.restrictRightHom
  inv := D.restrictRightInv
  hom_inv_id := hom_ext fun x ↦ ContinuousLinearMap.ext fun v ↦ by
    simp only [fiberMap_comp, fiberMap_id, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply]
    by_cases hx : x.val ∈ D.left
    · rw [D.restrictRightHom_fiberMap_of_mem_left x hx,
        D.restrictRightInv_fiberMap_of_mem_left x hx,
        Iso.fiberMap_hom_inv_id_apply]
    · rw [D.restrictRightHom_fiberMap_of_notMem_left x hx,
        D.restrictRightInv_fiberMap_of_notMem_left x hx, D.rightModelEquiv.apply_symm_apply]
  inv_hom_id := hom_ext fun x ↦ ContinuousLinearMap.ext fun v ↦ by
    simp only [fiberMap_comp, fiberMap_id, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply]
    by_cases hx : x.val ∈ D.left
    · rw [D.restrictRightInv_fiberMap_of_mem_left x hx,
        D.restrictRightHom_fiberMap_of_mem_left x hx,
        Iso.fiberMap_inv_hom_id_apply]
    · rw [D.restrictRightInv_fiberMap_of_notMem_left x hx,
        D.restrictRightHom_fiberMap_of_notMem_left x hx, D.rightModelEquiv.symm_apply_apply]

@[simp] theorem restrictLeftIso_hom : D.restrictLeftIso.hom = D.restrictLeftHom := by
  rw [restrictLeftIso]

@[simp] theorem restrictRightIso_hom : D.restrictRightIso.hom = D.restrictRightHom := by
  rw [restrictRightIso]

/-- The inverse left restriction is the identity in the preferred coordinates. -/
@[simp] theorem restrictLeftIso_inv_fiberMap (x : D.left) (v : D.LeftModel) :
    D.restrictLeftIso.inv.fiberMap x v = v :=
  D.restrictLeftInv_fiberMap_apply x v

/-- On the overlap the inverse right restriction is the inverse clutching map. -/
theorem restrictRightIso_inv_fiberMap_of_mem_left (x : D.right) (hx : x.val ∈ D.left)
    (v : D.RightModel) :
    D.restrictRightIso.inv.fiberMap x v = D.overlapIso.inv.fiberMap ⟨x.val, hx, x.property⟩ v :=
  D.restrictRightInv_fiberMap_of_mem_left x hx v

/-- Outside the left open the inverse right restriction only reindexes the model. -/
theorem restrictRightIso_inv_fiberMap_of_notMem_left (x : D.right) (hx : x.val ∉ D.left)
    (v : D.RightModel) :
    D.restrictRightIso.inv.fiberMap x v = D.rightModelEquiv v :=
  D.restrictRightInv_fiberMap_of_notMem_left x hx v

/-- On the overlap, the actual local comparisons recover the original clutching isomorphism
in their preferred fibre coordinates. -/
theorem restrictIso_overlap_fiberMap (x : ↥(D.left ⊓ D.right)) (v : D.LeftModel) :
    D.restrictRightIso.hom.fiberMap (D.left.infLERightContinuousMap D.right x) v =
      D.overlapIso.hom.fiberMap x
        (D.restrictLeftIso.hom.fiberMap (D.left.infLELeftContinuousMap D.right x) v) := by
  rw [D.restrictRightIso_hom, D.restrictLeftIso_hom, D.restrictLeftHom_fiberMap_apply]
  exact D.restrictRightHom_fiberMap_of_mem_left _ x.property.left v

/-- The two restriction isomorphisms agree on the full overlap through the supplied clutching
isomorphism. The two iterated source pullbacks have the same coordinates. -/
theorem pullbackMap_restrictIso_overlap :
    pullbackMap D.restrictRightIso.hom (D.left.infLERightContinuousMap D.right) =
      pullbackMap D.restrictLeftIso.hom (D.left.infLELeftContinuousMap D.right) ≫
        D.overlapIso.hom := by
  apply hom_ext
  intro x
  apply ContinuousLinearMap.ext
  intro v
  let l := D.left.infLELeftContinuousMap D.right
  let r := D.left.infLERightContinuousMap D.right
  calc
    _ = D.restrictRightIso.hom.fiberMap (r x) v :=
      congrArg (fun L ↦ L v) (fiberMap_pullbackMap D.restrictRightIso.hom r x)
    _ = D.overlapIso.hom.fiberMap x (D.restrictLeftIso.hom.fiberMap (l x) v) :=
      D.restrictIso_overlap_fiberMap x v
    _ = D.overlapIso.hom.fiberMap x ((pullbackMap D.restrictLeftIso.hom l).fiberMap x v) :=
      congrArg (D.overlapIso.hom.fiberMap x)
        (congrArg (fun L ↦ L v) (fiberMap_pullbackMap D.restrictLeftIso.hom l x)).symm
    _ = _ := (congrArg (fun L ↦ L v)
      (fiberMap_comp (pullbackMap D.restrictLeftIso.hom l) D.overlapIso.hom x)).symm


end OpenCoverData

end TauCeti.FiniteRankBundleCore
