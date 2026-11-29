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

namespace TauCeti.FiniteRankBundleCore

variable {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]

/-- The left projection from the actual open overlap to the left open set. -/
abbrev coverOverlapInl (U V : Opens B) : C(↥(U ⊓ V), U) :=
  ContinuousMap.inclusion inter_subset_left

/-- The right projection from the actual open overlap to the right open set. -/
abbrev coverOverlapInr (U V : Opens B) : C(↥(U ⊓ V), V) :=
  ContinuousMap.inclusion inter_subset_right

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
  overlapIso : leftCore.pullback (coverOverlapInl left right) ≅
    rightCore.pullback (coverOverlapInr left right)

namespace OpenCoverData

variable (D : OpenCoverData 𝕜 B)

/-- The model fibre used in the original left charts and the glued charts. -/
abbrev LeftModel := Fin D.leftCore.rank → 𝕜

/-- The model fibre used in the original right charts. -/
abbrev RightModel := Fin D.rightCore.rank → 𝕜

private abbrev Label := D.left ⊕ D.right

/-- Reindex the right coordinates so every chart has the same model fibre. -/
def rightModel : D.RightModel ≃L[𝕜] D.LeftModel :=
  ContinuousLinearEquiv.piCongrLeft 𝕜 (fun _ ↦ 𝕜) (finCongr D.rank_eq.symm)

/-- Reindexing a right coordinate reads the corresponding coordinate of the original model. -/
theorem rightModel_apply (v : D.RightModel) (i : Fin D.leftCore.rank) :
    D.rightModel v i = v (Fin.cast D.rank_eq i) := by
  simp [rightModel, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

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

private def overlapEquiv (x : ↥(D.left ⊓ D.right)) : D.LeftModel ≃L[𝕜] D.RightModel where
  toLinearEquiv :=
    { D.overlapIso.hom.fiberMap x with
      invFun := D.overlapIso.inv.fiberMap x
      left_inv := D.overlapIso.fiberMap_hom_inv_id_apply x
      right_inv := D.overlapIso.fiberMap_inv_hom_id_apply x }
  continuous_toFun := (D.overlapIso.hom.fiberMap x).continuous
  continuous_invFun := (D.overlapIso.inv.fiberMap x).continuous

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
  D.rightModel.symm.trans ((D.rightCore.core.localTriv i).coordChangeL 𝕜
    (D.rightCore.core.localTriv ⟨x, D.mem_right h⟩) ⟨x, D.mem_right h⟩)

private theorem rightRead_apply (i : D.right) (x : B) (h : x ∈ D.base (.inr i))
    (v : D.LeftModel) :
    D.rightRead i x h v =
      D.rightCore.core.coordChange i ⟨x, D.mem_right h⟩ ⟨x, D.mem_right h⟩ (D.rightModel.symm v) :=
  D.rightCore.core.localTriv_coordChange_eq _ _
    ⟨D.right_chart h, D.rightCore.mem_baseSet_self _⟩ (D.rightModel.symm v)

private theorem rightRead_symm_apply (i : D.right) (x : B) (h : x ∈ D.base (.inr i))
    (v : D.RightModel) :
    (D.rightRead i x h).symm v =
      D.rightModel (D.rightCore.core.coordChange ⟨x, D.mem_right h⟩ i ⟨x, D.mem_right h⟩ v) := by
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
    else (D.rightRead i x h).trans D.rightModel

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
      D.rightModel
        (D.rightCore.core.coordChange i j ⟨x, D.mem_right hi⟩ (D.rightModel.symm v)) := by
  classical
  rw [D.transfer_apply hi hj]
  have h : (D.rightRead j x hj).symm (D.rightRead i x hi v) =
      D.rightModel
        (D.rightCore.core.coordChange i j ⟨x, D.mem_right hi⟩ (D.rightModel.symm v)) := by
    simp only [D.rightRead_apply, D.rightRead_symm_apply]
    rw [D.rightCore.core.coordChange_comp i _ j _
      ⟨⟨D.right_chart hi, D.rightCore.mem_baseSet_self _⟩, D.right_chart hj⟩]
  by_cases hx : x ∈ D.left
  · simpa only [read, dite_eq_left hx, ContinuousLinearEquiv.symm_trans_apply,
      ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.symm_apply_apply] using h
  · simpa only [read, dite_eq_right hx, ContinuousLinearEquiv.symm_trans_apply,
      ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.symm_apply_apply] using h

private theorem transfer_left_right {i : D.left} {j : D.right} {x : B}
    (hi : x ∈ D.base (.inl i)) (hj : x ∈ D.base (.inr j)) (v : D.LeftModel) :
    D.transfer (.inl i) (.inr j) x v =
      D.rightModel (D.rightCore.core.coordChange ⟨x, D.mem_right hj⟩ j ⟨x, D.mem_right hj⟩
        (D.overlapIso.hom.fiberMap ⟨x, D.mem_left hi, D.mem_right hj⟩
          (D.leftCore.core.coordChange i ⟨x, D.mem_left hi⟩ ⟨x, D.mem_left hi⟩ v))) := by
  classical
  rw [D.transfer_apply hi hj]
  simp only [read, dite_eq_left (D.mem_left hi), ContinuousLinearEquiv.symm_trans_apply,
    ContinuousLinearEquiv.symm_symm, D.leftRead_apply, D.rightRead_symm_apply]
  rfl

private theorem transfer_right_left {i : D.right} {j : D.left} {x : B}
    (hi : x ∈ D.base (.inr i)) (hj : x ∈ D.base (.inl j)) (v : D.LeftModel) :
    D.transfer (.inr i) (.inl j) x v =
      D.leftCore.core.coordChange ⟨x, D.mem_left hj⟩ j ⟨x, D.mem_left hj⟩
        (D.overlapIso.inv.fiberMap ⟨x, D.mem_left hj, D.mem_right hi⟩
          (D.rightCore.core.coordChange i ⟨x, D.mem_right hi⟩ ⟨x, D.mem_right hi⟩
            (D.rightModel.symm v))) := by
  classical
  rw [D.transfer_apply hi hj]
  simp only [read, dite_eq_left (D.mem_left hj), ContinuousLinearEquiv.trans_apply,
    D.leftRead_symm_apply, D.rightRead_apply]
  rfl

/-- A morphism between pullback cores is continuous in any two old charts, including charts
whose centres do not lie in the image of the overlap projections. -/
private theorem continuousOn_crossOperator {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {C : FiniteRankBundleCore 𝕜 X} {E : FiniteRankBundleCore 𝕜 Y}
    {l : C(Z, X)} {r : C(Z, Y)} (a : C.pullback l ⟶ E.pullback r) (i : X) (j : Y) :
    ContinuousOn (fun x ↦ (E.core.coordChange (r x) j (r x)).comp
      ((a.fiberMap x).comp (C.core.coordChange i (l x) (l x))))
      (l ⁻¹' C.core.baseSet i ∩ r ⁻¹' E.core.baseSet j) := by
  let S := l ⁻¹' C.core.baseSet i ∩ r ⁻¹' E.core.baseSet j
  apply continuousOn_of_locally_continuousOn
  intro x _
  let T := l ⁻¹' C.core.baseSet (l x) ∩ r ⁻¹' E.core.baseSet (r x)
  have hTo : IsOpen T := ((C.core.isOpen_baseSet (l x)).preimage l.continuous).inter
    ((E.core.isOpen_baseSet (r x)).preimage r.continuous)
  have hxT : x ∈ T := ⟨C.mem_baseSet_self _, E.mem_baseSet_self _⟩
  refine ⟨T, hTo, hxT, ?_⟩
  change ContinuousOn _ (S ∩ T)
  rw [continuousOn_iff_continuous_domRestrict]
  let q : ↥(S ∩ T) → ↥((C.pullback l).core.baseSet x ∩ (E.pullback r).core.baseSet x) :=
    fun z ↦ ⟨z.val, z.property.right⟩
  have hq : Continuous q := continuous_subtypeVal.subtype_mk _
  have hm := (a.operator x x).continuous.comp hq
  have hl : Continuous (fun z : ↥(S ∩ T) ↦ C.core.coordChange i (l x) (l z)) :=
    (C.core.continuousOn_coordChange i (l x)).comp_continuous
      (l.continuous.comp continuous_subtypeVal)
      (fun z ↦ ⟨z.property.left.left, z.property.right.left⟩)
  have hr : Continuous (fun z : ↥(S ∩ T) ↦ E.core.coordChange (r x) j (r z)) :=
    (E.core.continuousOn_coordChange (r x) j).comp_continuous
      (r.continuous.comp continuous_subtypeVal)
      (fun z ↦ ⟨z.property.right.right, z.property.left.right⟩)
  refine (hr.clm_comp (hm.clm_comp hl)).congr fun z ↦ ?_
  apply ContinuousLinearMap.ext
  intro v
  have h := a.operator_eq x x (q z)
  rw [inChartCoordinates_core] at h
  simp only [coordChange_pullback] at h
  change (E.core.coordChange (r x) j (r z))
    (a.operator x x (q z) (C.core.coordChange i (l x) (l z) v)) = _
  rw [h]
  simp only [ContinuousLinearMap.comp_apply]
  rw [C.core.coordChange_comp i (l x) (l z) (l z)
      ⟨⟨z.property.left.left,z.property.right.left⟩, C.mem_baseSet_self _⟩,
    E.core.coordChange_comp (r z) (r x) j (r z)
      ⟨⟨E.mem_baseSet_self _,z.property.right.right⟩, z.property.left.right⟩]
  rfl

private theorem continuousOn_transfer (i j : D.Label) :
    ContinuousOn (D.transfer i j) (D.base i ∩ D.base j) := by
  rw [continuousOn_iff_continuous_domRestrict]
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      let p : ↥(D.base (.inl i) ∩ D.base (.inl j)) → D.left :=
        fun x ↦ ⟨x.val,D.mem_left x.property.left⟩
      have hp : Continuous p := continuous_subtypeVal.subtype_mk _
      refine ((D.leftCore.core.continuousOn_coordChange i j).comp_continuous hp
        (fun x ↦ ⟨D.left_chart x.property.left, D.left_chart x.property.right⟩)).congr ?_
      intro x
      apply ContinuousLinearMap.ext
      intro v
      exact (D.transfer_left_left x.property.left x.property.right v).symm
    | inr j =>
      let p : ↥(D.base (.inl i) ∩ D.base (.inr j)) → ↥(D.left ⊓ D.right) :=
        fun x ↦ ⟨x.val,D.mem_left x.property.left,D.mem_right x.property.right⟩
      have hp : Continuous p := continuous_subtypeVal.subtype_mk _
      have hc := (continuousOn_crossOperator D.overlapIso.hom i j).comp_continuous hp
        (fun x ↦ ⟨D.left_chart x.property.left, D.right_chart x.property.right⟩)
      refine ((continuous_const (y := D.rightModel.toContinuousLinearMap)).clm_comp
        hc).congr ?_
      intro x
      apply ContinuousLinearMap.ext
      intro v
      exact (D.transfer_left_right x.property.left x.property.right v).symm
  | inr i =>
    cases j with
    | inl j =>
      let p : ↥(D.base (.inr i) ∩ D.base (.inl j)) → ↥(D.left ⊓ D.right) :=
        fun x ↦ ⟨x.val,D.mem_left x.property.right,D.mem_right x.property.left⟩
      have hp : Continuous p := continuous_subtypeVal.subtype_mk _
      have hc := (continuousOn_crossOperator D.overlapIso.inv i j).comp_continuous hp
        (fun x ↦ ⟨D.right_chart x.property.left, D.left_chart x.property.right⟩)
      refine (hc.clm_comp
        (continuous_const (y := D.rightModel.symm.toContinuousLinearMap))).congr ?_
      intro x
      apply ContinuousLinearMap.ext
      intro v
      exact (D.transfer_right_left x.property.left x.property.right v).symm
    | inr j =>
      let p : ↥(D.base (.inr i) ∩ D.base (.inr j)) → D.right :=
        fun x ↦ ⟨x.val,D.mem_right x.property.left⟩
      have hp : Continuous p := continuous_subtypeVal.subtype_mk _
      have hc := (D.rightCore.core.continuousOn_coordChange i j).comp_continuous hp
        (fun x ↦ ⟨D.right_chart x.property.left, D.right_chart x.property.right⟩)
      refine ((continuous_const (y := D.rightModel.toContinuousLinearMap)).clm_comp
        (hc.clm_comp (continuous_const (y := D.rightModel.symm.toContinuousLinearMap)))).congr ?_
      intro x
      apply ContinuousLinearMap.ext
      intro v
      exact (D.transfer_right_right x.property.left x.property.right v).symm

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
  change D.base (D.selected i.val) = _
  rw [D.selected_of_mem_left i.property]
  rfl

/-- A chart centred off the left open set has the original right chart domain embedded in
the base. -/
theorem glue_baseSet_right (j : D.right) (hj : j.val ∉ D.left) :
    D.glue.core.baseSet j.val = Subtype.val '' D.rightCore.core.baseSet j := by
  change D.base (D.selected j.val) = _
  rw [D.selected_of_notMem_left hj j.property]
  rfl

/-- The original left coordinate changes are retained whenever both chart centres belong
to the left open set. -/
theorem glue_coordChange_left_left (i j x : D.left)
    (hi : x ∈ D.leftCore.core.baseSet i) (hj : x ∈ D.leftCore.core.baseSet j) (v : D.LeftModel) :
    D.glue.core.coordChange i.val j.val x.val v = D.leftCore.core.coordChange i j x v := by
  change D.transfer (D.selected i.val) (D.selected j.val) x.val v = _
  rw [D.selected_of_mem_left i.property, D.selected_of_mem_left j.property]
  exact D.transfer_left_left (D.mem_base_left i hi) (D.mem_base_left j hj) v

/-- Between chart centres outside the left open set the right coordinate changes are retained
with the fixed model reindexing. -/
theorem glue_coordChange_right_right (i j x : D.right)
    (hi : i.val ∉ D.left) (hj : j.val ∉ D.left)
    (hix : x ∈ D.rightCore.core.baseSet i) (hjx : x ∈ D.rightCore.core.baseSet j)
    (v : D.LeftModel) :
    D.glue.core.coordChange i.val j.val x.val v =
      D.rightModel (D.rightCore.core.coordChange i j x (D.rightModel.symm v)) := by
  change D.transfer (D.selected i.val) (D.selected j.val) x.val v = _
  rw [D.selected_of_notMem_left hi i.property, D.selected_of_notMem_left hj j.property]
  exact D.transfer_right_right (D.mem_base_right i hix) (D.mem_base_right j hjx) v

/-- The actual transition from a selected left chart to a selected right chart is the
supplied overlap map in those charts, followed by the constant model reindexing. -/
theorem glue_coordChange_left_right (i : D.left) (j : D.right) (hj : j.val ∉ D.left)
    (x : ↥(D.left ⊓ D.right))
    (hix : coverOverlapInl D.left D.right x ∈ D.leftCore.core.baseSet i)
    (hjx : coverOverlapInr D.left D.right x ∈ D.rightCore.core.baseSet j)
    (v : D.LeftModel) :
    D.glue.core.coordChange i.val j.val x.val v =
      D.rightModel (D.rightCore.core.coordChange (coverOverlapInr D.left D.right x) j
        (coverOverlapInr D.left D.right x) (D.overlapIso.hom.fiberMap x
          (D.leftCore.core.coordChange i (coverOverlapInl D.left D.right x)
            (coverOverlapInl D.left D.right x) v))) := by
  change D.transfer (D.selected i.val) (D.selected j.val) x.val v = _
  rw [D.selected_of_mem_left i.property, D.selected_of_notMem_left hj j.property]
  exact D.transfer_left_right (D.mem_base_left i hix) (D.mem_base_right j hjx) v

/-- The transition from a selected right chart to a selected left chart uses the inverse of
the supplied overlap map in those charts. -/
theorem glue_coordChange_right_left (i : D.right) (j : D.left) (hi : i.val ∉ D.left)
    (x : ↥(D.left ⊓ D.right))
    (hix : coverOverlapInr D.left D.right x ∈ D.rightCore.core.baseSet i)
    (hjx : coverOverlapInl D.left D.right x ∈ D.leftCore.core.baseSet j)
    (v : D.LeftModel) :
    D.glue.core.coordChange i.val j.val x.val v =
      D.leftCore.core.coordChange (coverOverlapInl D.left D.right x) j
        (coverOverlapInl D.left D.right x) (D.overlapIso.inv.fiberMap x
          (D.rightCore.core.coordChange i (coverOverlapInr D.left D.right x)
            (coverOverlapInr D.left D.right x) (D.rightModel.symm v))) := by
  change D.transfer (D.selected i.val) (D.selected j.val) x.val v = _
  rw [D.selected_of_notMem_left hi i.property, D.selected_of_mem_left j.property]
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
    change D.leftCore.core.coordChange j j' x
      (D.transfer (D.selected i.val) (.inl j) x.val v) =
      D.transfer (D.selected i'.val) (.inl j') x.val
        (D.transfer (D.selected i.val) (D.selected i'.val) x.val v)
    rw [← D.transfer_left_left hm hm']
    exact (D.transfer_comp ⟨⟨hi, hm⟩, hm'⟩ v).trans
      (D.transfer_comp ⟨⟨hi, hi'⟩, hm'⟩ v).symm

/-- Restrict the glued bundle on the entire right open set, including points whose preferred
glued chart comes from the left bundle. -/
def restrictRightHom : D.glue.pullback D.rightInclusion ⟶ D.rightCore where
  operator i j := ⟨_, (continuous_const (y := D.rightModel.symm.toContinuousLinearMap)).clm_comp
    (D.continuous_transfer_restrict_right i j)⟩
  compatible i i' j j' x hi hi' hj hj' v := by
    have hm := D.mem_base_right j hj
    have hm' := D.mem_base_right j' hj'
    change D.rightCore.core.coordChange j j' x
      (D.rightModel.symm (D.transfer (D.selected i.val) (.inr j) x.val v)) =
      D.rightModel.symm (D.transfer (D.selected i'.val) (.inr j') x.val
        (D.transfer (D.selected i.val) (D.selected i'.val) x.val v))
    apply D.rightModel.injective
    rw [D.rightModel.apply_symm_apply, ← D.transfer_right_right hm hm']
    exact (D.transfer_comp ⟨⟨hi, hm⟩, hm'⟩ v).trans
      (D.transfer_comp ⟨⟨hi, hi'⟩, hm'⟩ v).symm

/-- The left comparison is the identity in the preferred coordinates at every left point. -/
@[simp] theorem restrictLeftHom_fiberMap_apply (x : D.left) (v : D.LeftModel) :
    D.restrictLeftHom.fiberMap x v = v := by
  simp only [CoordinateHom.fiberMap_def, restrictLeftHom, ContinuousMap.coe_mk,
    (D.glue.pullback D.leftInclusion).indexAt_eq, D.leftCore.indexAt_eq]
  change D.transfer (D.selected x.val) (.inl x) x.val v = _
  rw [D.selected_of_mem_left x.property]
  exact D.transfer_self (D.mem_base_left x (D.leftCore.mem_baseSet_self x)) v

/-- The right comparison reads the overlap isomorphism at points in both opens. -/
theorem restrictRightHom_fiberMap_of_mem_left (x : D.right) (hx : x.val ∈ D.left)
    (v : D.LeftModel) :
    D.restrictRightHom.fiberMap x v = D.overlapIso.hom.fiberMap ⟨x.val, hx, x.property⟩ v := by
  simp only [CoordinateHom.fiberMap_def, restrictRightHom, ContinuousMap.coe_mk,
    (D.glue.pullback D.rightInclusion).indexAt_eq, D.rightCore.indexAt_eq]
  change D.rightModel.symm (D.transfer (D.selected x.val) (.inr x) x.val v) = _
  rw [D.selected_of_mem_left hx, D.transfer_left_right
      (D.mem_base_left ⟨x.val,hx⟩ (D.leftCore.mem_baseSet_self _))
      (D.mem_base_right x (D.rightCore.mem_baseSet_self x)), D.rightModel.symm_apply_apply]
  simp only [FiniteRankBundleCore.coordChange_self, ContinuousLinearMap.id_apply]
  rw [CoordinateHom.fiberMap_def]

/-- Away from the left open set the right comparison is only the fixed model reindexing. -/
theorem restrictRightHom_fiberMap_of_notMem_left (x : D.right) (hx : x.val ∉ D.left)
    (v : D.LeftModel) :
    D.restrictRightHom.fiberMap x v = D.rightModel.symm v := by
  simp only [CoordinateHom.fiberMap_def, restrictRightHom, ContinuousMap.coe_mk,
    (D.glue.pullback D.rightInclusion).indexAt_eq, D.rightCore.indexAt_eq]
  change D.rightModel.symm (D.transfer (D.selected x.val) (.inr x) x.val v) = _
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
    change D.transfer (D.selected j.val) (D.selected j'.val) x.val
      (D.transfer (.inl i) (D.selected j.val) x.val v) =
      D.transfer (.inl i') (D.selected j'.val) x.val (D.leftCore.core.coordChange i i' x v)
    rw [← D.transfer_left_left hm hm']
    exact (D.transfer_comp ⟨⟨hm, hj⟩, hj'⟩ v).trans
      (D.transfer_comp ⟨⟨hm, hm'⟩, hj'⟩ v).symm

private def restrictRightInv : D.rightCore ⟶ D.glue.pullback D.rightInclusion where
  operator i j := ⟨fun x ↦
      (D.transfer (.inr i) (D.selected j.val) x.val.val).comp D.rightModel.toContinuousLinearMap,
    ((D.continuousOn_transfer _ _).comp_continuous
      (continuous_subtypeVal.comp continuous_subtypeVal)
      (fun x ↦ ⟨D.mem_base_right i x.property.left, x.property.right⟩)).clm_comp continuous_const⟩
  compatible i i' j j' x hi hi' hj hj' v := by
    have hm := D.mem_base_right i hi
    have hm' := D.mem_base_right i' hi'
    change D.transfer (D.selected j.val) (D.selected j'.val) x.val
      (D.transfer (.inr i) (D.selected j.val) x.val (D.rightModel v)) =
      D.transfer (.inr i') (D.selected j'.val) x.val
        (D.rightModel (D.rightCore.core.coordChange i i' x v))
    have hcomp := D.transfer_right_right hm hm' (D.rightModel v)
    rw [D.rightModel.symm_apply_apply] at hcomp
    rw [← hcomp]
    exact (D.transfer_comp ⟨⟨hm, hj⟩, hj'⟩ (D.rightModel v)).trans
      (D.transfer_comp ⟨⟨hm, hm'⟩, hj'⟩ (D.rightModel v)).symm

private theorem restrictLeftInv_fiberMap_apply (x : D.left) (v : D.LeftModel) :
    D.restrictLeftInv.fiberMap x v = v := by
  simp only [CoordinateHom.fiberMap_def, restrictLeftInv, ContinuousMap.coe_mk,
    D.leftCore.indexAt_eq, (D.glue.pullback D.leftInclusion).indexAt_eq]
  change D.transfer (.inl x) (D.selected x.val) x.val v = _
  rw [D.selected_of_mem_left x.property]
  exact D.transfer_self (D.mem_base_left x (D.leftCore.mem_baseSet_self x)) v

private theorem restrictRightInv_fiberMap_of_mem_left (x : D.right) (hx : x.val ∈ D.left)
    (v : D.RightModel) :
    D.restrictRightInv.fiberMap x v = D.overlapIso.inv.fiberMap ⟨x.val, hx, x.property⟩ v := by
  simp only [CoordinateHom.fiberMap_def, restrictRightInv, ContinuousMap.coe_mk,
    D.rightCore.indexAt_eq, (D.glue.pullback D.rightInclusion).indexAt_eq]
  change D.transfer (.inr x) (D.selected x.val) x.val (D.rightModel v) = _
  rw [D.selected_of_mem_left hx, D.transfer_right_left
      (D.mem_base_right x (D.rightCore.mem_baseSet_self x))
      (D.mem_base_left ⟨x.val,hx⟩ (D.leftCore.mem_baseSet_self _)),
    D.rightModel.symm_apply_apply]
  simp only [FiniteRankBundleCore.coordChange_self, ContinuousLinearMap.id_apply]
  rw [CoordinateHom.fiberMap_def]

private theorem restrictRightInv_fiberMap_of_notMem_left (x : D.right)
    (hx : x.val ∉ D.left) (v : D.RightModel) :
    D.restrictRightInv.fiberMap x v = D.rightModel v := by
  simp only [CoordinateHom.fiberMap_def, restrictRightInv, ContinuousMap.coe_mk,
    D.rightCore.indexAt_eq, (D.glue.pullback D.rightInclusion).indexAt_eq]
  change D.transfer (.inr x) (D.selected x.val) x.val (D.rightModel v) = _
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
        D.restrictRightInv_fiberMap_of_notMem_left x hx, D.rightModel.apply_symm_apply]
  inv_hom_id := hom_ext fun x ↦ ContinuousLinearMap.ext fun v ↦ by
    simp only [fiberMap_comp, fiberMap_id, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply]
    by_cases hx : x.val ∈ D.left
    · rw [D.restrictRightInv_fiberMap_of_mem_left x hx,
        D.restrictRightHom_fiberMap_of_mem_left x hx,
        Iso.fiberMap_inv_hom_id_apply]
    · rw [D.restrictRightInv_fiberMap_of_notMem_left x hx,
        D.restrictRightHom_fiberMap_of_notMem_left x hx, D.rightModel.symm_apply_apply]

/-- On the overlap, the actual local comparisons recover the original clutching isomorphism
in their preferred fibre coordinates. -/
theorem restrictIso_overlap_fiberMap (x : ↥(D.left ⊓ D.right)) (v : D.LeftModel) :
    D.restrictRightIso.hom.fiberMap (coverOverlapInr D.left D.right x) v =
      D.overlapIso.hom.fiberMap x
        (D.restrictLeftIso.hom.fiberMap (coverOverlapInl D.left D.right x) v) := by
  change D.restrictRightHom.fiberMap _ v =
    D.overlapIso.hom.fiberMap _ (D.restrictLeftHom.fiberMap _ v)
  rw [D.restrictLeftHom_fiberMap_apply]
  exact D.restrictRightHom_fiberMap_of_mem_left _ x.property.left v

/-- The two restriction isomorphisms agree on the full overlap through the supplied clutching
isomorphism. The two iterated source pullbacks have the same coordinates. -/
theorem pullbackMap_restrictIso_overlap :
    pullbackMap D.restrictRightIso.hom (coverOverlapInr D.left D.right) =
      pullbackMap D.restrictLeftIso.hom (coverOverlapInl D.left D.right) ≫ D.overlapIso.hom := by
  apply hom_ext
  intro x
  apply ContinuousLinearMap.ext
  intro v
  let l := coverOverlapInl D.left D.right
  let r := coverOverlapInr D.left D.right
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
