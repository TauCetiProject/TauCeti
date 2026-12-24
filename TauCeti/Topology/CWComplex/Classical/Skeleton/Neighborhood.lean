/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Push
public import TauCeti.Topology.CWComplex.Classical.Skeleton.CellDeformation

import TauCeti.Topology.Constructions.SumProd
import TauCeti.Topology.Homeomorph.SetCongr
import TauCeti.Topology.Homeomorph.Sigma

/-!
# The skeleton with the cores of its top cells removed

Let `C` be a relative CW complex and `n : ℕ`, and write `Xⁿ = skeletonLT C (n + 1)` and
`Xⁿ⁻¹ = skeletonLT C n` for the skeleta made of the cells of dimension at most `n` and below `n`.
Removing from `Xⁿ` the image `map n j '' ball 0 2⁻¹` of the inner half of every open `n`-cell
leaves `TauCeti.skeletonNeighborhood C n`: `Xⁿ⁻¹` together with the outer halves of the open
`n`-cells.  It is a neighbourhood of `Xⁿ⁻¹` in `Xⁿ`, and it deformation retracts onto `Xⁿ⁻¹`, so
`(Xⁿ, Xⁿ⁻¹)` is a good pair in the sense of Hatcher.

The deformation is one homotopy `TauCeti.skeletonNeighborhoodHomotopy C n` of the whole of
`Xⁿ`, starting at the identity.  Inside each closed `n`-cell, read through the characteristic map,
it pushes
points radially outwards: the point `y` of the closed unit ball moves along the segment from `y`
to `2 • y` if `‖y‖ ≤ 2⁻¹`, and to `‖y‖⁻¹ • y` otherwise.  It fixes `Xⁿ⁻¹` pointwise at all times,
keeps `skeletonNeighborhood C n` inside itself at all times, and at the end sends
`skeletonNeighborhood C n` into `Xⁿ⁻¹`.  Consequently the inclusion of pairs
`(Xⁿ, Xⁿ⁻¹) ⟶ (Xⁿ, skeletonNeighborhood C n)` is a homotopy equivalence of pairs, while in the
second pair `Xⁿ⁻¹` lies in the interior of the subspace and can
be excised.

Removing instead the closed inner halves `map n j '' closedBall 0 2⁻¹` leaves the open
neighbourhood `TauCeti.skeletonOpenNeighborhood C n` of `Xⁿ⁻¹`, which the same deformation keeps
inside itself. It serves excision for relative cohomology with values in a local system, which is
available for open subspaces.

## Main definitions

* `TauCeti.skeletonNeighborhood C n`: `Xⁿ` minus the inner halves of the open `n`-cells.
* `TauCeti.skeletonOpenNeighborhood C n`: `Xⁿ` minus the closed inner halves of the open
  `n`-cells.
* `TauCeti.skeletonNeighborhoodHomotopy C n`: the homotopy of `Xⁿ` from the identity to
  `TauCeti.skeletonNeighborhoodEndpoint C n`.
* `TauCeti.skeletonNeighborhoodHomotopyRel C n`: the same deformation read on
  `TauCeti.skeletonNeighborhood C n`, a homotopy relative to `Xⁿ⁻¹` from the identity to a map
  into `Xⁿ⁻¹`.

## Main results

* `TauCeti.isClosed_iUnion_map_closedBall`: the closed cores of radius `r < 1` of the open
  `n`-cells form a closed set.
* `TauCeti.skeletonLT_subset_interior_skeletonNeighborhood`: `skeletonNeighborhood C n` is a
  neighbourhood of `Xⁿ⁻¹` in `Xⁿ`.
* `TauCeti.skeletonNeighborhoodHomotopy_apply_of_mem`: the homotopy fixes `Xⁿ⁻¹`.
* `TauCeti.skeletonNeighborhoodHomotopy_mem`: the homotopy keeps
  `skeletonNeighborhood C n` inside itself.
* `TauCeti.skeletonNeighborhoodEndpoint_mem`: its endpoint sends
  `skeletonNeighborhood C n` into `Xⁿ⁻¹`.
* `TauCeti.isOpen_preimage_val_skeletonOpenNeighborhood`: `skeletonOpenNeighborhood C n` is open
  in `Xⁿ`.
* `TauCeti.skeletonNeighborhoodHomotopy_mem_skeletonOpenNeighborhood`: the homotopy keeps
  `skeletonOpenNeighborhood C n` inside itself.
* `TauCeti.openCellsAnnulusHomeomorph`: the intersection of `skeletonOpenNeighborhood C n` with
  the open `n`-cells is homeomorphic to the disjoint union of open annuli `2⁻¹ < ‖y‖ < 1`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.1 (good pairs) and Section 2.2, Lemma 2.34, whose proof uses that `(Xⁿ, Xⁿ⁻¹)` is a
  good pair.
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex unitInterval

universe u

namespace TauCeti

variable {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

/-- The `n`-skeleton `Xⁿ = skeletonLT C (n + 1)` of a relative CW complex with the inner half
`map n j '' ball 0 2⁻¹` of every open `n`-cell removed: `Xⁿ⁻¹ = skeletonLT C n` together with the
outer halves of the open `n`-cells.  It is a neighbourhood of `Xⁿ⁻¹` in `Xⁿ`
(`TauCeti.skeletonLT_subset_interior_skeletonNeighborhood`) which deformation retracts onto
`Xⁿ⁻¹` through `TauCeti.skeletonNeighborhoodHomotopy`. -/
def skeletonNeighborhood (n : ℕ) : Set X :=
  (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) \ ⋃ j : cell C n, map n j '' ball 0 2⁻¹

variable {C}

lemma mem_skeletonNeighborhood {n : ℕ} {x : X} :
    x ∈ skeletonNeighborhood C n ↔ x ∈ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) ∧
      ∀ (j : cell C n) (y : Fin n → ℝ), ‖y‖ < 2⁻¹ → map n j y ≠ x := by
  simp [skeletonNeighborhood]

variable (C)

lemma skeletonNeighborhood_subset_skeletonLT_succ (n : ℕ) :
    skeletonNeighborhood C n ⊆ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) :=
  sdiff_subset

variable {C}

/-- `Xⁿ⁻¹ = skeletonLT C n` lies in `Xⁿ` with the images of any `s ⊆ ball 0 1` in the `n`-cells
removed. This is shared by `TauCeti.skeletonNeighborhood C n` and
`TauCeti.skeletonOpenNeighborhood C n`. -/
private lemma skeletonLT_subset_diff_iUnion_image (n : ℕ) {s : Set (Fin n → ℝ)}
    (hs : s ⊆ ball 0 1) :
    (skeletonLT C (n : ℕ∞) : Set X) ⊆
      (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) \ ⋃ j : cell C n, map n j '' s := by
  refine fun x hx ↦ ⟨skeletonLT_mono (mod_cast n.le_succ) hx, ?_⟩
  simp only [mem_iUnion, mem_image, not_exists, not_and]
  rintro j y hy rfl
  exact map_notMem_skeletonLT j (mem_ball_zero_iff.1 (hs hy)) hx

/-- A point of a closed `n`-cell lies in `Xⁿ` with the images of `s ⊆ ball 0 1` in the `n`-cells
removed exactly when its coordinate lies outside `s`. -/
private lemma map_mem_diff_iUnion_image_iff {n : ℕ} {s : Set (Fin n → ℝ)} (hs : s ⊆ ball 0 1)
    (j : cell C n) {y : Fin n → ℝ} (hy : ‖y‖ ≤ 1) :
    map n j y ∈ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) \ ⋃ i : cell C n, map n i '' s ↔
      y ∉ s := by
  rcases hy.lt_or_eq with hy | hy
  · refine ⟨fun h hys ↦ h.2 (mem_iUnion.2 ⟨j, y, hys, rfl⟩),
      fun h ↦ ⟨map_mem_skeletonLT_succ j hy.le, ?_⟩⟩
    simp only [mem_iUnion, mem_image, not_exists, not_and]
    intro i z hz heq
    obtain ⟨_, rfl⟩ := (map_eq_map_iff (mem_ball_zero_iff.1 (hs hz)).le hy).1 heq
    exact h hz
  · -- A point of the boundary sphere lands in the cell frontier, inside `Xⁿ⁻¹`.
    exact iff_of_true
      (skeletonLT_subset_diff_iUnion_image n hs (map_mem_skeletonLT_of_norm_eq_one j hy))
      fun hys ↦ (mem_ball_zero_iff.1 (hs hys)).ne hy

lemma skeletonLT_subset_skeletonNeighborhood (n : ℕ) :
    (skeletonLT C (n : ℕ∞) : Set X) ⊆ skeletonNeighborhood C n :=
  skeletonLT_subset_diff_iUnion_image n (ball_subset_ball (by norm_num))

/-- **The closed cores of the open `n`-cells form a closed set**: for `r < 1`, the union over all
`n`-cells of the images of the closed ball of radius `r` under the characteristic maps is closed.
Each core lies in its open cell. A closed cell of dimension `n` meets the union only in its
own compact core; open cells of other dimensions are disjoint from it. -/
theorem isClosed_iUnion_map_closedBall (n : ℕ) {r : ℝ} (hr : r < 1) :
    IsClosed (⋃ j : cell C n, map n j '' closedBall 0 r) := by
  have hcore (j : cell C n) : map n j '' closedBall 0 r ⊆ openCell n j :=
    image_mono (closedBall_subset_ball hr)
  refine isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell (C := C) ?_ ?_
    fun m _ i ↦ ?_
  · exact iUnion_subset fun j ↦ (hcore j).trans (openCell_subset_complex n j)
  · convert isClosed_empty
    refine eq_empty_of_forall_notMem fun x ⟨hx, hxD⟩ ↦ ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    exact (disjointBase n j).notMem_of_mem_left (hcore j hj) hxD
  by_cases hm : m = n
  · subst hm
    right
    -- Only the core of `i` meets the closed cell of `i`: a point of another open `m`-cell lies
    -- neither in the open cell of `i` nor in its frontier, which is in `skeletonLT C m`.
    convert (isCompact_closedBall (0 : Fin m → ℝ) r |>.image_of_continuousOn
      ((continuousOn m i).mono (closedBall_subset_closedBall hr.le))).isClosed using 1
    refine subset_antisymm (fun x ⟨hx, hxi⟩ ↦ ?_) fun x hx ↦
      ⟨mem_iUnion.2 ⟨i, hx⟩, openCell_subset_closedCell m i (hcore i hx)⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    rw [← cellFrontier_union_openCell_eq_closedCell] at hxi
    obtain hxi | hxi := hxi
    · exact absurd (hcore j hj) fun h ↦ (disjoint_skeletonLT_openCell le_rfl).notMem_of_mem_left
        (cellFrontier_subset_skeletonLT m i hxi) h
    · obtain rfl : j = i := by
        by_contra hne
        exact (disjoint_openCell_of_ne (by simpa using hne)).notMem_of_mem_left (hcore j hj) hxi
      exact hj
  · left
    refine disjoint_iUnion_left.2 fun j ↦ ((disjoint_openCell_of_ne ?_).mono_left (hcore j))
    simp [Ne.symm hm]

/-- The radial push `TauCeti.radialPush 2⁻¹` of the closed unit ball, as a continuous map. -/
private def radialPushMap (n : ℕ) : C(I × (Fin n → ℝ), Fin n → ℝ) :=
  ⟨fun q ↦ radialPush 2⁻¹ q.1 q.2, continuous_radialPush (by norm_num)⟩

private lemma radialPushMap_of_norm_eq_one (n : ℕ) (t : I) (y : Fin n → ℝ) (hy : ‖y‖ = 1) :
    radialPushMap n (t, y) = y :=
  radialPush_of_norm_eq_one (by norm_num) (by norm_num) t hy

private lemma norm_radialPushMap_le_one (n : ℕ) (t : I) (y : Fin n → ℝ) (hy : ‖y‖ ≤ 1) :
    ‖radialPushMap n (t, y)‖ ≤ 1 :=
  norm_radialPush_le_one t hy

omit [T2Space X] in
/-- Through the characteristic map of an `n`-cell, the radial push of the cells is the radial
push of the closed unit ball. -/
private lemma cellDeformation_radialPushMap_map {n : ℕ} (t : I) (j : cell C n) {y : Fin n → ℝ}
    (hy : ‖y‖ ≤ 1) :
    cellDeformation (univ : Set (cell C n)) (radialPushMap n) (t, map n j y) =
      map n j (radialPush 2⁻¹ t y) :=
  cellDeformation_map (radialPushMap_of_norm_eq_one n) (mem_univ j) t hy

/-- A point of a closed `n`-cell belongs to the skeletal neighborhood exactly when it lies outside
the inner half of its cell. -/
@[simp]
lemma map_mem_skeletonNeighborhood_iff {n : ℕ} (j : cell C n) {y : Fin n → ℝ}
    (hy : ‖y‖ ≤ 1) : map n j y ∈ skeletonNeighborhood C n ↔ (2 : ℝ)⁻¹ ≤ ‖y‖ :=
  (map_mem_diff_iUnion_image_iff (ball_subset_ball (by norm_num)) j hy).trans
    (by rw [mem_ball_zero_iff, not_lt])

variable (C) in
/-- The radial push of the `n`-cells as a homotopy of `skeletonLT C (n + 1)`. -/
private def pushMap (n : ℕ) :
    C(I × (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X), (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) :=
  ⟨fun p ↦ ⟨cellDeformation (univ : Set (cell C n)) (radialPushMap n) (p.1, p.2),
      cellDeformation_mem (norm_radialPushMap_le_one n) p.1 p.2.property⟩,
    (continuous_cellDeformation univ (radialPushMap_of_norm_eq_one n)
      (norm_radialPushMap_le_one n)).subtype_mk _⟩

private lemma pushMap_apply_coe {n : ℕ} (p : I × (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) :
    (pushMap C n p : X) =
      cellDeformation (univ : Set (cell C n)) (radialPushMap n) (p.1, (p.2 : X)) :=
  (rfl)

variable (C) in
/-- The endpoint of `TauCeti.skeletonNeighborhoodHomotopy`: the self-map of
`Xⁿ = skeletonLT C (n + 1)`
which pushes the outer half of every open `n`-cell onto its boundary and expands the inner half
over the whole cell.  It sends `TauCeti.skeletonNeighborhood C n` into `Xⁿ⁻¹ = skeletonLT C n`. -/
def skeletonNeighborhoodEndpoint (n : ℕ) :
    C(skeletonLT C ((n + 1 : ℕ) : ℕ∞), skeletonLT C ((n + 1 : ℕ) : ℕ∞)) :=
  (pushMap C n).curry 1

variable (C) in
/-- The radial deformation of the `n`-skeleton `Xⁿ = skeletonLT C (n + 1)` of a relative CW
complex: inside each closed `n`-cell, read through the characteristic map, it moves `y` along the
segment from `y` to `2 • y` if `‖y‖ ≤ 2⁻¹` and to `‖y‖⁻¹ • y` otherwise.  It fixes
`Xⁿ⁻¹ = skeletonLT C n`, keeps `TauCeti.skeletonNeighborhood C n` inside itself, and ends at
`TauCeti.skeletonNeighborhoodEndpoint C n`. -/
def skeletonNeighborhoodHomotopy (n : ℕ) :
    (ContinuousMap.id _).Homotopy (skeletonNeighborhoodEndpoint C n) where
  toContinuousMap := pushMap C n
  map_zero_left x := by
    refine Subtype.ext ?_
    obtain hx | ⟨j, y, hy, hxy⟩ := mem_skeletonLT_succ_iff.1 x.property
    · exact cellDeformation_of_mem_skeletonLT hx
    · rw [ContinuousMap.toFun_eq_coe, pushMap_apply_coe, ContinuousMap.id_apply, ← hxy,
        cellDeformation_radialPushMap_map 0 j hy.le, radialPush_zero]
  map_one_left _ := rfl

private lemma coe_skeletonNeighborhoodHomotopy_apply {n : ℕ} (t : I)
    (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) :
    (skeletonNeighborhoodHomotopy C n (t, x) : X) =
      cellDeformation (univ : Set (cell C n)) (radialPushMap n) (t, (x : X)) :=
  (rfl)

/-- On a closed `n`-cell, the skeletal deformation is the straight-line homotopy
`TauCeti.radialPush 2⁻¹` to the scaled radial retraction, read through the characteristic map. -/
lemma skeletonNeighborhoodHomotopy_map {n : ℕ} (t : I) (j : cell C n)
    {y : Fin n → ℝ} (hy : ‖y‖ ≤ 1)
    (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) (hx : (x : X) = map n j y) :
    ((skeletonNeighborhoodHomotopy C n (t, x) : X)) = map n j (radialPush 2⁻¹ t y) := by
  rw [coe_skeletonNeighborhoodHomotopy_apply, hx, cellDeformation_radialPushMap_map t j hy]

/-- The deformation fixes `Xⁿ⁻¹ = skeletonLT C n` pointwise. -/
@[simp]
lemma skeletonNeighborhoodHomotopy_apply_of_mem {n : ℕ} (t : I)
    (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) (hx : (x : X) ∈ (skeletonLT C n : Set X)) :
    skeletonNeighborhoodHomotopy C n (t, x) = x :=
  Subtype.ext (cellDeformation_of_mem_skeletonLT hx)

/-- The endpoint of the deformation fixes `Xⁿ⁻¹ = skeletonLT C n` pointwise. -/
@[simp]
lemma skeletonNeighborhoodEndpoint_apply_of_mem {n : ℕ}
    (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X))
    (hx : (x : X) ∈ (skeletonLT C n : Set X)) :
    skeletonNeighborhoodEndpoint C n x = x := by
  rw [← (skeletonNeighborhoodHomotopy C n).apply_one,
    skeletonNeighborhoodHomotopy_apply_of_mem 1 x hx]

/-- The deformation keeps `Xⁿ` with the images of `s ⊆ ball 0 1` in the `n`-cells removed inside
itself at every time, when `s` contains every point of norm at most that of one of its points: the
radial push does not decrease norms. This is shared by `TauCeti.skeletonNeighborhood C n` and
`TauCeti.skeletonOpenNeighborhood C n`. -/
private lemma skeletonNeighborhoodHomotopy_mem_diff_iUnion_image {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : s ⊆ ball 0 1) (hmono : ∀ ⦃y z : Fin n → ℝ⦄, ‖y‖ ≤ ‖z‖ → z ∈ s → y ∈ s) (t : I)
    (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X))
    (hx : (x : X) ∈ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) \ ⋃ j : cell C n, map n j '' s) :
    (skeletonNeighborhoodHomotopy C n (t, x) : X) ∈
      (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) \ ⋃ j : cell C n, map n j '' s := by
  obtain hx' | ⟨j, y, hy, hxy⟩ := mem_skeletonLT_succ_iff.1 x.property
  · rw [skeletonNeighborhoodHomotopy_apply_of_mem t x hx']
    exact hx
  rw [← hxy, map_mem_diff_iUnion_image_iff hs j hy.le] at hx
  rw [skeletonNeighborhoodHomotopy_map t j hy.le x hxy.symm,
    map_mem_diff_iUnion_image_iff hs j (norm_radialPush_le_one t hy.le)]
  exact fun h ↦ hx (hmono (norm_le_norm_radialPush (by norm_num) (by norm_num) t hy.le) h)

/-- The deformation keeps `TauCeti.skeletonNeighborhood C n` inside itself at every time. -/
lemma skeletonNeighborhoodHomotopy_mem {n : ℕ} (t : I)
    (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X))
    (hx : (x : X) ∈ skeletonNeighborhood C n) :
    (skeletonNeighborhoodHomotopy C n (t, x) : X) ∈ skeletonNeighborhood C n :=
  skeletonNeighborhoodHomotopy_mem_diff_iUnion_image (ball_subset_ball (by norm_num))
    (fun _ _ h hz ↦ mem_ball_zero_iff.2 (h.trans_lt (mem_ball_zero_iff.1 hz))) t x hx

/-- The endpoint of the deformation sends `TauCeti.skeletonNeighborhood C n` into
`Xⁿ⁻¹ = skeletonLT C n`. -/
lemma skeletonNeighborhoodEndpoint_mem {n : ℕ} (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X))
    (hx : (x : X) ∈ skeletonNeighborhood C n) :
    (skeletonNeighborhoodEndpoint C n x : X) ∈ (skeletonLT C n : Set X) := by
  obtain hx' | ⟨j, y, hy, hxy⟩ := mem_skeletonLT_succ_iff.1 x.property
  · rw [← (skeletonNeighborhoodHomotopy C n).apply_one,
      skeletonNeighborhoodHomotopy_apply_of_mem 1 x hx']
    exact hx'
  have hy2 : (2 : ℝ)⁻¹ ≤ ‖y‖ := not_lt.1 fun h ↦ (mem_skeletonNeighborhood.1 hx).2 j y h hxy
  rw [← (skeletonNeighborhoodHomotopy C n).apply_one, coe_skeletonNeighborhoodHomotopy_apply, ← hxy,
    cellDeformation_radialPushMap_map 1 j hy.le]
  exact map_mem_skeletonLT_of_norm_eq_one j (norm_radialPush_one (by norm_num) hy2)

variable (C) in
/-- **The skeletal neighbourhood deforms onto the `(n-1)`-skeleton relative to it.** The
deformation `TauCeti.skeletonNeighborhoodHomotopy` of `Xⁿ`, read on the points of
`N = TauCeti.skeletonNeighborhood C n`, is a homotopy relative to `Xⁿ⁻¹ = skeletonLT C n` from the
identity of `N` to a map with values in `Xⁿ⁻¹`. -/
def skeletonNeighborhoodHomotopyRel (n : ℕ) :
    (ContinuousMap.id (skeletonNeighborhood C n)).HomotopyRel
      ⟨fun x ↦ ⟨skeletonNeighborhoodEndpoint C n ⟨x, skeletonNeighborhood_subset_skeletonLT_succ C n
          x.property⟩, skeletonLT_subset_skeletonNeighborhood n (skeletonNeighborhoodEndpoint_mem _
              x.property)⟩,
        by fun_prop⟩
      (Subtype.val ⁻¹' (skeletonLT C n : Set X)) where
  toFun z := ⟨skeletonNeighborhoodHomotopy C n
      (z.1, ⟨z.2, skeletonNeighborhood_subset_skeletonLT_succ C n z.2.property⟩),
    skeletonNeighborhoodHomotopy_mem _ _ z.2.property⟩
  continuous_toFun := by fun_prop
  map_zero_left x := Subtype.ext <| by
    -- Read the deformation of `Xⁿ` on the points of `N`, as points of `X`.
    change (skeletonNeighborhoodHomotopy C n (0, _) : X) = x
    rw [ContinuousMap.Homotopy.apply_zero]
    rfl
  map_one_left x := Subtype.ext <| by
    -- As above, read the deformation on the points of `N`.
    change (skeletonNeighborhoodHomotopy C n (1, _) : X) = skeletonNeighborhoodEndpoint C n _
    rw [ContinuousMap.Homotopy.apply_one]
  prop' t x hx := Subtype.ext <| by
    -- As above, read the deformation on the points of `N`.
    change (skeletonNeighborhoodHomotopy C n (t, _) : X) = x
    rw [skeletonNeighborhoodHomotopy_apply_of_mem t
      ⟨x.val, skeletonNeighborhood_subset_skeletonLT_succ C n x.property⟩ (by exact hx)]

/-- `TauCeti.skeletonNeighborhoodHomotopyRel C n` is the deformation
`TauCeti.skeletonNeighborhoodHomotopy C n` of `Xⁿ`, read on the points of
`TauCeti.skeletonNeighborhood C n`. -/
@[simp]
lemma coe_skeletonNeighborhoodHomotopyRel_apply {n : ℕ} (t : I)
    (x : skeletonNeighborhood C n) :
    (skeletonNeighborhoodHomotopyRel C n (t, x) : X) =
      skeletonNeighborhoodHomotopy C n
        (t, ⟨x, skeletonNeighborhood_subset_skeletonLT_succ C n x.property⟩) :=
  (rfl)

/-! ### The open skeletal neighbourhood -/

variable (C) in
/-- The `n`-skeleton `Xⁿ = skeletonLT C (n + 1)` of a relative CW complex with the closed inner
half `map n j '' closedBall 0 2⁻¹` of every open `n`-cell removed: `Xⁿ⁻¹ = skeletonLT C n` together
with the open outer halves of the open `n`-cells. It is an open neighbourhood of `Xⁿ⁻¹` in `Xⁿ`
(`TauCeti.isOpen_preimage_val_skeletonOpenNeighborhood`,
`TauCeti.skeletonLT_subset_skeletonOpenNeighborhood`) which the deformation
`TauCeti.skeletonNeighborhoodHomotopy` keeps inside itself
(`TauCeti.skeletonNeighborhoodHomotopy_mem_skeletonOpenNeighborhood`) and, at its end, sends into
`Xⁿ⁻¹`. Its openness is what excision for relative cohomology with values in a local system
needs of the subspace of a pair. -/
def skeletonOpenNeighborhood (n : ℕ) : Set X :=
  (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) \ ⋃ j : cell C n, map n j '' closedBall 0 2⁻¹

/-- Membership in `TauCeti.skeletonOpenNeighborhood C n`: a point of `Xⁿ` that is not the image of
a point of norm at most `2⁻¹` under the characteristic map of any `n`-cell. -/
lemma mem_skeletonOpenNeighborhood {n : ℕ} {x : X} :
    x ∈ skeletonOpenNeighborhood C n ↔ x ∈ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) ∧
      ∀ (j : cell C n) (y : Fin n → ℝ), ‖y‖ ≤ 2⁻¹ → map n j y ≠ x := by
  simp [skeletonOpenNeighborhood]

variable (C) in
lemma skeletonOpenNeighborhood_subset_skeletonLT_succ (n : ℕ) :
    skeletonOpenNeighborhood C n ⊆ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) :=
  sdiff_subset

variable (C) in
lemma skeletonOpenNeighborhood_subset_skeletonNeighborhood (n : ℕ) :
    skeletonOpenNeighborhood C n ⊆ skeletonNeighborhood C n :=
  sdiff_subset_sdiff_right <| iUnion_mono fun _ ↦ image_mono ball_subset_closedBall

lemma skeletonLT_subset_skeletonOpenNeighborhood (n : ℕ) :
    (skeletonLT C (n : ℕ∞) : Set X) ⊆ skeletonOpenNeighborhood C n :=
  skeletonLT_subset_diff_iUnion_image n (closedBall_subset_ball (by norm_num))

variable (C) in
/-- **`TauCeti.skeletonOpenNeighborhood C n` is open in `Xⁿ = skeletonLT C (n + 1)`**: its
complement there is the union of the closed cores of radius `2⁻¹` of the open `n`-cells. -/
theorem isOpen_preimage_val_skeletonOpenNeighborhood (n : ℕ) :
    IsOpen (Subtype.val ⁻¹' skeletonOpenNeighborhood C n :
      Set (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) := by
  convert ((isClosed_iUnion_map_closedBall (C := C) n (r := 2⁻¹) (by norm_num)).preimage
    continuous_subtypeVal).isOpen_compl using 1
  ext x
  exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨x.property, hx⟩⟩

variable (C) in
/-- **`TauCeti.skeletonNeighborhood C n` is a neighbourhood of `Xⁿ⁻¹ = skeletonLT C n` in
`Xⁿ = skeletonLT C (n + 1)`**: it contains the open neighbourhood
`TauCeti.skeletonOpenNeighborhood C n` of `Xⁿ⁻¹`. -/
theorem skeletonLT_subset_interior_skeletonNeighborhood (n : ℕ) :
    (Subtype.val ⁻¹' (skeletonLT C n : Set X) : Set (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) ⊆
      interior (Subtype.val ⁻¹' skeletonNeighborhood C n) :=
  fun _ hx ↦ interior_maximal (preimage_mono (skeletonOpenNeighborhood_subset_skeletonNeighborhood
    C n)) (isOpen_preimage_val_skeletonOpenNeighborhood C n)
    (skeletonLT_subset_skeletonOpenNeighborhood n hx)

/-- A point of a closed `n`-cell belongs to the open skeletal neighbourhood exactly when it lies
outside the closed inner half of its cell. -/
@[simp]
lemma map_mem_skeletonOpenNeighborhood_iff {n : ℕ} (j : cell C n) {y : Fin n → ℝ}
    (hy : ‖y‖ ≤ 1) : map n j y ∈ skeletonOpenNeighborhood C n ↔ (2 : ℝ)⁻¹ < ‖y‖ :=
  (map_mem_diff_iUnion_image_iff (closedBall_subset_ball (by norm_num)) j hy).trans
    (by rw [mem_closedBall_zero_iff, not_le])

/-- The deformation `TauCeti.skeletonNeighborhoodHomotopy` keeps
`TauCeti.skeletonOpenNeighborhood C n` inside itself at every time. -/
lemma skeletonNeighborhoodHomotopy_mem_skeletonOpenNeighborhood {n : ℕ} (t : I)
    (x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X))
    (hx : (x : X) ∈ skeletonOpenNeighborhood C n) :
    (skeletonNeighborhoodHomotopy C n (t, x) : X) ∈ skeletonOpenNeighborhood C n :=
  skeletonNeighborhoodHomotopy_mem_diff_iUnion_image (closedBall_subset_ball (by norm_num))
    (fun _ _ h hz ↦ mem_closedBall_zero_iff.2 (h.trans (mem_closedBall_zero_iff.1 hz))) t x hx

variable (C) in
/-- The intersection of `TauCeti.skeletonOpenNeighborhood C n` with the open `n`-cells is
homeomorphic to the disjoint union of the open annuli `{y : Fin n → ℝ | ‖y‖ ∈ Set.Ioo 2⁻¹ 1}`, one
for each `n`-cell. -/
def openCellsAnnulusHomeomorph (n : ℕ) :
    ((Subtype.val ⁻¹' skeletonOpenNeighborhood C n ∩
        (Subtype.val ⁻¹' (skeletonLT C (n : ℕ∞) : Set X))ᶜ :
      Set (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) : Type u) ≃ₜ
    Σ _ : cell C n, {y : Fin n → ℝ | ‖y‖ ∈ Set.Ioo (2⁻¹ : ℝ) 1} :=
  let t : cell C n → Set (ball (0 : Fin n → ℝ) 1) := fun _ ↦ {y | (2 : ℝ)⁻¹ < ‖(y : Fin n → ℝ)‖}
  have hiff (x : ((Subtype.val ⁻¹' (skeletonLT C (n : ℕ∞) : Set X))ᶜ :
      Set (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X))) :
      x ∈ Subtype.val ⁻¹' (Subtype.val ⁻¹' skeletonOpenNeighborhood C n) ↔
        openCellsHomeomorph (C := C) n x ∈ univ.sigma t := by
    have hx := (openCellsHomeomorph (C := C) n).symm_apply_apply x
    have hmap : map n (openCellsHomeomorph (C := C) n x).1
        (openCellsHomeomorph (C := C) n x).2 = (x.val : X) := by
      rw [← openCellsHomeomorph_symm_apply_coe (C := C) n, hx]
    simp only [mem_preimage, mem_sigma_iff, mem_univ, true_and, t, mem_ofPred_eq]
    rw [← hmap, map_mem_skeletonOpenNeighborhood_iff (C := C) _
      (mem_ball_zero_iff.1 (openCellsHomeomorph (C := C) n x).2.property).le]
  have hA : {y : Fin n → ℝ | ‖y‖ ∈ Set.Ioo (2⁻¹ : ℝ) 1} ⊆ ball (0 : Fin n → ℝ) 1 :=
    fun _ hy ↦ mem_ball_zero_iff.2 hy.2
  have hsub : Subtype.val ⁻¹' (Subtype.val ⁻¹' skeletonOpenNeighborhood C n ∩
        (Subtype.val ⁻¹' (skeletonLT C (n : ℕ∞) : Set X))ᶜ :
      Set (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) =
      (Subtype.val ⁻¹' (Subtype.val ⁻¹' skeletonOpenNeighborhood C n) :
        Set ((Subtype.val ⁻¹' (skeletonLT C (n : ℕ∞) : Set X))ᶜ :
          Set (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X))) := by
    ext x
    simp
  (Homeomorph.Set.preimageVal inter_subset_right).symm.trans <|
    (Homeomorph.setCongr hsub).trans <|
      ((openCellsHomeomorph (C := C) n).subtype hiff).trans <|
        (Homeomorph.Set.univSigma t).trans <|
          Homeomorph.sigmaCongrRight fun _ ↦
            (Homeomorph.setCongr (by ext ⟨y, hy⟩; simp [t, mem_ball_zero_iff.1 hy])).trans
              (Homeomorph.Set.preimageVal hA)

/-- The inverse of `TauCeti.openCellsAnnulusHomeomorph` sends a point in the `i`-th open annulus to
its image under the characteristic map of `i`. -/
@[simp]
lemma openCellsAnnulusHomeomorph_symm_apply_coe (n : ℕ)
    (p : Σ _ : cell C n, {y : Fin n → ℝ | ‖y‖ ∈ Set.Ioo (2⁻¹ : ℝ) 1}) :
    (((openCellsAnnulusHomeomorph C n).symm p).val : X) = map n p.1 p.2 := by
  simp only [openCellsAnnulusHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
    Homeomorph.Set.preimageVal_apply, Homeomorph.setCongr_symm_apply,
    Homeomorph.subtype_symm_apply_coe, Homeomorph.sigmaCongrRight_symm,
    Homeomorph.sigmaCongrRight_apply, Homeomorph.Set.coe_univSigma_symm_apply,
    openCellsHomeomorph_symm_apply_coe]
  congr 1
  exact congrArg (fun q : ball (0 : Fin n → ℝ) 1 ↦ (q : Fin n → ℝ))
    (congrArg Subtype.val (Homeomorph.Set.preimageVal_symm_apply _ p.2))

/-- A point lying in the open `n`-cell `i` and in `TauCeti.skeletonOpenNeighborhood C n` is sent by
`TauCeti.openCellsAnnulusHomeomorph` to the summand indexed by `i`, with coordinate its image under
the inverse characteristic map of `i`. -/
lemma openCellsAnnulusHomeomorph_apply {n : ℕ} {i : cell C n}
    {x : ((Subtype.val ⁻¹' skeletonOpenNeighborhood C n ∩
        (Subtype.val ⁻¹' (skeletonLT C (n : ℕ∞) : Set X))ᶜ :
      Set (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)) : Type u)}
    (hx : (x.val : X) ∈ openCell (C := C) n i) :
    openCellsAnnulusHomeomorph C n x = ⟨i, ⟨(map n i).symm x.val, by
      have hy := map_symm_mem_ball n hx
      have hopen : (x.val : X) ∈ skeletonOpenNeighborhood C n := x.property.1
      rw [← map_map_symm n hx,
        map_mem_skeletonOpenNeighborhood_iff (C := C) i (mem_ball_zero_iff.1 hy).le] at hopen
      exact ⟨hopen, mem_ball_zero_iff.1 hy⟩⟩⟩ :=
  (openCellsAnnulusHomeomorph C n).symm.injective <| Subtype.ext <| Subtype.ext <| by
    rw [Homeomorph.symm_apply_apply, openCellsAnnulusHomeomorph_symm_apply_coe, map_map_symm n hx]

end TauCeti
