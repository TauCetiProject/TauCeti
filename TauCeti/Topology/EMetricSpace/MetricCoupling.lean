/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Weak
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import TauCeti.Topology.MetricSpace.HausdorffDistance

import TauCeti.Data.ENNReal.Operations
import TauCeti.Topology.EMetricSpace.Continuity

/-!
# Metric couplings of two extended pseudometric spaces

Two extended pseudometric spaces `X` and `Y` can be compared only after placing them in a common
space. The most economical common space is their disjoint union `X ⊕ Y`, equipped with an extended
pseudometric that restricts to the given distances on `X` and on `Y`. Such a pseudometric is
determined by its *cross distances* `f x y` between a point of `X` and a point of `Y`, and
`TauCeti.IsMetricCoupling f` says that these cross distances, together with the distances of `X` and
`Y`, satisfy the triangle inequality on `X ⊕ Y`
(`TauCeti.isMetricCoupling_iff_exists_pseudoEMetricSpace`). Sturm calls such a pseudometric on the
disjoint union a *coupling* of the two metrics, by analogy with couplings of two measures; here its
cross distances `f` are called a *metric coupling* of `X` and `Y`.

Metric couplings are the metric half of Sturm's transportation distance between metric-measure
spaces, `TauCeti.sturmEDist`, which minimises a transport cost over a metric coupling and a
coupling of the two measures, and of the Gromov–Prokhorov distance
`TauCeti.gromovProkhorovEDist`, which minimises a Lévy–Prokhorov distance over metric couplings.
These distances use the following facts proved here.

* In any metric coupling, the discrepancy between two within-space distances is bounded by the
  sum of the two cross distances.

* Every pair of isometric embeddings into a common space induces a metric coupling
  (`TauCeti.IsMetricCoupling.of_isometry`); in particular the distance of `X` is a metric coupling
  of `X` with itself, and two spaces can always be glued at a point
  (`TauCeti.isMetricCoupling_edist_add_edist`).
* Metric couplings of `X` with `Y` and of `Y` with `Z` glue to a metric coupling of `X` with `Z`,
  whose cross distance is the length of the shortest path through `Y`
  (`TauCeti.IsMetricCoupling.comp`). This is the metric gluing behind the triangle inequality.
* The cross distances are `1`-Lipschitz in each variable, hence jointly continuous
  (`TauCeti.IsMetricCoupling.continuous`), so they are measurable whenever the open sets of
  `X × Y` are.
* The glued pseudometric itself, `TauCeti.IsMetricCoupling.pseudoEMetricSpace`, places measures on
  `X` and on `Y` in one space, where they can be compared by the Lévy–Prokhorov distance. The
  points of `Y` at cross distance less than `a` from a set of `X` form an open set
  (`TauCeti.IsMetricCoupling.isOpen_setOf_exists_lt`).

The cross distances take values in `[0, ∞]`. On ordinary pseudometric spaces this is no extra
generality where it matters: a metric coupling with one finite cross distance has only finite ones
(`TauCeti.IsMetricCoupling.ne_top_iff`), so a metric coupling is either a finite pseudometric
coupling or identically `∞`.

## Main definitions

* `TauCeti.IsMetricCoupling f`: the cross distances `f : X → Y → ℝ≥0∞` extend the distances of `X`
  and `Y` to an extended pseudometric on `X ⊕ Y`.
* `TauCeti.IsMetricCoupling.pseudoEMetricSpace hf`: that extended pseudometric on `X ⊕ Y`.

## Main statements

* `TauCeti.IsMetricCoupling.edist_edist_le_add`: the two cross distances bound the change
  in within-space distance.

* `TauCeti.isMetricCoupling_iff_exists_pseudoEMetricSpace`: the characterization by extended
  pseudometrics on the disjoint union.
* `TauCeti.IsMetricCoupling.swap`, `TauCeti.IsMetricCoupling.of_isometry`,
  `TauCeti.isMetricCoupling_edist`, `TauCeti.isMetricCoupling_const`,
  `TauCeti.isMetricCoupling_top` and `TauCeti.isMetricCoupling_edist_add_edist`: the basic
  constructions.
* `TauCeti.IsMetricCoupling.comp`: gluing two metric couplings along a common space.
* `TauCeti.IsMetricCoupling.exists_forall_apply_eq_mul`: multiplying the cross distances by the
  factor by which two maps multiply the distances of the two spaces.
* `TauCeti.IsMetricCoupling.edist_sum_ne_top`, `TauCeti.IsMetricCoupling.isometry_inl`,
  `TauCeti.IsMetricCoupling.isometry_inr` and `TauCeti.IsMetricCoupling.compactSpace`: finiteness,
  the two inclusion isometries and compactness for the glued pseudometric.
* `TauCeti.IsMetricCoupling.continuous`: joint continuity of the cross distances.
* `TauCeti.IsMetricCoupling.isOpen_setOf_exists_lt`: cross thickenings are open.
* `TauCeti.IsMetricCoupling.hausdorffEDist_range_inl_inr` and
  `TauCeti.IsMetricCoupling.hausdorffEDist_comp_le`: the Hausdorff edistance between the two
  carriers, and its subadditivity under composition.
* `TauCeti.IsMetricCoupling.iInf_right_le_hausdorffEDist` and
  `TauCeti.IsMetricCoupling.iInf_left_le_hausdorffEDist`: it bounds the cross distance from each
  point to the other space.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper
  no. 14; read in arXiv:1202.5464v1, Lemma 4.2, p. 7, for
  `TauCeti.IsMetricCoupling.hausdorffEDist_comp_le`.
* K.-T. Sturm, *On the geometry of metric measure spaces. I*, Acta Math. 196 (2006), 65--131,
  §3.1, where a pseudometric on `X ⊔ Y` restricting to the two given metrics is called a coupling
  of them.
* D. Burago, Yu. Burago and S. Ivanov, *A Course in Metric Geometry*, GSM 33, AMS 2001, §7.3,
  where the same metrics on disjoint unions realize the Gromov–Hausdorff distance.
-/

public section

open scoped ENNReal

namespace TauCeti

variable {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]

/-- A **metric coupling** of `X` and `Y`: the cross distances `f x y` extend the distances of `X`
and `Y` to an extended pseudometric on the disjoint union `X ⊕ Y`
(`TauCeti.isMetricCoupling_iff_exists_pseudoEMetricSpace`). The four fields are the triangle
inequalities of the triangles with vertices in both spaces; the remaining ones hold in `X` and in
`Y`. -/
structure IsMetricCoupling (f : X → Y → ℝ≥0∞) : Prop where
  /-- Moving the point of `X` changes a cross distance by at most the distance moved. -/
  le_edist_add_left (x x' : X) (y : Y) : f x y ≤ edist x x' + f x' y
  /-- Moving the point of `Y` changes a cross distance by at most the distance moved. -/
  le_add_edist_right (x : X) (y y' : Y) : f x y ≤ f x y' + edist y' y
  /-- Two points of `X` are no farther apart than their cross distances to a point of `Y`. -/
  edist_left_le (x x' : X) (y : Y) : edist x x' ≤ f x y + f x' y
  /-- Two points of `Y` are no farther apart than their cross distances to a point of `X`. -/
  edist_right_le (x : X) (y y' : Y) : edist y y' ≤ f x y + f x y'

namespace IsMetricCoupling

variable {f : X → Y → ℝ≥0∞}

/-- The extended pseudometric on `X ⊕ Y` glued from a metric coupling `f`: it restricts to the
distances of `X` and of `Y`, and its cross distances are given by `f`. It is not an instance, since
it depends on the coupling. -/
@[instance_reducible]
noncomputable def pseudoEMetricSpace (hf : IsMetricCoupling f) : PseudoEMetricSpace (X ⊕ Y) where
  edist := Sum.elim (fun x ↦ Sum.elim (edist x) (f x)) fun y ↦ Sum.elim (fun x ↦ f x y) (edist y)
  edist_self := by rintro (x | y) <;> simp
  edist_comm := by rintro (x | y) (x' | y') <;> simp [edist_comm]
  edist_triangle := by
    rintro (x | y) (x' | y') (x'' | y'') <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · exact edist_triangle x x' x''
    · exact hf.le_edist_add_left x x' y''
    · exact hf.edist_left_le x x'' y'
    · exact hf.le_add_edist_right x y'' y'
    · rw [add_comm, edist_comm]
      exact hf.le_edist_add_left x'' x' y
    · exact hf.edist_right_le x' y y''
    · rw [add_comm, edist_comm]
      exact hf.le_add_edist_right x'' y y'
    · exact edist_triangle y y' y''

@[simp]
theorem pseudoEMetricSpace_edist_inl_inl (hf : IsMetricCoupling f) (x x' : X) :
    hf.pseudoEMetricSpace.edist (.inl x) (.inl x') = edist x x' := (rfl)

@[simp]
theorem pseudoEMetricSpace_edist_inr_inr (hf : IsMetricCoupling f) (y y' : Y) :
    hf.pseudoEMetricSpace.edist (.inr y) (.inr y') = edist y y' := (rfl)

@[simp]
theorem pseudoEMetricSpace_edist_inl_inr (hf : IsMetricCoupling f) (x : X) (y : Y) :
    hf.pseudoEMetricSpace.edist (.inl x) (.inr y) = f x y := (rfl)

@[simp]
theorem pseudoEMetricSpace_edist_inr_inl (hf : IsMetricCoupling f) (y : Y) (x : X) :
    hf.pseudoEMetricSpace.edist (.inr y) (.inl x) = f x y := (rfl)

/-- Finiteness of the cross distances makes every distance in the glued pseudometric finite. -/
theorem edist_sum_ne_top {X' Y' : Type*} [PseudoMetricSpace X'] [PseudoMetricSpace Y']
    {f : X' → Y' → ℝ≥0∞} (hf : IsMetricCoupling f) (hfin : ∀ x y, f x y ≠ ∞) :
    letI := hf.pseudoEMetricSpace
    ∀ z z' : X' ⊕ Y', edist z z' ≠ ∞ := by
  let _ := hf.pseudoEMetricSpace
  rintro (x | y) (x' | y')
  · simpa only [hf.pseudoEMetricSpace_edist_inl_inl] using _root_.edist_ne_top x x'
  · simpa only [hf.pseudoEMetricSpace_edist_inl_inr] using hfin x y'
  · simpa only [hf.pseudoEMetricSpace_edist_inr_inl] using hfin x' y
  · simpa only [hf.pseudoEMetricSpace_edist_inr_inr] using _root_.edist_ne_top y y'

/-- The left inclusion is an isometry for the glued extended pseudometric. -/
theorem isometry_inl {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f) :
    letI := hf.pseudoEMetricSpace
    Isometry (Sum.inl : X → X ⊕ Y) := by
  let _ := hf.pseudoEMetricSpace
  exact fun x x' ↦ hf.pseudoEMetricSpace_edist_inl_inl x x'

/-- The right inclusion is an isometry for the glued extended pseudometric. -/
theorem isometry_inr {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f) :
    letI := hf.pseudoEMetricSpace
    Isometry (Sum.inr : Y → X ⊕ Y) := by
  let _ := hf.pseudoEMetricSpace
  exact fun y y' ↦ hf.pseudoEMetricSpace_edist_inr_inr y y'

/-- The disjoint sum of compact spaces, with the topology glued by a metric coupling, is compact. -/
theorem compactSpace [CompactSpace X] [CompactSpace Y]
    {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f) :
    letI := hf.pseudoEMetricSpace
    letI : TopologicalSpace (X ⊕ Y) :=
      hf.pseudoEMetricSpace.toUniformSpace.toTopologicalSpace
    CompactSpace (X ⊕ Y) := by
  let _ := hf.pseudoEMetricSpace
  let _ : TopologicalSpace (X ⊕ Y) :=
    hf.pseudoEMetricSpace.toUniformSpace.toTopologicalSpace
  exact ⟨by
    rw [← Set.range_inl_union_range_inr]
    exact (isCompact_range hf.isometry_inl.continuous).union
      (isCompact_range hf.isometry_inr.continuous)⟩

end IsMetricCoupling

/-- **Metric couplings are pseudometrics on the disjoint union.** A function `f : X → Y → ℝ≥0∞`
is a metric coupling exactly when there is an extended pseudometric on `X ⊕ Y` restricting to the
distances of `X` and `Y` and with cross distances `f`. -/
theorem isMetricCoupling_iff_exists_pseudoEMetricSpace {f : X → Y → ℝ≥0∞} :
    IsMetricCoupling f ↔ ∃ d : PseudoEMetricSpace (X ⊕ Y),
      (∀ x x' : X, d.edist (.inl x) (.inl x') = edist x x') ∧
      (∀ y y' : Y, d.edist (.inr y) (.inr y') = edist y y') ∧
      ∀ x y, d.edist (.inl x) (.inr y) = f x y := by
  constructor
  · intro hf
    exact ⟨hf.pseudoEMetricSpace, hf.pseudoEMetricSpace_edist_inl_inl,
      hf.pseudoEMetricSpace_edist_inr_inr, hf.pseudoEMetricSpace_edist_inl_inr⟩
  · rintro ⟨d, hX, hY, hXY⟩
    refine ⟨fun x x' y ↦ ?_, fun x y y' ↦ ?_, fun x x' y ↦ ?_, fun x y y' ↦ ?_⟩
    · rw [← hX, ← hXY, ← hXY]
      exact d.edist_triangle _ _ _
    · rw [← hY, ← hXY, ← hXY]
      exact d.edist_triangle _ _ _
    · rw [← hX, ← hXY, ← hXY, d.edist_comm (.inl x') (.inr y)]
      exact d.edist_triangle _ _ _
    · rw [← hY, ← hXY, ← hXY, d.edist_comm (.inl x) (.inr y)]
      exact d.edist_triangle _ _ _

/-- Two isometric embeddings into a common space induce the metric coupling of their cross
distances. -/
theorem IsMetricCoupling.of_isometry {T : X → Z} {S : Y → Z} (hT : Isometry T) (hS : Isometry S) :
    IsMetricCoupling fun x y ↦ edist (T x) (S y) where
  le_edist_add_left x x' y := hT x x' ▸ edist_triangle (T x) (T x') (S y)
  le_add_edist_right x y y' := hS y' y ▸ edist_triangle (T x) (S y') (S y)
  edist_left_le x x' y := hT x x' ▸ edist_comm (T x') (S y) ▸ edist_triangle (T x) (S y) (T x')
  edist_right_le x y y' := hS y y' ▸ edist_comm (T x) (S y) ▸ edist_triangle (S y) (T x) (S y')

/-- The distance of `X` is a metric coupling of `X` with itself. -/
theorem isMetricCoupling_edist : IsMetricCoupling fun x x' : X ↦ edist x x' :=
  IsMetricCoupling.of_isometry isometry_id isometry_id

/-- A constant cross distance `c` is a metric coupling as soon as both diameters are at most
`2 * c`: every point of `X` is placed at distance `c` from every point of `Y`. -/
theorem isMetricCoupling_const {c : ℝ≥0∞} (hX : Metric.ediam (Set.univ : Set X) ≤ 2 * c)
    (hY : Metric.ediam (Set.univ : Set Y) ≤ 2 * c) :
    IsMetricCoupling fun (_ : X) (_ : Y) ↦ c where
  le_edist_add_left _ _ _ := le_add_self
  le_add_edist_right _ _ _ := le_self_add
  edist_left_le x x' _ := (Metric.edist_le_ediam_of_mem (Set.mem_univ x) (Set.mem_univ x')).trans
    (hX.trans_eq (two_mul c))
  edist_right_le _ y y' := (Metric.edist_le_ediam_of_mem (Set.mem_univ y) (Set.mem_univ y')).trans
    (hY.trans_eq (two_mul c))

/-- The constant cross distance `∞` is a metric coupling: it places `X` and `Y` infinitely far
apart. -/
theorem isMetricCoupling_top : IsMetricCoupling fun (_ : X) (_ : Y) ↦ (∞ : ℝ≥0∞) :=
  isMetricCoupling_const (by simp) (by simp)

/-- **Gluing at a point.** Identifying `x₀ ∈ X` with `y₀ ∈ Y` gives the metric coupling whose cross
distance is the length `edist x₀ x + edist y₀ y` of the path through the glued point. -/
theorem isMetricCoupling_edist_add_edist (x₀ : X) (y₀ : Y) :
    IsMetricCoupling fun x y ↦ edist x₀ x + edist y₀ y where
  le_edist_add_left x x' y := by
    rw [← add_assoc]
    gcongr
    rw [add_comm, edist_comm x x']
    exact edist_triangle x₀ x' x
  le_add_edist_right x y y' := by
    rw [add_assoc]
    gcongr
    exact edist_triangle y₀ y' y
  edist_left_le x x' y :=
    calc edist x x' ≤ edist x₀ x + edist x₀ x' := edist_comm x x₀ ▸ edist_triangle x x₀ x'
      _ ≤ edist x₀ x + edist y₀ y + (edist x₀ x' + edist y₀ y) := by
        gcongr <;> exact le_self_add
  edist_right_le x y y' :=
    calc edist y y' ≤ edist y₀ y + edist y₀ y' := edist_comm y y₀ ▸ edist_triangle y y₀ y'
      _ ≤ edist x₀ x + edist y₀ y + (edist x₀ x + edist y₀ y') := by
        gcongr <;> exact le_add_self

namespace IsMetricCoupling

variable {f : X → Y → ℝ≥0∞} {g : Y → Z → ℝ≥0∞}

/-- Exchanging the roles of the two spaces. -/
theorem swap (hf : IsMetricCoupling f) : IsMetricCoupling fun y x ↦ f x y where
  le_edist_add_left y y' x := by
    rw [edist_comm, add_comm]
    exact hf.le_add_edist_right x y y'
  le_add_edist_right y x x' := by
    rw [edist_comm, add_comm]
    exact hf.le_edist_add_left x x' y
  edist_left_le y y' x := hf.edist_right_le x y y'
  edist_right_le y x x' := hf.edist_left_le x x' y

/-- Moving both points changes a cross distance by at most the two distances moved. -/
theorem le_edist_add_add_edist (hf : IsMetricCoupling f) (x x' : X) (y y' : Y) :
    f x y ≤ edist x x' + f x' y' + edist y' y :=
  calc f x y ≤ edist x x' + f x' y := hf.le_edist_add_left x x' y
    _ ≤ edist x x' + (f x' y' + edist y' y) := by gcongr; exact hf.le_add_edist_right x' y y'
    _ = edist x x' + f x' y' + edist y' y := (add_assoc _ _ _).symm

/-- Changing both endpoints of a distance changes it by at most their two cross distances. -/
theorem edist_edist_le_add (hf : IsMetricCoupling f)
    (x x' : X) (y y' : Y) : edist (edist x x') (edist y y') ≤ f x y + f x' y' := by
  rw [ENNReal.edist_le_iff_le_add_right]
  constructor
  · have h := (hf.edist_left_le x x' y).trans
      (add_le_add_right (hf.le_add_edist_right x' y y') _)
    simpa [edist_comm y' y, add_comm, add_left_comm, add_assoc] using h
  · have h := (hf.edist_right_le x y y').trans
      (add_le_add_right (hf.le_edist_add_left x x' y') _)
    simpa [add_comm, add_left_comm, add_assoc] using h

/-- Whether a cross distance of a metric coupling is finite depends only on the finite-distance
components of the two points: if `x` is at finite distance from `x₀` and `y` from `y₀`, then
`f x y` is finite exactly when `f x₀ y₀` is. In particular, on ordinary pseudometric spaces a
metric coupling is either finite everywhere or identically `∞`. -/
theorem ne_top_iff (hf : IsMetricCoupling f) {x₀ x : X} {y₀ y : Y} (hx : edist x₀ x ≠ ∞)
    (hy : edist y₀ y ≠ ∞) : f x y ≠ ∞ ↔ f x₀ y₀ ≠ ∞ := by
  refine ⟨fun h ↦ ne_top_of_le_ne_top ?_ (hf.le_edist_add_add_edist x₀ x y₀ y),
    fun h ↦ ne_top_of_le_ne_top ?_ (hf.le_edist_add_add_edist x x₀ y y₀)⟩
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hx, h⟩, by rwa [edist_comm]⟩
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨by rwa [edist_comm], h⟩, hy⟩

/-- The cross distances of a metric coupling are jointly continuous: by
`TauCeti.IsMetricCoupling.le_edist_add_add_edist` they are `2`-Lipschitz for the product distance,
which is the maximum of the two distances. -/
theorem continuous (hf : IsMetricCoupling f) : Continuous fun z : X × Y ↦ f z.1 z.2 :=
  continuous_of_le_edist_add_add_edist hf.le_edist_add_add_edist

/-- The points of `Y` at cross distance less than `a` from some point of a set `A ⊆ X` form an
open set: it is the trace on `Y` of the open `a`-thickening of `A` in the glued space. -/
theorem isOpen_setOf_exists_lt (hf : IsMetricCoupling f) (A : Set X) (a : ℝ≥0∞) :
    IsOpen {y | ∃ x ∈ A, f x y < a} := by
  have : {y | ∃ x ∈ A, f x y < a} = ⋃ x ∈ A, {y | f x y < a} := by ext; simp
  rw [this]
  exact isOpen_biUnion fun x _ ↦
    isOpen_lt (hf.continuous.comp (Continuous.prodMk_right x)) continuous_const

/-- **Gluing metric couplings.** Metric couplings of `X` with `Y` and of `Y` with `Z` glue along
`Y` to a metric coupling of `X` with `Z`, whose cross distance from `x` to `z` is the length of the
shortest path through a point of `Y`. -/
theorem comp (hf : IsMetricCoupling f) (hg : IsMetricCoupling g) :
    IsMetricCoupling fun x z ↦ ⨅ y, f x y + g y z where
  le_edist_add_left x x' z := by
    rw [ENNReal.add_iInf]
    refine iInf_mono fun y ↦ ?_
    rw [← add_assoc]
    gcongr
    exact hf.le_edist_add_left x x' y
  le_add_edist_right x z z' := by
    rw [ENNReal.iInf_add]
    refine iInf_mono fun y ↦ ?_
    rw [add_assoc]
    gcongr
    exact hg.le_add_edist_right y z z'
  edist_left_le x x' z := by
    rw [ENNReal.iInf_add]
    refine le_iInf fun y ↦ ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun y' ↦ ?_
    calc edist x x' ≤ f x y + f x' y := hf.edist_left_le x x' y
      _ ≤ f x y + (f x' y' + edist y' y) := by gcongr; exact hf.le_add_edist_right x' y y'
      _ ≤ f x y + (f x' y' + (g y' z + g y z)) := by gcongr; exact hg.edist_left_le y' y z
      _ = f x y + g y z + (f x' y' + g y' z) := by ring
  edist_right_le x z z' := by
    rw [ENNReal.iInf_add]
    refine le_iInf fun y ↦ ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun y' ↦ ?_
    calc edist z z' ≤ g y z + g y z' := hg.edist_right_le y z z'
      _ ≤ g y z + (edist y y' + g y' z') := by gcongr; exact hg.le_edist_add_left y y' z'
      _ ≤ g y z + ((f x y + f x y') + g y' z') := by gcongr; exact hf.edist_right_le x y y'
      _ = f x y + g y z + (f x y' + g y' z') := by ring

/-- **Scaling a metric coupling.** Let `g : X → X'` and `h : Y → Y'` multiply all distances by `a`.
A metric coupling `f` of `X` and `Y` gives a metric coupling of `X'` and `Y'` whose cross distances
between the points `g x` and `h y` are `a * f x y`. The maps need not be onto: the other points of
`X'` and `Y'` are joined through the images of `g` and `h`. The factor `a = 0`, which puts all the
points of each image at distance `0`, is allowed. -/
theorem exists_forall_apply_eq_mul {X' Y' : Type*} [PseudoEMetricSpace X'] [PseudoEMetricSpace Y']
    (hf : IsMetricCoupling f) {a : ℝ≥0∞} {g : X → X'} {h : Y → Y'}
    (hga : ∀ x x', edist (g x) (g x') = a * edist x x')
    (hha : ∀ y y', edist (h y) (h y') = a * edist y y') :
    ∃ f' : X' → Y' → ℝ≥0∞, IsMetricCoupling f' ∧ ∀ x y, f' (g x) (h y) = a * f x y := by
  -- For the distances induced by `g` and `h`, the function `a * f` is a metric coupling.
  have haf : @IsMetricCoupling X Y (.induced g ‹_›) (.induced h ‹_›) fun x y ↦ a * f x y := by
    refine @IsMetricCoupling.mk X Y (.induced g ‹_›) (.induced h ‹_›) _ (fun x x' y ↦ ?_)
      (fun x y y' ↦ ?_) (fun x x' y ↦ ?_) fun x y y' ↦ ?_
    · exact (mul_le_mul_right (hf.le_edist_add_left x x' y) a).trans_eq
        (by rw [mul_add, ← hga]; rfl)
    · exact (mul_le_mul_right (hf.le_add_edist_right x y y') a).trans_eq
        (by rw [mul_add, ← hha]; rfl)
    · exact (hga x x').trans_le
        ((mul_le_mul_right (hf.edist_left_le x x' y) a).trans_eq (mul_add ..))
    · exact (hha y y').trans_le
        ((mul_le_mul_right (hf.edist_right_le x y y') a).trans_eq (mul_add ..))
  let _ : PseudoEMetricSpace X := .induced g ‹_›
  let _ : PseudoEMetricSpace Y := .induced h ‹_›
  refine ⟨_, ((IsMetricCoupling.of_isometry isometry_id (S := g) fun _ _ ↦ rfl).comp haf).comp
    (.of_isometry (T := h) (fun _ _ ↦ rfl) isometry_id), fun x y ↦ le_antisymm ?_ ?_⟩
  · exact iInf_le_of_le y ((add_le_add_left (iInf_le _ x) _).trans_eq (by simp))
  · refine le_iInf fun y' ↦ ?_
    rw [ENNReal.iInf_add]
    exact le_iInf fun x' ↦ haf.le_edist_add_add_edist x x' y y'

open Metric Set in
/-- **The Hausdorff term of a metric coupling.** In `X ⊕ Y` glued by `f`, the Hausdorff edistance
between the two carriers is `max (⨆ x, ⨅ y, f x y) (⨆ y, ⨅ x, f x y)`. -/
theorem hausdorffEDist_range_inl_inr (hf : IsMetricCoupling f) :
    letI := hf.pseudoEMetricSpace
    hausdorffEDist (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr) =
      max (⨆ x, ⨅ y, f x y) (⨆ y, ⨅ x, f x y) := by
  let := hf.pseudoEMetricSpace
  rw [hausdorffEDist_range_eq_max]
  simp only [hf.pseudoEMetricSpace_edist_inl_inr]

open Metric Set in
/-- The cross distance from a point of `X` to `Y` is at most the Hausdorff edistance between the two
carriers. -/
theorem iInf_right_le_hausdorffEDist (hf : IsMetricCoupling f) (x : X) :
    letI := hf.pseudoEMetricSpace
    ⨅ y, f x y ≤ hausdorffEDist (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr) := by
  rw [hf.hausdorffEDist_range_inl_inr]
  exact le_max_of_le_left (le_iSup (fun x ↦ ⨅ y, f x y) x)

open Metric Set in
/-- The cross distance from a point of `Y` to `X` is at most the Hausdorff edistance between the two
carriers. -/
theorem iInf_left_le_hausdorffEDist (hf : IsMetricCoupling f) (y : Y) :
    letI := hf.pseudoEMetricSpace
    ⨅ x, f x y ≤ hausdorffEDist (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr) := by
  rw [hf.hausdorffEDist_range_inl_inr]
  exact le_max_of_le_right (le_iSup (fun y ↦ ⨅ x, f x y) y)

open Metric Set in
/-- The Hausdorff edistance between the carriers for a composite coupling is at most the sum of
those for the two couplings. This is the Hausdorff part of the proof of
Abraham–Delmas–Hoscheit, Lemma 4.2 (arXiv:1202.5464v1, p. 7), through
`ENNReal.max_iSup_iInf_comp_le`. -/
theorem hausdorffEDist_comp_le (hf : IsMetricCoupling f) (hg : IsMetricCoupling g) :
    letI := (hf.comp hg).pseudoEMetricSpace
    hausdorffEDist (range (Sum.inl : X → X ⊕ Z)) (range Sum.inr) ≤
      (letI := hf.pseudoEMetricSpace
       hausdorffEDist (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr)) +
      (letI := hg.pseudoEMetricSpace
       hausdorffEDist (range (Sum.inl : Y → Y ⊕ Z)) (range Sum.inr)) := by
  let := (hf.comp hg).pseudoEMetricSpace
  simp only [hausdorffEDist_range_inl_inr]
  exact ENNReal.max_iSup_iInf_comp_le

end IsMetricCoupling

end TauCeti
