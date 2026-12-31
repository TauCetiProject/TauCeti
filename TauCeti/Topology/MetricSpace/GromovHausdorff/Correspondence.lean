/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Rel
public import TauCeti.Topology.MetricSpace.GromovHausdorff.Basic
import TauCeti.Topology.MetricSpace.Gluing.Approximate
import TauCeti.Topology.MetricSpace.Isometry.CompactLimit
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Correspondences and the Gromov–Hausdorff distance

A *correspondence* between two types `X` and `Y` is a relation `C ⊆ X × Y` that projects onto
both factors: every `x` is related to some `y` and every `y` to some `x`. The *distortion* of a
relation between pseudometric spaces is the supremum of `|d(x, x') - d(y, y')|` over pairs
`(x, y), (x', y')` in the relation, taken in `ℝ≥0∞`.

For compact nonempty metric spaces, the Gromov–Hausdorff distance is half the infimum of the
distortions of the correspondences. One inequality glues `X` and `Y` along a correspondence `C`
of distortion `D`: for `δ > 0`, the gluing metric on `X ⊕ Y` puts every pair of `C` at distance
`D / 2 + δ` while keeping both embeddings isometric, so the Hausdorff distance of the two images
is at most `D / 2 + δ`. The other inequality takes isometric embeddings of `X` and `Y` into a
common space whose images are at Hausdorff distance `r = d_GH(X, Y)`; the pairs of points at
distance at most `r` form a correspondence, of distortion at most `2 r` by the triangle
inequality.

The surjectivity clauses of a correspondence are needed: the empty relation has distortion `0`.

Correspondences of vanishing distortion between compact metric spaces have selections that
converge uniformly along an ultrafilter to an isometry of one whole carrier onto the other.
`TauCeti.exists_isometry_of_forall_marked_distortion_lt` extracts a mark-preserving isometry
covering a specified target set from arbitrarily small-distortion marked relations.
When the target set is the whole space,
it gives `TauCeti.exists_isometryEquiv_of_forall_marked_distortion_lt`.

## Main definitions

* `TauCeti.IsCorrespondence C`: `C` projects onto both factors.
* `TauCeti.distortion C`: the distortion of a relation, in `ℝ≥0∞`.

## Main results

* Correspondences are closed under composition and inversion. The distortion of a composition
  is at most the sum of the distortions, and inversion preserves distortion.
* `TauCeti.ghDist_le_toReal_distortion_div_two`: a correspondence of distortion `D`
  bounds the Gromov–Hausdorff distance by `D / 2`.
* `DenseRange.ghDist_le_div_two`: two maps from one type, with dense ranges in `X` and `Y`, bound
  the Gromov–Hausdorff distance by half the supremum of the absolute differences between the
  distances they induce.
  The closure of the relation they trace is a correspondence
  (`DenseRange.isCorrespondence_closure_range_prodMk`), with the same distortion
  (`Set.distortion_closure`).
* `TauCeti.isCorrespondence_and_distortion_le_ofReal_two_mul_hausdorffDist`: for isometric
  images at Hausdorff distance `r`, the pairs at distance at most `r` form a correspondence of
  distortion at most `2 r`.
* `TauCeti.ghDist_eq_iInf_distortion`: `d_GH(X, Y) = (inf_C distortion C) / 2`.
* `TauCeti.exists_isometryEquiv_tendstoUniformly_of_tendsto_distortion`: selections of
  correspondences of vanishing distortion converge uniformly along an ultrafilter to an
  isometry of one compact carrier onto the other.
* `TauCeti.exists_isometry_of_forall_marked_distortion_lt`: relations of vanishing distortion
  containing `(a, b)` and covering the source and a target set `K` give a mark-preserving
  isometry whose range contains `K`.

## References

* T. K. Dey, Y. Wang, *Computational Topology for Data Analysis*, Cambridge University Press,
  2022, Definition 6.3, p. 182. The distortion there is half of `TauCeti.distortion`, and the
  Gromov–Hausdorff distance is its infimum over correspondences, without a further factor `1 / 2`.
* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Theorem 7.3.25.
* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Section 5.
* B. Kleiner and J. Lott, *Notes on Perelman's papers*, corrected 2013 version, Theorem 41.2,
  Case 2, cited for the compact-limit lemmas.
* The frenzymath formalizations
  [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions) and
  [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture), by Axel Delaval,
  Zhiyuan Zhang and Leheng Chen.
-/

public section

open Set Metric
open scoped ENNReal

namespace TauCeti

variable {X Y : Type*}

/-- A **correspondence** between `X` and `Y`: a relation `C ⊆ X × Y` such that every `x` is
related to some `y` and every `y` to some `x`, that is, `Relator.BiTotal` for the relation `C`. -/
def IsCorrespondence (C : Set (X × Y)) : Prop :=
  Relator.BiTotal fun x y ↦ (x, y) ∈ C

/-- The defining property of a correspondence. -/
theorem isCorrespondence_iff {C : Set (X × Y)} :
    IsCorrespondence C ↔ (∀ x, ∃ y, (x, y) ∈ C) ∧ ∀ y, ∃ x, (x, y) ∈ C :=
  Iff.rfl

/-- The full product `X × Y` is a correspondence between nonempty types. -/
@[simp]
theorem isCorrespondence_univ [Nonempty X] [Nonempty Y] :
    IsCorrespondence (univ : Set (X × Y)) :=
  ⟨fun _ ↦ ⟨Classical.arbitrary Y, mem_univ _⟩, fun _ ↦ ⟨Classical.arbitrary X, mem_univ _⟩⟩

/-- A relation containing a correspondence is a correspondence. -/
theorem IsCorrespondence.mono {C D : Set (X × Y)} (hC : IsCorrespondence C) (hCD : C ⊆ D) :
    IsCorrespondence D :=
  ⟨fun x ↦ (hC.1 x).imp fun _ h ↦ hCD h, fun y ↦ (hC.2 y).imp fun _ h ↦ hCD h⟩

/-- The composite of two correspondences is a correspondence. -/
theorem IsCorrespondence.comp {Z : Type*} {C : SetRel X Y} {D : SetRel Y Z}
    (hC : IsCorrespondence C) (hD : IsCorrespondence D) : IsCorrespondence (C.comp D) :=
  Relator.BiTotal.trans (r₁₂ := fun x y ↦ (x, y) ∈ C) (r₂₃ := fun y z ↦ (y, z) ∈ D)
    (fun _ _ _ hab hbc ↦ SetRel.prodMk_mem_comp hab hbc) hC hD

/-- The inverse of a correspondence is a correspondence. -/
theorem IsCorrespondence.inv {C : SetRel X Y} (hC : IsCorrespondence C) :
    IsCorrespondence C.inv :=
  Relator.BiTotal.symm (fun _ _ h ↦ SetRel.mem_inv.mpr h) hC

/-- A relation is a correspondence exactly when its inverse is a correspondence. -/
@[simp]
theorem isCorrespondence_inv {C : SetRel X Y} : IsCorrespondence C.inv ↔ IsCorrespondence C :=
  ⟨fun h ↦ by simpa only [SetRel.inv_inv] using h.inv, IsCorrespondence.inv⟩

/-- The graph of a surjection, in particular of a bijection, is a correspondence. -/
theorem isCorrespondence_graph {f : X → Y} (hf : Function.Surjective f) :
    IsCorrespondence (Function.graph f) :=
  ⟨fun x ↦ ⟨f x, rfl⟩, fun y ↦ (hf y).imp fun _ h ↦ h⟩

/-- **Two dense parametrizations give a correspondence.** If the maps `p` and `q` from one type have
dense ranges in compact spaces, the closure of the relation `{(p s, q s)}` is a correspondence. When
`p` and `q` are onto, the relation itself is one. -/
theorem _root_.DenseRange.isCorrespondence_closure_range_prodMk {S : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y] {p : S → X} {q : S → Y}
    (hp : DenseRange p) (hq : DenseRange q) :
    IsCorrespondence (closure (range fun s ↦ (p s, q s))) := by
  set C := range fun s ↦ (p s, q s)
  -- the projections of the compact product are closed maps
  have hfst : closure (range p) ⊆ Prod.fst '' closure C := by
    simpa only [C, ← range_comp, Function.comp_def] using
      isClosedMap_fst_of_compactSpace.closure_image_subset C
  have hsnd : closure (range q) ⊆ Prod.snd '' closure C := by
    simpa only [C, ← range_comp, Function.comp_def] using
      isClosedMap_snd_of_compactSpace.closure_image_subset C
  refine isCorrespondence_iff.2 ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨⟨_, y⟩, h, rfl⟩ := hfst (hp x)
    exact ⟨y, h⟩
  · obtain ⟨⟨x, _⟩, h, rfl⟩ := hsnd (hq y)
    exact ⟨x, h⟩

/-- The empty relation is not a correspondence from a nonempty type. -/
@[simp]
theorem not_isCorrespondence_empty [Nonempty X] : ¬ IsCorrespondence (∅ : Set (X × Y)) :=
  fun h ↦ by simpa using h.1 (Classical.arbitrary X)

section Distortion

variable [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The **distortion** of a relation `C ⊆ X × Y`: the supremum of `|d(x, x') - d(y, y')|` over
pairs `(x, y), (x', y')` in `C`, in `ℝ≥0∞`. -/
noncomputable def distortion (C : Set (X × Y)) : ℝ≥0∞ :=
  ⨆ (u : X × Y) (_ : u ∈ C) (v : X × Y) (_ : v ∈ C),
    ENNReal.ofReal |dist u.1 v.1 - dist u.2 v.2|

/-- The defining formula of the distortion. -/
theorem distortion_def (C : Set (X × Y)) :
    distortion C = ⨆ (u : X × Y) (_ : u ∈ C) (v : X × Y) (_ : v ∈ C),
      ENNReal.ofReal |dist u.1 v.1 - dist u.2 v.2| := (rfl)

/-- Upper bounds on the distortion are bounds on each pair of related pairs. -/
theorem distortion_le_iff {C : Set (X × Y)} {c : ℝ≥0∞} :
    distortion C ≤ c ↔ ∀ u ∈ C, ∀ v ∈ C, ENNReal.ofReal |dist u.1 v.1 - dist u.2 v.2| ≤ c := by
  simp only [distortion_def, iSup_le_iff]

/-- Upper bounds on the distortion of the relation `{(p s, q s)}` traced by two maps with a common
source compare the distances of `p s, p t` with those of `q s, q t`. -/
theorem distortion_range_prodMk_le_iff {S : Type*} {p : S → X} {q : S → Y} {c : ℝ≥0∞} :
    distortion (range fun s ↦ (p s, q s)) ≤ c ↔
      ∀ s t, ENNReal.ofReal |dist (p s) (p t) - dist (q s) (q t)| ≤ c := by
  simp only [distortion_le_iff, forall_mem_range]

/-- The distortion dominates the discrepancy of each two pairs of the relation. -/
theorem ofReal_abs_dist_sub_dist_le_distortion {C : Set (X × Y)} {u v : X × Y} (hu : u ∈ C)
    (hv : v ∈ C) : ENNReal.ofReal |dist u.1 v.1 - dist u.2 v.2| ≤ distortion C :=
  distortion_le_iff.1 le_rfl u hu v hv

/-- A finite distortion bound controls the distance discrepancy for every two related pairs. -/
theorem abs_dist_sub_dist_lt_of_distortion_lt
    {C : Set (X × Y)} {p q : X × Y} (hp : p ∈ C) (hq : q ∈ C)
    {ε : ℝ} (hD : distortion C < ENNReal.ofReal ε) :
    |dist p.1 q.1 - dist p.2 q.2| < ε :=
  (ENNReal.ofReal_lt_ofReal_iff'.mp
    ((ofReal_abs_dist_sub_dist_le_distortion hp hq).trans_lt hD)).1

/-- For a relation of finite distortion, the discrepancy of each two pairs is at most the real
distortion. -/
theorem abs_dist_sub_dist_le_toReal_distortion {C : Set (X × Y)} (hC : distortion C ≠ ∞)
    {u v : X × Y} (hu : u ∈ C) (hv : v ∈ C) :
    |dist u.1 v.1 - dist u.2 v.2| ≤ (distortion C).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hC).1 (ofReal_abs_dist_sub_dist_le_distortion hu hv)

/-- The distortion is monotone in the relation. -/
theorem distortion_mono {C D : Set (X × Y)} (hCD : C ⊆ D) : distortion C ≤ distortion D :=
  distortion_le_iff.2 fun _ hu _ hv ↦ ofReal_abs_dist_sub_dist_le_distortion (hCD hu) (hCD hv)

/-- The closure of a relation has the same distortion. -/
@[simp]
theorem _root_.Set.distortion_closure (C : Set (X × Y)) :
    distortion (closure C) = distortion C := by
  refine le_antisymm (distortion_le_iff.2 fun u hu v hv ↦ ?_) (distortion_mono subset_closure)
  have hcont : Continuous (Function.uncurry fun u v : X × Y ↦
      ENNReal.ofReal |dist u.1 v.1 - dist u.2 v.2|) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  exact isClosed_Iic.closure_subset (map_mem_closure₂ hcont hu hv fun _ ha _ hb ↦
    ofReal_abs_dist_sub_dist_le_distortion ha hb)

variable {Z : Type*} [PseudoMetricSpace Z] in
/-- The distortion of a composite relation is at most the sum of the two distortions. -/
theorem distortion_comp_le (C : SetRel X Y) (D : SetRel Y Z) :
    distortion (C.comp D) ≤ distortion C + distortion D := by
  apply distortion_le_iff.mpr
  rintro p ⟨b, hpb, hbp⟩ q ⟨b', hqb, hbq⟩
  calc
    ENNReal.ofReal |dist p.1 q.1 - dist p.2 q.2| ≤
        ENNReal.ofReal (|dist p.1 q.1 - dist b b'| + |dist b b' - dist p.2 q.2|) :=
      ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ ≤ distortion C + distortion D := by
      rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact add_le_add (ofReal_abs_dist_sub_dist_le_distortion hpb hqb)
        (ofReal_abs_dist_sub_dist_le_distortion hbp hbq)

private theorem distortion_inv_le (C : SetRel X Y) : distortion C.inv ≤ distortion C := by
  refine distortion_le_iff.mpr fun p hp q hq ↦ ?_
  simpa only [Prod.fst_swap, Prod.snd_swap, abs_sub_comm] using
    (ofReal_abs_dist_sub_dist_le_distortion (C := C) (u := p.swap) (v := q.swap)
      (SetRel.mem_inv.mp hp) (SetRel.mem_inv.mp hq))

/-- Inverting a relation preserves its distortion. -/
@[simp]
theorem distortion_inv (C : SetRel X Y) : distortion C.inv = distortion C := by
  refine le_antisymm (distortion_inv_le C) ?_
  simpa only [SetRel.inv_inv] using distortion_inv_le C.inv

private theorem ofReal_abs_dist_sub_dist_le_distortion_add_edist
    {C : Set (X × Y)} {x : X} {y y' : Y} {q : X × Y} (hxy' : (x, y') ∈ C) (hq : q ∈ C) :
    ENNReal.ofReal |dist x q.1 - dist y q.2| ≤ distortion C + edist y y' := by
  calc
    ENNReal.ofReal |dist x q.1 - dist y q.2| ≤
        ENNReal.ofReal (|dist x q.1 - dist y' q.2| + dist y y') := by
      apply ENNReal.ofReal_le_ofReal
      exact (abs_sub_le (dist x q.1) (dist y' q.2) (dist y q.2)).trans
        (add_le_add_right (by simpa only [dist_comm y y'] using abs_dist_sub_le y' y q.2) _)
    _ ≤ distortion C + edist y y' := by
      rw [ENNReal.ofReal_add (abs_nonneg _) dist_nonneg, ← edist_dist]
      exact add_le_add_left (ofReal_abs_dist_sub_dist_le_distortion hxy' hq) _

/-- Inserting `(x, y)` into a relation containing `(x, y')` increases its distortion by at most
`edist y y'`. -/
theorem distortion_insert_le_of_mem
    {C : Set (X × Y)}
    (x : X) (y y' : Y) (hxy' : (x, y') ∈ C) :
    distortion (insert (x, y) C) ≤ distortion C + edist y y' := by
  refine distortion_le_iff.mpr fun p hp q hq ↦ ?_
  rcases mem_insert_iff.mp hp with rfl | hp <;> rcases mem_insert_iff.mp hq with rfl | hq
  · simp
  · exact ofReal_abs_dist_sub_dist_le_distortion_add_edist hxy' hq
  · rw [dist_comm p.1 x, dist_comm p.2 y]
    exact ofReal_abs_dist_sub_dist_le_distortion_add_edist hxy' hp
  · exact (ofReal_abs_dist_sub_dist_le_distortion hp hq).trans le_self_add

/-- The distortion of any relation between bounded spaces is at most the larger diameter. -/
theorem distortion_le_ofReal_max_diam [BoundedSpace X] [BoundedSpace Y] (C : Set (X × Y)) :
    distortion C ≤ ENNReal.ofReal (max (diam (univ : Set X)) (diam (univ : Set Y))) := by
  refine distortion_le_iff.2 fun u _ v _ ↦ ENNReal.ofReal_le_ofReal ?_
  have h₁ := dist_le_diam_of_mem (Bornology.isBounded_univ.2 ‹_›) (mem_univ u.1) (mem_univ v.1)
  have h₂ := dist_le_diam_of_mem (Bornology.isBounded_univ.2 ‹_›) (mem_univ u.2) (mem_univ v.2)
  simpa using abs_sub_le_of_le_of_le dist_nonneg (h₁.trans (le_max_left _ _)) dist_nonneg
    (h₂.trans (le_max_right _ _))

/-- Relations between bounded spaces have finite distortion. -/
theorem distortion_ne_top [BoundedSpace X] [BoundedSpace Y] (C : Set (X × Y)) :
    distortion C ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (distortion_le_ofReal_max_diam C)

/-- The empty relation has distortion `0`. -/
@[simp]
theorem distortion_empty : distortion (∅ : Set (X × Y)) = 0 := by
  simp [distortion_def]

/-- The diagonal of `X × X` has distortion `0`. -/
@[simp]
theorem distortion_diagonal : distortion (diagonal X) = 0 :=
  le_antisymm (distortion_le_iff.2 fun u hu v hv ↦ by
    rw [mem_diagonal_iff] at hu hv
    simp [hu, hv]) zero_le

/-- The graph of a map has distortion `0` exactly when the map is an isometry. -/
@[simp]
theorem distortion_graph_eq_zero_iff {f : X → Y} :
    distortion (Function.graph f) = 0 ↔ Isometry f := by
  refine ⟨fun h ↦ Isometry.of_dist_eq fun x x' ↦ ?_, fun hf ↦ le_antisymm
    (distortion_le_iff.2 fun u hu v hv ↦ by
      rw [Function.mem_graph] at hu hv
      simp [← hu, ← hv, hf.dist_eq]) zero_le⟩
  have := ofReal_abs_dist_sub_dist_le_distortion (C := Function.graph f)
    (u := (x, f x)) (v := (x', f x')) (Function.mem_graph.2 rfl) (Function.mem_graph.2 rfl)
  rw [h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, abs_nonpos_iff, sub_eq_zero] at this
  exact this.symm

end Distortion

section IsometricImages

/-- **Isometric images give a correspondence.** If `Φ` and `Ψ` embed compact nonempty
pseudometric spaces `X` and `Y` isometrically into a pseudometric space, the pairs `(x, y)` with
`d(Φ x, Ψ y) ≤ hausdorffDist (range Φ) (range Ψ)` form a correspondence of distortion at most
twice that Hausdorff distance. -/
theorem isCorrespondence_and_distortion_le_ofReal_two_mul_hausdorffDist
    [PseudoMetricSpace X] [CompactSpace X] [Nonempty X] [PseudoMetricSpace Y] [CompactSpace Y]
    [Nonempty Y] {Z : Type*} [PseudoMetricSpace Z] {Φ : X → Z} {Ψ : Y → Z} (hΦ : Isometry Φ)
    (hΨ : Isometry Ψ) :
    IsCorrespondence {p : X × Y | dist (Φ p.1) (Ψ p.2) ≤ hausdorffDist (range Φ) (range Ψ)} ∧
      distortion {p : X × Y | dist (Φ p.1) (Ψ p.2) ≤ hausdorffDist (range Φ) (range Ψ)} ≤
        ENNReal.ofReal (2 * hausdorffDist (range Φ) (range Ψ)) := by
  set r := hausdorffDist (range Φ) (range Ψ)
  have hcΦ := isCompact_range hΦ.continuous
  have hcΨ := isCompact_range hΨ.continuous
  have hfin : hausdorffEDist (range Φ) (range Ψ) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty _) (range_nonempty _)
      hcΦ.isBounded hcΨ.isBounded
  refine ⟨⟨fun x ↦ ?_, fun y ↦ ?_⟩, ?_⟩
  · obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hcΨ.exists_infDist_eq_dist (range_nonempty _) (Φ x)
    refine ⟨y, (?_ : dist (Φ x) (Ψ y) ≤ r)⟩
    rw [← hy]
    exact infDist_le_hausdorffDist_of_mem (mem_range_self x) hfin
  · obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hcΦ.exists_infDist_eq_dist (range_nonempty _) (Ψ y)
    refine ⟨x, (?_ : dist (Φ x) (Ψ y) ≤ r)⟩
    rw [dist_comm, ← hx]
    calc infDist (Ψ y) (range Φ) ≤ hausdorffDist (range Ψ) (range Φ) :=
          infDist_le_hausdorffDist_of_mem (mem_range_self y) (by rwa [hausdorffEDist_comm])
      _ = r := hausdorffDist_comm
  · refine distortion_le_iff.2 fun u (hu : _ ≤ r) v (hv : _ ≤ r) ↦ ENNReal.ofReal_le_ofReal ?_
    have h := dist_dist_dist_le (Φ u.1) (Φ v.1) (Ψ u.2) (Ψ v.2)
    rw [hΦ.dist_eq, hΨ.dist_eq, Real.dist_eq] at h
    linarith

end IsometricImages

section GromovHausdorff

open GromovHausdorff

/-- Two nonempty compact metric spaces admit a correspondence of distortion at most twice their
Gromov–Hausdorff distance. -/
theorem exists_isCorrespondence_and_distortion_le_ofReal_two_mul_ghDist
    (B C : Type*) [MetricSpace B] [CompactSpace B] [Nonempty B]
    [MetricSpace C] [CompactSpace C] [Nonempty C] :
    ∃ R : Set (B × C), IsCorrespondence R ∧
      distortion R ≤ ENNReal.ofReal (2 * ghDist B C) := by
  obtain ⟨f, g, hf, hg, hdist⟩ := ghDist_eq_hausdorffDist B C
  rw [hdist]
  exact ⟨_, isCorrespondence_and_distortion_le_ofReal_two_mul_hausdorffDist hf hg⟩

variable [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y]
  [Nonempty Y]

/-- **A correspondence bounds the Gromov–Hausdorff distance.** For compact nonempty metric
spaces and a correspondence `C`, `d_GH(X, Y) ≤ distortion C / 2` (the distortion is finite,
by `distortion_ne_top`). The gluing argument follows Mathlib's
`GromovHausdorff.ghDist_le_of_approx_subsets`: the two projections of the correspondence, as maps
on `C`, are the gluing maps of `glueMetricApprox`. -/
theorem ghDist_le_toReal_distortion_div_two {C : Set (X × Y)} (hC : IsCorrespondence C) :
    ghDist X Y ≤ (distortion C).toReal / 2 := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀, hy₀⟩ := hC.1 x₀
  have : Nonempty C := ⟨⟨(x₀, y₀), hy₀⟩⟩
  set ε := (distortion C).toReal / 2 + δ with hε
  have hH (p q : C) : |dist p.val.1 q.val.1 - dist p.val.2 q.val.2| ≤ 2 * ε :=
    (abs_dist_sub_dist_le_toReal_distortion (distortion_ne_top C) p.property q.property).trans
      (by linarith)
  obtain ⟨m, hm⟩ := exists_metricSpace_sum_dist_eq_of_abs_dist_sub_dist_le
    (fun p : C ↦ p.val.1) (fun p : C ↦ p.val.2) (by positivity : 0 < ε) hH
  let _ := m
  obtain ⟨hl, hr, hglue⟩ := hm
  refine (ghDist_le_hausdorffDist hl hr).trans <| hausdorffDist_le_of_mem_dist (by positivity)
    ?_ ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hC.1 x
    exact ⟨Sum.inr y, mem_range_self y, (hglue ⟨(x, y), hy⟩).le⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hC.2 y
    exact ⟨Sum.inl x, mem_range_self x, (dist_comm (Sum.inr y : X ⊕ Y) _ ▸ hglue ⟨(x, y), hx⟩).le⟩

/-- **Two dense parametrizations bound the Gromov–Hausdorff distance.** If the maps `p` and `q` from
one type have dense ranges in nonempty compact metric spaces, and the distances of `p s, p t` and of
`q s, q t` differ by at most `r` for all `s, t`, then `d_GH(X, Y) ≤ r / 2`. -/
theorem _root_.DenseRange.ghDist_le_div_two {S : Type*} {p : S → X} {q : S → Y}
    (hp : DenseRange p) (hq : DenseRange q) {r : ℝ}
    (h : ∀ s t, |dist (p s) (p t) - dist (q s) (q t)| ≤ r) : ghDist X Y ≤ r / 2 := by
  obtain ⟨s⟩ := hp.nonempty_iff.2 ‹_›
  have hD : distortion (closure (range fun s ↦ (p s, q s))) ≤ ENNReal.ofReal r := by
    rw [Set.distortion_closure, distortion_range_prodMk_le_iff]
    exact fun s t ↦ ENNReal.ofReal_le_ofReal (h s t)
  linarith [ghDist_le_toReal_distortion_div_two (hp.isCorrespondence_closure_range_prodMk hq),
    ENNReal.toReal_le_of_le_ofReal ((abs_nonneg _).trans (h s s)) hD]

variable (X Y) in
/-- **Correspondences compute the Gromov–Hausdorff distance.** For compact nonempty metric
spaces, `d_GH(X, Y)` is half the infimum of the distortions of the correspondences between
`X` and `Y`. -/
theorem ghDist_eq_iInf_distortion :
    ENNReal.ofReal (ghDist X Y) =
      (⨅ (C : Set (X × Y)) (_ : IsCorrespondence C), distortion C) / 2 := by
  refine le_antisymm ?_ ?_
  · refine (ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).2 <|
      le_iInf₂ fun C hC ↦ ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul' zero_le_two,
      ← ENNReal.ofReal_toReal (distortion_ne_top C)]
    exact ENNReal.ofReal_le_ofReal (by linarith [ghDist_le_toReal_distortion_div_two hC])
  · obtain ⟨Φ, Ψ, hΦ, hΨ, h⟩ := ghDist_eq_hausdorffDist X Y
    obtain ⟨hC, hD⟩ := isCorrespondence_and_distortion_le_ofReal_two_mul_hausdorffDist hΦ hΨ
    refine ENNReal.div_le_of_le_mul ((iInf₂_le _ hC).trans (hD.trans_eq ?_))
    rw [← h, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm]

end GromovHausdorff

section CompactLimits

open Filter
open scoped Topology

private theorem exists_isometry_tendstoUniformly_of_tendsto_distortion
    {ι : Type*} [PseudoMetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    {l : Filter ι} [l.NeBot] {C : ι → Set (X × Y)} {g : ι → X → Y} {K : Set Y}
    (hg : ∀ᶠ i in l, ∀ x, (x, g i x) ∈ C i)
    (hD : Tendsto (fun i ↦ distortion (C i)) l (𝓝 0))
    (hK : ∀ y ∈ K, ∀ᶠ i in l, ∃ x, (x, y) ∈ C i) :
    ∃ U : Ultrafilter ι, (U : Filter ι) ≤ l ∧
      ∃ e : X → Y, Isometry e ∧ TendstoUniformly g e (U : Filter ι) ∧ K ⊆ range e := by
  have hdist : TendstoUniformly (fun i ↦ fun p : X × X ↦ dist (g i p.1) (g i p.2))
      (fun p ↦ dist p.1 p.2) l := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hg, hD.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)] with i hgi hi p
    rw [Real.dist_eq]
    exact abs_dist_sub_dist_lt_of_distortion_lt (hgi p.1) (hgi p.2) hi
  obtain ⟨U, hU, e, he, hlim, _, hrange⟩ :=
    exists_common_isometric_limits_preserving_cross_distances
      (fun i (_ : Unit) ↦ g i) (fun _ _ ↦ dist) (fun () ↦ hdist)
      (fun _ _ x y ↦ hdist.tendsto_at (x, y))
  refine ⟨U, hU, e (), he (), hlim (), fun y hy ↦ hrange () y fun ε hε ↦ ?_⟩
  filter_upwards [hK y hy, hg, hD.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)]
    with i ⟨x, hx⟩ hgi hi
  exact ⟨x, by simpa [dist_comm] using abs_dist_sub_dist_lt_of_distortion_lt hx (hgi x) hi⟩

/-- Selections of correspondences whose distortion tends to zero between compact metric spaces
converge uniformly, along an ultrafilter finer than the given nontrivial filter, to an isometry
of one whole carrier onto the other. The selections are arbitrary functions whose graphs lie in the
correspondences; both graph membership and the correspondence property hold eventually along the
given filter. Adapted from the frenzymath formalization by Axel Delaval, Zhiyuan Zhang and
Leheng Chen; see Morgan–Tian, Section 5, and Kleiner–Lott, Theorem 41.2. -/
theorem exists_isometryEquiv_tendstoUniformly_of_tendsto_distortion
    {ι : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] {l : Filter ι} [l.NeBot]
    {C : ι → Set (X × Y)} {g : ι → X → Y}
    (hC : ∀ᶠ i in l, IsCorrespondence (C i)) (hg : ∀ᶠ i in l, ∀ x, (x, g i x) ∈ C i)
    (hD : Tendsto (fun i ↦ distortion (C i)) l (𝓝 0)) :
    ∃ U : Ultrafilter ι, (U : Filter ι) ≤ l ∧
      ∃ e : X ≃ᵢ Y, TendstoUniformly g e (U : Filter ι) := by
  obtain ⟨U, hU, e, he, hlim, hcover⟩ :=
    exists_isometry_tendstoUniformly_of_tendsto_distortion (K := univ) hg hD
      (fun y _ ↦ hC.mono fun _ hi ↦ (isCorrespondence_iff.mp hi).2 y)
  exact ⟨U, hU, ⟨⟨Equiv.ofBijective e ⟨he.injective, fun y ↦ hcover (mem_univ y)⟩, he⟩, hlim⟩⟩

/-- In compact spaces, arbitrarily small-distortion relations containing `(a, b)` and
covering the source and a target set `K` give a mark-preserving isometry whose range contains `K`.
The source may be pseudometric, while the target is a metric space.
For metric sources and `K = Set.univ`, this gives the marked uniqueness theorem
`TauCeti.exists_isometryEquiv_of_forall_marked_distortion_lt`. -/
theorem exists_isometry_of_forall_marked_distortion_lt [PseudoMetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] {a : X} {b : Y} {K : Set Y}
    (h : ∀ ε > (0 : ℝ), ∃ R : Set (X × Y),
      (∀ x, ∃ y, (x, y) ∈ R) ∧ (a, b) ∈ R ∧ distortion R < ENNReal.ofReal ε ∧
      ∀ y ∈ K, ∃ x, (x, y) ∈ R) :
    ∃ e : X → Y, Isometry e ∧ e a = b ∧ K ⊆ range e := by
  classical
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose R hleft hbase hD hright using fun n ↦ h (ε n) (hε n)
  have hchoice (n : ℕ) (x : X) : ∃ y, (x, y) ∈ R n ∧ (x = a → y = b) := by
    by_cases hx : x = a
    · exact ⟨b, hx.symm ▸ hbase n, fun _ ↦ rfl⟩
    · obtain ⟨y, hy⟩ := hleft n x
      exact ⟨y, hy, fun hxa ↦ (hx hxa).elim⟩
  choose g hg hga using hchoice
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hDlim : Tendsto (fun n ↦ distortion (R n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal hεlim)
      (fun _ ↦ bot_le) (fun n ↦ (hD n).le)
  obtain ⟨U, _, e, he, hlim, hcover⟩ := exists_isometry_tendstoUniformly_of_tendsto_distortion
    (.of_forall hg) hDlim (fun y hy ↦ .of_forall fun n ↦ hright n y hy)
  refine ⟨e, he, tendsto_nhds_unique (hlim.tendsto_at a) ?_, hcover⟩
  simpa only [hga _ _ rfl] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ b) (U : Filter ℕ) (𝓝 b))

end CompactLimits

end TauCeti
