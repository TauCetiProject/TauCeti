/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.GromovHausdorff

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

## Main definitions

* `TauCeti.IsCorrespondence C`: `C` projects onto both factors.
* `TauCeti.distortion C`: the distortion of a relation, in `ℝ≥0∞`.

## Main results

* `TauCeti.ghDist_le_toReal_distortion_div_two`: a correspondence of distortion `D`
  bounds the Gromov–Hausdorff distance by `D / 2`.
* `TauCeti.isCorrespondence_and_distortion_le_ofReal_two_mul_hausdorffDist`: for isometric
  images at Hausdorff distance `r`, the pairs at distance at most `r` form a correspondence of
  distortion at most `2 r`.
* `TauCeti.exists_correspondence_distortion_le`: compact nonempty metric spaces admit a
  correspondence of distortion at most twice their Gromov–Hausdorff distance.
* `TauCeti.ghDist_eq_iInf_distortion`: `d_GH(X, Y) = (inf_C distortion C) / 2`.

## References

* T. K. Dey, Y. Wang, *Computational Topology for Data Analysis*, Cambridge University Press,
  2022, Definition 6.3, p. 182.
* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Theorem 7.3.25.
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

/-- The graph of a surjection, in particular of a bijection, is a correspondence. -/
theorem isCorrespondence_graph {f : X → Y} (hf : Function.Surjective f) :
    IsCorrespondence (Function.graph f) :=
  ⟨fun x ↦ ⟨f x, rfl⟩, fun y ↦ (hf y).imp fun _ h ↦ h⟩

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

/-- The distortion dominates the discrepancy of each two pairs of the relation. -/
theorem ofReal_abs_dist_sub_dist_le_distortion {C : Set (X × Y)} {u v : X × Y} (hu : u ∈ C)
    (hv : v ∈ C) : ENNReal.ofReal |dist u.1 v.1 - dist u.2 v.2| ≤ distortion C :=
  distortion_le_iff.1 le_rfl u hu v hv

/-- For a relation of finite distortion, the discrepancy of each two pairs is at most the real
distortion. -/
theorem abs_dist_sub_dist_le_toReal_distortion {C : Set (X × Y)} (hC : distortion C ≠ ∞)
    {u v : X × Y} (hu : u ∈ C) (hv : v ∈ C) :
    |dist u.1 v.1 - dist u.2 v.2| ≤ (distortion C).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hC).1 (ofReal_abs_dist_sub_dist_le_distortion hu hv)

/-- The distortion is monotone in the relation. -/
theorem distortion_mono {C D : Set (X × Y)} (hCD : C ⊆ D) : distortion C ≤ distortion D :=
  distortion_le_iff.2 fun _ hu _ hv ↦ ofReal_abs_dist_sub_dist_le_distortion (hCD hu) (hCD hv)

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
  -- Glue `X` and `Y` along `C`, putting related points at distance `ε`.
  let _ : MetricSpace (X ⊕ Y) :=
    glueMetricApprox (fun p : C ↦ p.val.1) (fun p : C ↦ p.val.2) ε (by positivity) hH
  -- The distance of `glueMetricApprox` is `glueDist`, which is the given distance on each summand.
  have hl : Isometry (Sum.inl : X → X ⊕ Y) := Isometry.of_dist_eq fun x x' ↦ by
    change glueDist (fun p : C ↦ p.val.1) (fun p : C ↦ p.val.2) ε (.inl x) (.inl x') = _
    simp only [glueDist]
  have hr : Isometry (Sum.inr : Y → X ⊕ Y) := Isometry.of_dist_eq fun y y' ↦ by
    change glueDist (fun p : C ↦ p.val.1) (fun p : C ↦ p.val.2) ε (.inr y) (.inr y') = _
    simp only [glueDist]
  have hglue (x : X) (y : Y) (h : (x, y) ∈ C) : dist (Sum.inl x : X ⊕ Y) (Sum.inr y) = ε :=
    glueDist_glued_points (fun p : C ↦ p.val.1) (fun p : C ↦ p.val.2) ε ⟨(x, y), h⟩
  refine (ghDist_le_hausdorffDist hl hr).trans <| hausdorffDist_le_of_mem_dist (by positivity)
    ?_ ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hC.1 x
    exact ⟨Sum.inr y, mem_range_self y, (hglue x y hy).le⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hC.2 y
    exact ⟨Sum.inl x, mem_range_self x, (dist_comm (Sum.inr y : X ⊕ Y) _ ▸ hglue x y hx).le⟩

/-- An optimal coupling gives a correspondence with distortion at most twice the
Gromov–Hausdorff distance. -/
theorem exists_correspondence_distortion_le :
    ∃ C : Set (X × Y), IsCorrespondence C ∧ distortion C ≤ ENNReal.ofReal (2 * ghDist X Y) := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, h⟩ := ghDist_eq_hausdorffDist X Y
  obtain ⟨hC, hD⟩ := isCorrespondence_and_distortion_le_ofReal_two_mul_hausdorffDist hΦ hΨ
  refine ⟨_, hC, ?_⟩
  rwa [h]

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
  · obtain ⟨C, hC, hD⟩ := exists_correspondence_distortion_le (X := X) (Y := Y)
    refine ENNReal.div_le_of_le_mul ((iInf₂_le _ hC).trans (hD.trans_eq ?_))
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm]

end GromovHausdorff

end TauCeti
