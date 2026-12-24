/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.EMetricSpace.MetricCoupling

import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.EMetricSpace.Sigma

/-!
# Gluing a family of spaces to one space along metric couplings

Let `f i` be a metric coupling (`TauCeti.IsMetricCoupling`) of `X i` with one fixed space `Y`, for
every `i` in an index type. All the spaces `X i` can be glued to `Y` at once: two points
`x : X i` and `x' : X j` with `i ≠ j` are placed at distance `⨅ y, f i x y + f j x' y`, the length
of the shortest path through a point of `Y`. This is an extended pseudometric on the disjoint union
`Σ i, X i` (`TauCeti.IsMetricCoupling.sigmaPseudoEMetricSpace`), and the cross distances `f i` are
together a metric coupling of `Σ i, X i` with `Y` (`TauCeti.IsMetricCoupling.sigma`).

If every point of the `X i` is at finite distance from some point of `Y`, the metric quotient of the
glued space is one metric space containing isometric copies of all the `X i` and of `Y`, with the
prescribed cross distances (`TauCeti.IsMetricCoupling.exists_isometry`). It is compact when the
spaces are compact and the `X i` approach `Y` along the cofinite filter
(`TauCeti.IsMetricCoupling.exists_compactSpace_isometry`). This turns a sequence of comparisons of
`X n` with `Y`, each in its own common space, into convergence inside a single space.

## Main definitions

* `TauCeti.IsMetricCoupling.sigmaPseudoEMetricSpace`: the extended pseudometric on `Σ i, X i`
  whose paths between different summands pass through `Y`.

## Main statements

* `TauCeti.IsMetricCoupling.sigma`: the cross distances `f i` form a metric coupling of
  `Σ i, X i` with `Y`.
* `TauCeti.IsMetricCoupling.exists_isometry`: the realization of a family of metric couplings in one
  metric space.
* `TauCeti.IsMetricCoupling.exists_compactSpace_isometry`: the realization in one compact metric
  space, for compact spaces approaching `Y`.
-/

public section

noncomputable section

open Set Metric Filter Topology
open scoped ENNReal

universe w u v

namespace TauCeti.IsMetricCoupling

section PseudoEMetric

variable {ι : Type*} {X : ι → Type*} {Y : Type*} [∀ i, PseudoEMetricSpace (X i)]
  [PseudoEMetricSpace Y] {f : ∀ i, X i → Y → ℝ≥0∞}

private theorem le_pseudoEMetricSpaceSigma_edist_add (hf : ∀ i, IsMetricCoupling (f i))
    (p q : Σ i, X i) (y : Y) :
    f p.1 p.2 y ≤ pseudoEMetricSpaceSigma.edist p q + f q.1 q.2 y := by
  obtain ⟨i, x⟩ := p
  obtain ⟨j, x'⟩ := q
  obtain rfl | hij := eq_or_ne i j
  · simpa only [pseudoEMetricSpaceSigma_edist_mk_mk] using (hf i).le_edist_add_left x x' y
  · simp [hij]

/-- The length of the shortest path through `Y` between two points of the disjoint union. -/
private def viaEDist (f : ∀ i, X i → Y → ℝ≥0∞) (p q : Σ i, X i) : ℝ≥0∞ :=
  ⨅ y, f p.1 p.2 y + f q.1 q.2 y

omit [∀ i, PseudoEMetricSpace (X i)] [PseudoEMetricSpace Y] in
private theorem viaEDist_comm (p q : Σ i, X i) : viaEDist f p q = viaEDist f q p := by
  simp only [viaEDist, add_comm]

private theorem le_viaEDist_add (hf : ∀ i, IsMetricCoupling (f i)) (p q : Σ i, X i) (y : Y) :
    f p.1 p.2 y ≤ viaEDist f p q + f q.1 q.2 y := by
  rw [viaEDist, ENNReal.iInf_add]
  refine le_iInf fun y' ↦ ?_
  calc f p.1 p.2 y ≤ f p.1 p.2 y' + edist y' y := (hf p.1).le_add_edist_right _ y y'
    _ ≤ f p.1 p.2 y' + (f q.1 q.2 y' + f q.1 q.2 y) := by
      gcongr; exact (hf q.1).edist_right_le _ y' y
    _ = f p.1 p.2 y' + f q.1 q.2 y' + f q.1 q.2 y := (add_assoc _ _ _).symm

omit [∀ i, PseudoEMetricSpace (X i)] [PseudoEMetricSpace Y] in
/-- A bound on the change of the cross distances from `q` to `p` bounds the change of the lengths
of the shortest paths through `Y`. -/
private theorem viaEDist_le_add {p q : Σ i, X i} {a : ℝ≥0∞}
    (h : ∀ y, f p.1 p.2 y ≤ a + f q.1 q.2 y) (r : Σ i, X i) :
    viaEDist f p r ≤ a + viaEDist f q r := by
  rw [viaEDist, viaEDist, ENNReal.add_iInf]
  refine iInf_mono fun y ↦ ?_
  rw [← add_assoc]
  gcongr
  exact h y

/-- **Gluing a family of spaces along one space.** Metric couplings `f i` of the spaces `X i` with
one space `Y` give the extended pseudometric on `Σ i, X i` that restricts to the distance of each
`X i` and in which the distance from `x : X i` to `x' : X j`, for `i ≠ j`, is the length
`⨅ y, f i x y + f j x' y` of the shortest path through a point of `Y`. It is not an instance, since
it depends on the couplings. -/
@[instance_reducible]
def sigmaPseudoEMetricSpace (hf : ∀ i, IsMetricCoupling (f i)) :
    PseudoEMetricSpace (Σ i, X i) where
  edist p q := min (pseudoEMetricSpaceSigma.edist p q) (viaEDist f p q)
  edist_self p := by rw [pseudoEMetricSpaceSigma.edist_self, min_eq_left zero_le]
  edist_comm p q := by rw [pseudoEMetricSpaceSigma.edist_comm, viaEDist_comm]
  edist_triangle p q r := by
    rw [min_add, add_min, add_min]
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · exact (min_le_left _ _).trans (pseudoEMetricSpaceSigma.edist_triangle p q r)
    · exact (min_le_right _ _).trans
        (viaEDist_le_add (le_pseudoEMetricSpaceSigma_edist_add hf p q) r)
    · refine (min_le_right _ _).trans ?_
      rw [viaEDist_comm p r, viaEDist_comm p q, pseudoEMetricSpaceSigma.edist_comm q r, add_comm]
      exact viaEDist_le_add (le_pseudoEMetricSpaceSigma_edist_add hf r q) p
    · exact (min_le_right _ _).trans (viaEDist_le_add (le_viaEDist_add hf p q) r)

private theorem sigmaPseudoEMetricSpace_edist (hf : ∀ i, IsMetricCoupling (f i))
    (p q : Σ i, X i) :
    (sigmaPseudoEMetricSpace hf).edist p q =
      min (pseudoEMetricSpaceSigma.edist p q) (viaEDist f p q) :=
  rfl

/-- The glued extended pseudometric restricts to the distance of each summand. -/
@[simp]
theorem sigmaPseudoEMetricSpace_edist_mk_mk (hf : ∀ i, IsMetricCoupling (f i)) (i : ι)
    (x x' : X i) : (sigmaPseudoEMetricSpace hf).edist ⟨i, x⟩ ⟨i, x'⟩ = edist x x' := by
  rw [sigmaPseudoEMetricSpace_edist, pseudoEMetricSpaceSigma_edist_mk_mk]
  refine min_eq_left ?_
  exact le_iInf fun y ↦ (hf i).edist_left_le x x' y

/-- Between two different summands, the glued extended pseudometric is the length of the shortest
path through `Y`. -/
@[simp]
theorem sigmaPseudoEMetricSpace_edist_of_ne (hf : ∀ i, IsMetricCoupling (f i)) {i j : ι}
    (hij : i ≠ j) (x : X i) (x' : X j) :
    (sigmaPseudoEMetricSpace hf).edist ⟨i, x⟩ ⟨j, x'⟩ = ⨅ y, f i x y + f j x' y := by
  rw [sigmaPseudoEMetricSpace_edist, pseudoEMetricSpaceSigma_edist_of_ne hij,
    min_eq_right le_top, viaEDist]

/-- **The couplings of a family form one coupling.** The cross distances `f i` form a metric
coupling of the disjoint union `Σ i, X i`, glued through `Y`, with `Y`. -/
theorem sigma (hf : ∀ i, IsMetricCoupling (f i)) :
    letI := sigmaPseudoEMetricSpace hf
    IsMetricCoupling fun (p : Σ i, X i) (y : Y) ↦ f p.1 p.2 y := by
  let := sigmaPseudoEMetricSpace hf
  refine ⟨fun p q y ↦ ?_, fun p y y' ↦ (hf p.1).le_add_edist_right _ y y', fun p q y ↦ ?_,
    fun p y y' ↦ (hf p.1).edist_right_le _ y y'⟩
  · rw [sigmaPseudoEMetricSpace_edist hf, min_add]
    exact le_min (le_pseudoEMetricSpaceSigma_edist_add hf p q y) (le_viaEDist_add hf p q y)
  · rw [sigmaPseudoEMetricSpace_edist hf]
    exact (min_le_right _ _).trans (iInf_le _ y)

end PseudoEMetric

section Realization

variable {ι : Type w} {X : ι → Type u} {Y : Type v} [∀ i, PseudoEMetricSpace (X i)]
  [PseudoMetricSpace Y] {f : ∀ i, X i → Y → ℝ≥0∞}

/-- **One metric space for a family of metric couplings.** Let `f i` be metric couplings of extended
pseudometric spaces `X i` with one pseudometric space `Y`, such that every point of `X i` is at
finite distance from some point of `Y`. Then some metric space is covered by isometric copies of `Y`
and of all the `X i` with the cross distances `f i`. -/
theorem exists_isometry (hf : ∀ i, IsMetricCoupling (f i)) (hfin : ∀ i x, ∃ y, f i x y ≠ ∞) :
    ∃ (W : Type (max w u v)) (_ : MetricSpace W) (φ : ∀ i, X i → W) (ψ : Y → W),
      (∀ i, Isometry (φ i)) ∧ Isometry ψ ∧ (∀ i x y, edist (φ i x) (ψ y) = f i x y) ∧
      range ψ ∪ ⋃ i, range (φ i) = univ := by
  let _ := sigmaPseudoEMetricSpace hf
  have hF := sigma hf
  let _ : PseudoEMetricSpace ((Σ i, X i) ⊕ Y) := hF.pseudoEMetricSpace
  let _ : TopologicalSpace ((Σ i, X i) ⊕ Y) :=
    hF.pseudoEMetricSpace.toUniformSpace.toTopologicalSpace
  -- Every point is at finite distance from every point of `Y`, hence from every other point.
  have hy₀ (z : (Σ i, X i) ⊕ Y) (y₀ : Y) : edist z (.inr y₀) ≠ ∞ := by
    obtain ⟨i, x⟩ | y := z
    · obtain ⟨y, hy⟩ := hfin i x
      exact (hF.pseudoEMetricSpace_edist_inl_inr ⟨i, x⟩ y₀).trans_ne
        (((hf i).ne_top_iff (by simp) (edist_ne_top y y₀)).2 hy)
    · exact (hF.pseudoEMetricSpace_edist_inr_inr y y₀).trans_ne (edist_ne_top y y₀)
  let _ : PseudoMetricSpace ((Σ i, X i) ⊕ Y) := PseudoEMetricSpace.toPseudoMetricSpace
    fun z z' ↦ by
      obtain ⟨y₀⟩ : Nonempty Y := z.elim (fun p ↦ ⟨(hfin p.1 p.2).choose⟩) fun y ↦ ⟨y⟩
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hy₀ z y₀, hy₀ z' y₀⟩)
        (edist_triangle_right z z' (.inr y₀))
  have hφ (i : ι) : Isometry (fun x : X i ↦ (.inl ⟨i, x⟩ : (Σ i, X i) ⊕ Y)) := fun x x' ↦
    (hF.pseudoEMetricSpace_edist_inl_inl _ _).trans (sigmaPseudoEMetricSpace_edist_mk_mk hf i x x')
  have hmk : Isometry (SeparationQuotient.mk : (Σ i, X i) ⊕ Y → _) := SeparationQuotient.edist_mk
  refine ⟨SeparationQuotient ((Σ i, X i) ⊕ Y), inferInstance,
    fun i x ↦ SeparationQuotient.mk (.inl ⟨i, x⟩), fun y ↦ SeparationQuotient.mk (.inr y),
    fun i ↦ hmk.comp (hφ i), hmk.comp hF.isometry_inr,
    fun i x y ↦ (hmk _ _).trans (hF.pseudoEMetricSpace_edist_inl_inr ⟨i, x⟩ y),
    eq_univ_of_forall fun w ↦ ?_⟩
  obtain ⟨⟨i, x⟩ | y, rfl⟩ := SeparationQuotient.surjective_mk w
  · exact .inr (mem_iUnion.2 ⟨i, x, rfl⟩)
  · exact .inl ⟨y, rfl⟩

/-- **One compact space for a family of metric couplings.** Let `f i` be metric couplings of
compact spaces `X i` with one compact space `Y`, such that every point of `X i` is at finite
distance from some point of `Y`. If the `X i` approach `Y`, in the sense that the largest distance
`⨆ x, ⨅ y, f i x y` from a point of `X i` to `Y` tends to `0` along the cofinite filter, then some
compact metric space contains isometric copies of `Y` and of all the `X i` with the cross distances
`f i`. -/
theorem exists_compactSpace_isometry [∀ i, CompactSpace (X i)] [CompactSpace Y]
    (hf : ∀ i, IsMetricCoupling (f i)) (hfin : ∀ i x, ∃ y, f i x y ≠ ∞)
    (hlim : Tendsto (fun i ↦ ⨆ x, ⨅ y, f i x y) cofinite (𝓝 0)) :
    ∃ (W : Type (max w u v)) (_ : MetricSpace W) (_ : CompactSpace W) (φ : ∀ i, X i → W)
      (ψ : Y → W), (∀ i, Isometry (φ i)) ∧ Isometry ψ ∧
      ∀ i x y, edist (φ i x) (ψ y) = f i x y := by
  obtain ⟨W, _, φ, ψ, hφ, hψ, hφψ, huniv⟩ := exists_isometry hf hfin
  refine ⟨W, inferInstance, ⟨?_⟩, φ, ψ, hφ, hψ, hφψ⟩
  -- The space is the union of the compact copies of `Y` and of the `X i`, which approach `Y`.
  have hL : IsCompact (range ψ) := isCompact_range hψ.continuous
  rw [← huniv]
  refine hL.union_iUnion_of_eventually_subset (fun i ↦ isCompact_range (hφ i).continuous)
    fun U hU hLU ↦ ?_
  obtain ⟨δ, hδ, hδU⟩ := hL.exists_thickening_subset_open hU hLU
  filter_upwards [hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))] with i hi
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := iInf_lt_iff.1 ((le_iSup (fun x ↦ ⨅ y, f i x y) x).trans_lt hi)
  exact hδU ((mem_thickening_iff_exists_edist_lt _ _).2 ⟨ψ y, ⟨y, rfl⟩, (hφψ i x y).trans_lt hy⟩)

end Realization

end TauCeti.IsMetricCoupling
