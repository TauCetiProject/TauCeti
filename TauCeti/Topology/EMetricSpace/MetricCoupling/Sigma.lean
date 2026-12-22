/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.EMetricSpace.MetricCoupling
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Topology.Compactness.Compact

/-!
# Gluing a family of spaces to one space along metric couplings

Let `f i` be a metric coupling (`TauCeti.IsMetricCoupling`) of `X i` with one fixed space `Y`, for
every `i` in an index type. All the spaces `X i` can be glued to `Y` at once: two points
`x : X i` and `x' : X j` with `i ≠ j` are placed at distance `⨅ y, f i x y + f j x' y`, the length
of the shortest path through a point of `Y`. This is an extended pseudometric on the disjoint union
`Σ i, X i` (`TauCeti.IsMetricCoupling.sigmaPseudoEMetricSpace`), and the cross distances `f i` are
together a metric coupling of `Σ i, X i` with `Y` (`TauCeti.IsMetricCoupling.sigma`).

When the spaces are compact and the `X i` approach `Y` along the cofinite filter, the glued space
is compact. Its metric quotient is therefore one compact metric space containing isometric copies
of all the `X i` and of `Y`, with the prescribed cross distances
(`TauCeti.IsMetricCoupling.exists_compactSpace_isometry`). This turns a sequence of comparisons of
`X n` with `Y`, each in its own common space, into convergence inside a single compact space.

## Main definitions

* `TauCeti.IsMetricCoupling.sigmaPseudoEMetricSpace`: the extended pseudometric on `Σ i, X i`
  whose paths between different summands pass through `Y`.

## Main statements

* `TauCeti.IsMetricCoupling.sigma`: the cross distances `f i` form a metric coupling of
  `Σ i, X i` with `Y`.
* `TauCeti.IsMetricCoupling.exists_compactSpace_isometry`: the compact realization of a family of
  metric couplings.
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

/-- The distance inside one summand of a disjoint union, equal to `∞` between two summands. -/
private def fiberEDist (p q : Σ i, X i) : ℝ≥0∞ :=
  ⨅ h : p.1 = q.1, edist (h ▸ p.2) q.2

private theorem fiberEDist_mk_mk (i : ι) (x x' : X i) :
    fiberEDist (⟨i, x⟩ : Σ i, X i) ⟨i, x'⟩ = edist x x' := by
  simp [fiberEDist]

private theorem fiberEDist_of_ne {i j : ι} (hij : i ≠ j) (x : X i) (x' : X j) :
    fiberEDist (⟨i, x⟩ : Σ i, X i) ⟨j, x'⟩ = ∞ := by
  simp [fiberEDist, hij]

private theorem fiberEDist_comm (p q : Σ i, X i) : fiberEDist p q = fiberEDist q p := by
  obtain ⟨i, x⟩ := p
  obtain ⟨j, x'⟩ := q
  obtain rfl | hij := eq_or_ne i j
  · simp [fiberEDist_mk_mk, edist_comm]
  · rw [fiberEDist_of_ne hij, fiberEDist_of_ne hij.symm]

private theorem fiberEDist_triangle (p q r : Σ i, X i) :
    fiberEDist p r ≤ fiberEDist p q + fiberEDist q r := by
  obtain ⟨i, x⟩ := p
  obtain ⟨j, x'⟩ := q
  obtain ⟨k, x''⟩ := r
  obtain rfl | hij := eq_or_ne i j
  · obtain rfl | hik := eq_or_ne i k
    · simpa only [fiberEDist_mk_mk] using edist_triangle x x' x''
    · simp [fiberEDist_of_ne hik]
  · simp [fiberEDist_of_ne hij]

private theorem le_fiberEDist_add (hf : ∀ i, IsMetricCoupling (f i)) (p q : Σ i, X i) (y : Y) :
    f p.1 p.2 y ≤ fiberEDist p q + f q.1 q.2 y := by
  obtain ⟨i, x⟩ := p
  obtain ⟨j, x'⟩ := q
  obtain rfl | hij := eq_or_ne i j
  · simpa only [fiberEDist_mk_mk] using (hf i).le_edist_add_left x x' y
  · simp [fiberEDist_of_ne hij]

/-- The length of the shortest path through `Y` between two points of the disjoint union. -/
private def viaEDist (f : ∀ i, X i → Y → ℝ≥0∞) (p q : Σ i, X i) : ℝ≥0∞ :=
  ⨅ y, f p.1 p.2 y + f q.1 q.2 y

omit [∀ i, PseudoEMetricSpace (X i)] [PseudoEMetricSpace Y] in
private theorem viaEDist_comm (p q : Σ i, X i) : viaEDist f p q = viaEDist f q p := by
  simp only [viaEDist, add_comm]

private theorem viaEDist_le_fiberEDist_add (hf : ∀ i, IsMetricCoupling (f i))
    (p q r : Σ i, X i) : viaEDist f p r ≤ fiberEDist p q + viaEDist f q r := by
  rw [viaEDist, viaEDist, ENNReal.add_iInf]
  refine iInf_mono fun y ↦ ?_
  rw [← add_assoc]
  gcongr
  exact le_fiberEDist_add hf p q y

private theorem viaEDist_triangle (hf : ∀ i, IsMetricCoupling (f i)) (p q r : Σ i, X i) :
    viaEDist f p r ≤ viaEDist f p q + viaEDist f q r := by
  refine ENNReal.le_iInf_add_iInf fun y y' ↦ (iInf_le _ y).trans ?_
  calc f p.1 p.2 y + f r.1 r.2 y
      ≤ f p.1 p.2 y + (f r.1 r.2 y' + edist y' y) := by
        gcongr; exact (hf r.1).le_add_edist_right _ y y'
    _ ≤ f p.1 p.2 y + (f r.1 r.2 y' + (f q.1 q.2 y' + f q.1 q.2 y)) := by
        gcongr; exact (hf q.1).edist_right_le _ y' y
    _ = f p.1 p.2 y + f q.1 q.2 y + (f q.1 q.2 y' + f r.1 r.2 y') := by ring

/-- **Gluing a family of spaces along one space.** Metric couplings `f i` of the spaces `X i` with
one space `Y` give the extended pseudometric on `Σ i, X i` that restricts to the distance of each
`X i` and in which the distance from `x : X i` to `x' : X j`, for `i ≠ j`, is the length
`⨅ y, f i x y + f j x' y` of the shortest path through a point of `Y`. It is not an instance, since
it depends on the couplings. -/
@[instance_reducible]
def sigmaPseudoEMetricSpace (hf : ∀ i, IsMetricCoupling (f i)) :
    PseudoEMetricSpace (Σ i, X i) where
  edist p q := min (fiberEDist p q) (viaEDist f p q)
  edist_self p := by
    obtain ⟨i, x⟩ := p
    simp [fiberEDist_mk_mk]
  edist_comm p q := by rw [fiberEDist_comm, viaEDist_comm]
  edist_triangle p q r := by
    rw [min_add, add_min, add_min]
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · exact (min_le_left _ _).trans (fiberEDist_triangle p q r)
    · exact (min_le_right _ _).trans (viaEDist_le_fiberEDist_add hf p q r)
    · refine (min_le_right _ _).trans ?_
      rw [viaEDist_comm p r, viaEDist_comm p q, fiberEDist_comm q r, add_comm]
      exact viaEDist_le_fiberEDist_add hf r q p
    · exact (min_le_right _ _).trans (viaEDist_triangle hf p q r)

private theorem sigmaPseudoEMetricSpace_edist (hf : ∀ i, IsMetricCoupling (f i))
    (p q : Σ i, X i) :
    (sigmaPseudoEMetricSpace hf).edist p q = min (fiberEDist p q) (viaEDist f p q) :=
  rfl

/-- The glued extended pseudometric restricts to the distance of each summand. -/
@[simp]
theorem sigmaPseudoEMetricSpace_edist_mk_mk (hf : ∀ i, IsMetricCoupling (f i)) (i : ι)
    (x x' : X i) : (sigmaPseudoEMetricSpace hf).edist ⟨i, x⟩ ⟨i, x'⟩ = edist x x' := by
  rw [sigmaPseudoEMetricSpace_edist, fiberEDist_mk_mk]
  refine min_eq_left ?_
  exact le_iInf fun y ↦ (hf i).edist_left_le x x' y

/-- Between two different summands, the glued extended pseudometric is the length of the shortest
path through `Y`. -/
theorem sigmaPseudoEMetricSpace_edist_of_ne (hf : ∀ i, IsMetricCoupling (f i)) {i j : ι}
    (hij : i ≠ j) (x : X i) (x' : X j) :
    (sigmaPseudoEMetricSpace hf).edist ⟨i, x⟩ ⟨j, x'⟩ = ⨅ y, f i x y + f j x' y := by
  rw [sigmaPseudoEMetricSpace_edist, fiberEDist_of_ne hij, min_eq_right le_top, viaEDist]

/-- **The couplings of a family form one coupling.** The cross distances `f i` form a metric
coupling of the disjoint union `Σ i, X i`, glued through `Y`, with `Y`. -/
theorem sigma (hf : ∀ i, IsMetricCoupling (f i)) :
    letI := sigmaPseudoEMetricSpace hf
    IsMetricCoupling fun (p : Σ i, X i) (y : Y) ↦ f p.1 p.2 y := by
  let := sigmaPseudoEMetricSpace hf
  refine ⟨fun p q y ↦ ?_, fun p y y' ↦ (hf p.1).le_add_edist_right _ y y', fun p q y ↦ ?_,
    fun p y y' ↦ (hf p.1).edist_right_le _ y y'⟩
  · rw [sigmaPseudoEMetricSpace_edist hf, min_add]
    refine le_min (le_fiberEDist_add hf p q y) ?_
    rw [viaEDist, ENNReal.iInf_add]
    refine le_iInf fun y' ↦ ?_
    calc f p.1 p.2 y ≤ f p.1 p.2 y' + edist y' y := (hf p.1).le_add_edist_right _ y y'
      _ ≤ f p.1 p.2 y' + (f q.1 q.2 y' + f q.1 q.2 y) := by
        gcongr; exact (hf q.1).edist_right_le _ y' y
      _ = f p.1 p.2 y' + f q.1 q.2 y' + f q.1 q.2 y := (add_assoc _ _ _).symm
  · rw [sigmaPseudoEMetricSpace_edist hf]
    exact (min_le_right _ _).trans (iInf_le _ y)

end PseudoEMetric

section Compact

variable {ι : Type w} {X : ι → Type u} {Y : Type v} [∀ i, PseudoMetricSpace (X i)]
  [∀ i, CompactSpace (X i)] [PseudoMetricSpace Y] [CompactSpace Y]
  {f : ∀ i, X i → Y → ℝ≥0∞}

/-- **One compact space for a family of metric couplings.** Let `f i` be metric couplings of
compact spaces `X i` with one compact space `Y`, such that every point of `X i` is at finite
distance from some point of `Y`. If the `X i` approach `Y`, in the sense that the largest distance
`⨆ x, ⨅ y, f i x y` from a point of `X i` to `Y` tends to `0` along the cofinite filter, then some
compact metric space contains isometric copies of `Y` and of all the `X i` with the cross distances
`f i`. -/
theorem exists_compactSpace_isometry (hf : ∀ i, IsMetricCoupling (f i))
    (hfin : ∀ i x, ∃ y, f i x y ≠ ∞)
    (hlim : Tendsto (fun i ↦ ⨆ x, ⨅ y, f i x y) cofinite (𝓝 0)) :
    ∃ (W : Type (max w u v)) (_ : MetricSpace W) (_ : CompactSpace W) (φ : ∀ i, X i → W)
      (ψ : Y → W), (∀ i, Isometry (φ i)) ∧ Isometry ψ ∧
      ∀ i x y, edist (φ i x) (ψ y) = f i x y := by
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
        (((hf i).ne_top_iff (edist_ne_top x x) (edist_ne_top y y₀)).2 hy)
    · exact (hF.pseudoEMetricSpace_edist_inr_inr y y₀).trans_ne (edist_ne_top y y₀)
  let _ : PseudoMetricSpace ((Σ i, X i) ⊕ Y) := PseudoEMetricSpace.toPseudoMetricSpace
    fun z z' ↦ by
      obtain ⟨y₀⟩ : Nonempty Y := z.elim (fun p ↦ ⟨(hfin p.1 p.2).choose⟩) fun y ↦ ⟨y⟩
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hy₀ z y₀, hy₀ z' y₀⟩)
        (edist_triangle_right z z' (.inr y₀))
  have hφ (i : ι) : Isometry (fun x : X i ↦ (.inl ⟨i, x⟩ : (Σ i, X i) ⊕ Y)) := fun x x' ↦
    (hF.pseudoEMetricSpace_edist_inl_inl _ _).trans (sigmaPseudoEMetricSpace_edist_mk_mk hf i x x')
  have hψ : Isometry (.inr : Y → (Σ i, X i) ⊕ Y) := hF.isometry_inr
  -- The glued space is the union of the compact copies of `Y` and of the `X i`, which approach `Y`.
  have hcompact : CompactSpace ((Σ i, X i) ⊕ Y) := by
    refine ⟨?_⟩
    have hL : IsCompact (range (.inr : Y → (Σ i, X i) ⊕ Y)) := isCompact_range hψ.continuous
    convert hL.union_iUnion_of_eventually_subset (fun i ↦ isCompact_range (hφ i).continuous) ?_
    · refine (eq_univ_of_forall ?_).symm
      rintro (⟨i, x⟩ | y)
      · exact .inr (mem_iUnion.2 ⟨i, x, rfl⟩)
      · exact .inl ⟨y, rfl⟩
    · intro U hU hLU
      obtain ⟨δ, hδ, hδU⟩ := hL.exists_thickening_subset_open hU hLU
      filter_upwards [hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))] with i hi
      rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := iInf_lt_iff.1 ((le_iSup (fun x ↦ ⨅ y, f i x y) x).trans_lt hi)
      exact hδU ((mem_thickening_iff_exists_edist_lt _ _).2 ⟨.inr y, ⟨y, rfl⟩,
        (hF.pseudoEMetricSpace_edist_inl_inr ⟨i, x⟩ y).trans_lt hy⟩)
  have hmk : Isometry (SeparationQuotient.mk : (Σ i, X i) ⊕ Y → _) := SeparationQuotient.edist_mk
  exact ⟨SeparationQuotient ((Σ i, X i) ⊕ Y), inferInstance,
    SeparationQuotient.surjective_mk.compactSpace SeparationQuotient.continuous_mk,
    fun i x ↦ SeparationQuotient.mk (.inl ⟨i, x⟩), fun y ↦ SeparationQuotient.mk (.inr y),
    fun i ↦ hmk.comp (hφ i), hmk.comp hψ,
    fun i x y ↦ (hmk _ _).trans (hF.pseudoEMetricSpace_edist_inl_inr ⟨i, x⟩ y)⟩

end Compact

end TauCeti.IsMetricCoupling
