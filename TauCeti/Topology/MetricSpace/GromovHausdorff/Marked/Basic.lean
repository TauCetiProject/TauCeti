/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.GromovHausdorff.Correspondence

/-!
# Marked Gromov–Hausdorff convergence

A correspondence between pointed metric spaces records their marks when it contains the pair
of distinguished points. Allowing its distortion to tend to zero expresses marked convergence.

## Main results

* `markedGHConverges_map_iff`: surjective isometries preserve and reflect marked convergence.
* `MarkedGHConverges.tendsto_ghDist`: marked convergence of nonempty compact metric spaces
  implies Gromov–Hausdorff convergence of the underlying spaces.
* `exists_common_subseq_markedGHConverges`: countably many sequences with given compact
  Gromov–Hausdorff limits admit marked limits along one common subsequence.
* `exists_common_subseq_markedGHConverges_of_totallyBounded`: the same conclusion holds when
  each sequence has totally bounded image in Gromov–Hausdorff space.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Section 5.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Filter Set Metric GromovHausdorff
open scoped ENNReal Topology

namespace TauCeti

variable {Y : Type*} [PseudoMetricSpace Y]
  {ι : Type*} {A : ι → Type*} [∀ k, PseudoMetricSpace (A k)]

/-- Correspondences containing the distinguished pair eventually exist with arbitrarily
small distortion. For compact metric spaces this is marked Gromov–Hausdorff convergence. -/
def MarkedGHConverges (a : ∀ k, A k) (l : Filter ι) (y : Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in l, ∃ C : Set (A k × Y),
    IsCorrespondence C ∧ (a k, y) ∈ C ∧ distortion C < ENNReal.ofReal ε

/-- Marked convergence is characterized by eventual small-distortion correspondences
containing the distinguished pair. -/
theorem markedGHConverges_def (a : ∀ k, A k) (l : Filter ι) (y : Y) :
    MarkedGHConverges a l y ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in l, ∃ C : Set (A k × Y),
        IsCorrespondence C ∧ (a k, y) ∈ C ∧ distortion C < ENNReal.ofReal ε :=
  (Iff.rfl)

/-- Marked convergence persists along a finer filter. -/
theorem MarkedGHConverges.mono_left {a : ∀ k, A k} {l l' : Filter ι} {y : Y}
    (h : MarkedGHConverges a l y) (hle : l' ≤ l) : MarkedGHConverges a l' y :=
  (markedGHConverges_def a l' y).mpr fun ε hε ↦
    hle ((markedGHConverges_def a l y).mp h ε hε)

/-- Marked convergence passes to a subsequence. -/
theorem MarkedGHConverges.comp {a : ∀ k, A k} {l : Filter ι} {y : Y}
    {κ : Type*} {φ : κ → ι} {l' : Filter κ}
    (h : MarkedGHConverges a l y) (hφ : Tendsto φ l' l) :
    MarkedGHConverges (fun k ↦ a (φ k)) l' y :=
  (markedGHConverges_def _ l' y).mpr fun ε hε ↦
    hφ.eventually ((markedGHConverges_def a l y).mp h ε hε)

/-- A surjective isometry of target spaces preserves and reflects marked convergence. -/
theorem markedGHConverges_map_iff {B : Type*} [PseudoMetricSpace B]
    {l : Filter ι} {x : ∀ n, A n} {a : Y} {f : Y → B} (hf : Isometry f)
    (hsurj : Function.Surjective f) :
    MarkedGHConverges x l (f a) ↔ MarkedGHConverges x l a := by
  have hgraph := isCorrespondence_graph hsurj
  have hzero := distortion_graph_eq_zero_iff.mpr hf
  constructor <;> intro h <;> apply (markedGHConverges_def _ _ _).mpr <;> intro ε hε
  · filter_upwards [(markedGHConverges_def _ _ _).mp h ε hε] with n ⟨R, hR, ha, hD⟩
    refine ⟨SetRel.comp R (Function.graph f).inv, hR.comp (isCorrespondence_inv.mpr hgraph),
      SetRel.prodMk_mem_comp ha rfl, (distortion_comp_le R _).trans_lt ?_⟩
    simpa only [distortion_inv, hzero, add_zero] using hD
  · filter_upwards [(markedGHConverges_def _ _ _).mp h ε hε] with n ⟨R, hR, ha, hD⟩
    refine ⟨SetRel.comp R (Function.graph f), hR.comp hgraph,
      SetRel.prodMk_mem_comp ha rfl, (distortion_comp_le R _).trans_lt ?_⟩
    simpa only [hzero, add_zero] using hD

/-- Marked convergence persists after transporting the target along a surjective isometry. -/
theorem MarkedGHConverges.map {B : Type*} [PseudoMetricSpace B]
    {l : Filter ι} {x : ∀ n, A n} {a : Y} (h : MarkedGHConverges x l a)
    {f : Y → B} (hf : Isometry f) (hsurj : Function.Surjective f) :
    MarkedGHConverges x l (f a) :=
  (markedGHConverges_map_iff hf hsurj).mpr h

section UnmarkedConvergence

variable {B : ι → Type*} [∀ k, MetricSpace (B k)] [∀ k, CompactSpace (B k)]
  [∀ k, Nonempty (B k)] {Z : Type*} [MetricSpace Z] [CompactSpace Z] [Nonempty Z]

/-- Marked convergence of nonempty compact metric spaces implies Gromov–Hausdorff convergence. -/
theorem MarkedGHConverges.tendsto_ghDist {b : ∀ k, B k} {l : Filter ι} {z : Z}
    (h : MarkedGHConverges b l z) : Tendsto (fun k ↦ ghDist (B k) Z) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun r hr ↦ Filter.Eventually.of_forall fun k ↦ ?_, fun r hr ↦ ?_⟩
  · exact hr.trans_le ghDist_nonneg
  · filter_upwards [(markedGHConverges_def b l z).mp h r hr] with k ⟨R, hR, _, hD⟩
    have hbound := ghDist_le_toReal_distortion_div_two hR
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hD.le
    rw [ENNReal.toReal_ofReal hr.le] at hreal
    linarith

end UnmarkedConvergence

section CompactExtraction

/-- For countably many sequences of compact spaces with given unmarked GH limits, one common
subsequence converges with marks on every limit. Each limit retains its given compact carrier.
The index `i` can record the radii of compact closed balls. -/
theorem exists_common_subseq_markedGHConverges
    {B : ℕ → ℕ → Type*} {C : ℕ → Type*}
    [∀ i n, MetricSpace (B i n)] [∀ i n, CompactSpace (B i n)]
    [∀ i, MetricSpace (C i)] [∀ i, CompactSpace (C i)] [∀ i, Nonempty (C i)]
    (b : ∀ i n, B i n)
    (h : ∀ i, letI : ∀ n, Nonempty (B i n) := fun n ↦ ⟨b i n⟩
      Tendsto (fun n ↦ ghDist (B i n) (C i)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ∀ i, C i,
      ∀ i, MarkedGHConverges (fun n ↦ b i (φ n)) atTop (c i) := by
  classical
  let : ∀ i n, Nonempty (B i n) := fun i n ↦ ⟨b i n⟩
  choose R hR hD using fun i n ↦
    exists_isCorrespondence_and_distortion_le_ofReal_two_mul_ghDist (B i n) (C i)
  choose near hnear using fun i n ↦ (isCorrespondence_iff.mp (hR i n)).1 (b i n)
  obtain ⟨c, φ, hφ, hc⟩ := CompactSpace.tendsto_subseq (fun n i ↦ near i n)
  refine ⟨φ, hφ, c, fun i ↦ (markedGHConverges_def _ _ _).mpr fun ε hε ↦ ?_⟩
  have hnear' : Tendsto (fun n ↦ near i (φ n)) atTop (𝓝 (c i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hc
  have hd := (h i).comp hφ.tendsto_atTop
  have hd' := (hd.const_mul 2).add (tendsto_iff_dist_tendsto_zero.mp hnear')
  have hsmall : ∀ᶠ n in atTop, 2 * ghDist (B i (φ n)) (C i) +
      dist (near i (φ n)) (c i) < ε := by
    apply hd'.eventually_lt_const
    simpa using hε
  filter_upwards [hsmall] with n hn
  refine ⟨insert (b i (φ n), c i) (R i (φ n)), (hR i (φ n)).mono (subset_insert _ _),
    mem_insert _ _, ?_⟩
  calc
    distortion (insert (b i (φ n), c i) (R i (φ n))) ≤
        distortion (R i (φ n)) + edist (c i) (near i (φ n)) :=
      distortion_insert_le_of_mem _ _ _ (hnear i (φ n))
    _ ≤ ENNReal.ofReal (2 * ghDist (B i (φ n)) (C i)) +
        ENNReal.ofReal (dist (near i (φ n)) (c i)) := by
      rw [edist_dist, dist_comm (c i)]
      exact add_le_add_left (hD i (φ n)) _
    _ < ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) ghDist_nonneg) dist_nonneg]
      exact ENNReal.ofReal_lt_ofReal_iff hε |>.mpr hn

/-- If the compact spaces at each stage form a totally bounded family in GH space, one
common subsequence admits a marked compact limit at every stage. -/
theorem exists_common_subseq_markedGHConverges_of_totallyBounded
    {B : ℕ → ℕ → Type*} [∀ i n, MetricSpace (B i n)] [∀ i n, CompactSpace (B i n)]
    (b : ∀ i n, B i n)
    (h : ∀ i, letI : ∀ n, Nonempty (B i n) := fun n ↦ ⟨b i n⟩
      TotallyBounded (range fun n ↦ toGHSpace (B i n))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p : ℕ → GHSpace, ∃ c : ∀ i, (p i).Rep,
      ∀ i, MarkedGHConverges (fun n ↦ b i (φ n)) atTop (c i) := by
  let : ∀ i n, Nonempty (B i n) := fun i n ↦ ⟨b i n⟩
  let X (i : ℕ) := closure (range fun n ↦ toGHSpace (B i n))
  let : ∀ i, CompactSpace (X i) := fun i ↦
    isCompact_iff_compactSpace.mp ((h i).closure.isCompact_of_isClosed isClosed_closure)
  let f (n i : ℕ) : X i := ⟨toGHSpace (B i n), subset_closure (mem_range_self n)⟩
  obtain ⟨q, φ, hφ, hq⟩ := CompactSpace.tendsto_subseq f
  have hdist (i : ℕ) : Tendsto (fun n ↦ ghDist (B i (φ n)) (q i).val.Rep) atTop (𝓝 0) := by
    have hproj : Continuous (fun a : ∀ j, X j ↦ (a i).val) :=
      continuous_subtypeVal.comp (continuous_apply i)
    have hconv := hproj.continuousAt.tendsto.comp hq
    have hrepr (n : ℕ) :
        ghDist (B i (φ n)) (q i).val.Rep = dist (toGHSpace (B i (φ n))) (q i).val := by
      rw [ghDist, GHSpace.toGHSpace_rep]
    simpa only [hrepr, Function.comp_apply, f] using
      tendsto_iff_dist_tendsto_zero.mp hconv
  obtain ⟨ψ, hψ, c, hc⟩ :=
    exists_common_subseq_markedGHConverges (B := fun i n ↦ B i (φ n))
      (C := fun i ↦ (q i).val.Rep) (fun i n ↦ b i (φ n)) hdist
  exact ⟨φ ∘ ψ, hφ.comp hψ, fun i ↦ (q i).val, c, hc⟩

end CompactExtraction

end TauCeti
