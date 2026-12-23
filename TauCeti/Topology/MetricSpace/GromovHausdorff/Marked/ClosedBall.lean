/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.GromovHausdorff.Marked.Embedding
public import TauCeti.Topology.MetricSpace.GromovHausdorff.Compactness
public import TauCeti.Topology.MetricSpace.InductiveLimit
public import TauCeti.Topology.MetricSpace.Length
import TauCeti.Topology.MetricSpace.Isometry.Restrict
import Mathlib.Tactic.Linarith

/-!
# Proper limits of sequences with compact marked balls

In length spaces, the radial inclusions of closed balls pass to the marked limits,
including the boundary. Compact marked limits at a nonnegative increasing cofinal
sequence of radii assemble into one proper metric space whose corresponding closed balls
realize those limits. In complete metric length spaces, covers of the radius-`R i` balls
by at most `N i j` balls of radius `r j`, uniformly in the sequence index, with `r j → 0`,
give a common subsequence with such marked limits.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Section 5.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Filter Set Metric GromovHausdorff
open scoped ENNReal Topology

namespace TauCeti

/-- An eventual bound on all distances to the mark holds in the marked limit. -/
theorem MarkedGHConverges.mem_closedBall_of_eventually_forall_mem_closedBall
    {ι : Type*} {A : ι → Type*} [∀ i, PseudoMetricSpace (A i)] {Y : Type*}
    [PseudoMetricSpace Y] {l : Filter ι} [l.NeBot] {x : ∀ i, A i} {a : Y} {r : ℝ}
    (ha : MarkedGHConverges x l a) (h : ∀ᶠ i in l, ∀ v : A i, v ∈ closedBall (x i) r)
    (z : Y) : z ∈ closedBall a r := by
  rw [mem_closedBall]
  by_contra! hz
  obtain ⟨i, ⟨S, hS, hmark, hD⟩, hi⟩ :=
    (((markedGHConverges_def _ _ _).mp ha (dist z a - r) (sub_pos.mpr hz)).and h).exists
  obtain ⟨v, hv⟩ := (isCorrespondence_iff.mp hS).2 z
  have hdist := abs_dist_sub_dist_lt_of_distortion_lt hv hmark hD
  linarith [(abs_lt.mp hdist).1, mem_closedBall.mp (hi v)]

/-- Every point of a marked limit of radius `r` closed balls is within distance `r`
of the limiting mark. -/
theorem MarkedGHConverges.mem_closedBall_of_closedBall {ι : Type*} {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] {A : Type*} [PseudoMetricSpace A] {l : Filter ι} [l.NeBot]
    {x : ∀ i, X i} {a : A} {r : ℝ} (hr : 0 ≤ r)
    (ha : MarkedGHConverges (fun i ↦ ⟨x i, mem_closedBall_self hr⟩ :
      ∀ i, closedBall (x i) r) l a) (z : A) : z ∈ closedBall a r :=
  ha.mem_closedBall_of_eventually_forall_mem_closedBall
    (.of_forall fun _ v ↦ by simpa only [mem_closedBall, Subtype.dist_eq] using v.property) z

section Transition

variable {ι : Type*} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
  [∀ i, IsLengthSpace (X i)]
  {A B : Type*} [PseudoMetricSpace A] [CompactSpace A] [MetricSpace B] [CompactSpace B]

/-- The marked limit of the closed `r`-balls of length spaces embeds isometrically onto
the radius `r` closed ball in the marked limit of their closed `R`-balls. -/
theorem MarkedGHConverges.exists_isometry_range_closedBall {l : Filter ι} [l.NeBot]
    {x : ∀ i, X i} {a : A} {b : B} {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R)
    (ha : MarkedGHConverges (fun i ↦ ⟨x i, mem_closedBall_self hr⟩ :
      ∀ i, closedBall (x i) r) l a)
    (hb : MarkedGHConverges (fun i ↦ ⟨x i, mem_closedBall_self (hr.trans hrR)⟩ :
      ∀ i, closedBall (x i) R) l b) :
    ∃ e : A → B, Isometry e ∧ e a = b ∧ range e = closedBall b r := by
  let f (i : ι) : closedBall (x i) r → closedBall (x i) R :=
    Set.MapsTo.restrict id _ _ (closedBall_subset_closedBall hrR)
  have hnear (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in l, ∀ z ∈ ball (⟨x i, mem_closedBall_self (hr.trans hrR)⟩ :
        closedBall (x i) R) (r + ε), ∃ w, dist (f i w) z ≤ ε :=
    .of_forall fun i z hz ↦ by
      rw [mem_ball, Subtype.dist_eq] at hz
      obtain ⟨w, hw, hd⟩ := IsLengthSpace.exists_mem_closedBall_dist_lt hr hε hz
      refine ⟨⟨w, hw⟩, ?_⟩
      rw [Subtype.dist_eq]
      calc
        dist (f i ⟨w, hw⟩ : X i) (z : X i) = dist w z :=
          congrArg (fun u : X i ↦ dist u (z : X i)) (Set.MapsTo.val_restrict_apply _ _)
        _ ≤ ε := hd.le
  obtain ⟨e, he, hbase, hcover⟩ := ha.exists_isometry_closedBall_subset_range hb
    f (.of_forall fun _ ↦ isometry_id.mapsToRestrict (closedBall_subset_closedBall hrR))
    (.of_forall fun _ ↦ Subtype.ext (Set.MapsTo.val_restrict_apply _ _)) hnear
  refine ⟨e, he, hbase, subset_antisymm ?_ hcover⟩
  rintro _ ⟨z, rfl⟩
  simpa only [hbase] using he.mapsTo_closedBall a r (ha.mem_closedBall_of_closedBall hr z)

end Transition

section Assembly

/-- Given compact marked limits of closed balls at a nonnegative increasing cofinal sequence
of radii in length pseudometric spaces, one proper metric space realizes these marked limits
as its corresponding closed balls. -/
theorem exists_properSpace_markedGHConverges_closedBall_of_compact_stages
    {ι : Type*} {X : ι → Type*} {l : Filter ι} [l.NeBot]
    [∀ n, PseudoMetricSpace (X n)] [∀ n, IsLengthSpace (X n)]
    {R : ℕ → ℝ} (hR₀ : ∀ i, 0 ≤ R i) (hR : Monotone R) (hRtop : Tendsto R atTop atTop)
    (x : ∀ n, X n) (Y : ℕ → Type u) [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    (y : ∀ i, Y i)
    (h : ∀ i : ℕ, MarkedGHConverges (fun n ↦
      (⟨x n, mem_closedBall_self (hR₀ i)⟩ : closedBall (x n) (R i))) l (y i)) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : ProperSpace Z) (z : Z),
      ∀ i : ℕ, MarkedGHConverges (fun n ↦
        (⟨x n, mem_closedBall_self (hR₀ i)⟩ : closedBall (x n) (R i))) l
        (⟨z, mem_closedBall_self (hR₀ i)⟩ : closedBall z (R i)) := by
  classical
  choose f hf hfy hball using fun i ↦ (h i).exists_isometry_range_closedBall
    (hR₀ i) (hR (Nat.le_succ i)) (h (i + 1))
  let z := toInductiveLimit hf 0 (y 0)
  let : ProperSpace (InductiveLimit hf) :=
    properSpace_inductiveLimit y hfy hR hRtop hball
  refine ⟨InductiveLimit hf, inferInstance, inferInstance, z, fun i ↦ ?_⟩
  have hri : range (toInductiveLimit hf i) = closedBall z (R i) :=
    range_toInductiveLimit_eq_closedBall y hfy hR hball i
  let g := Set.codRestrict (toInductiveLimit hf i) (closedBall z (R i)) fun u ↦
    hri ▸ mem_range_self u
  have hg : Isometry g := Isometry.of_dist_eq (toInductiveLimit_isometry hf i).dist_eq
  have hsurj : Function.Surjective g := (Set.surjective_codRestrict _).mpr hri
  have hyi : g (y i) = ⟨z, mem_closedBall_self (hR₀ i)⟩ :=
    Subtype.ext (toInductiveLimit_basepoint y hfy i)
  exact hyi ▸ (h i).map hg hsurj

/-- Suppose the closed balls of radius `R i` in a sequence of pointed complete metric length
spaces admit covers by at most `N i j` balls of radius `r j`, uniformly in the sequence index,
with `r j → 0`. There is a common subsequence converging to the corresponding marked closed
balls of one proper metric space at any nonnegative increasing cofinal sequence `R` of radii. -/
theorem exists_subseq_markedGHConverges_closedBall_of_uniform_finite_cover
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, IsLengthSpace (X n)] [∀ n, CompleteSpace (X n)]
    {R : ℕ → ℝ} (hR₀ : ∀ i, 0 ≤ R i) (hR : Monotone R) (hRtop : Tendsto R atTop atTop)
    (x : ∀ n, X n) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (N : ℕ → ℕ → ℕ)
    (hcover : ∀ (i n j : ℕ), ∃ C : Finset (closedBall (x n) (R i)),
      C.card ≤ N i j ∧ univ ⊆ ⋃ z ∈ C, ball z (r j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y) (y : Y),
        ∀ i : ℕ, MarkedGHConverges (fun n ↦ (⟨x (φ n), mem_closedBall_self (hR₀ i)⟩ :
          closedBall (x (φ n)) (R i))) atTop
          (⟨y, mem_closedBall_self (hR₀ i)⟩ : closedBall y (R i)) := by
  let B (i n : ℕ) := closedBall (x n) (R i)
  let b (i n : ℕ) : B i n := ⟨x n, mem_closedBall_self (hR₀ i)⟩
  let (i n : ℕ) : CompactSpace (B i n) := by
    let : CompleteSpace (B i n) := isClosed_closedBall.isComplete.completeSpace_coe
    apply isCompact_univ_iff.mp
    refine TotallyBounded.isCompact_of_isClosed ?_ isClosed_univ
    refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
    obtain ⟨j, hj⟩ := (hr.eventually (eventually_lt_nhds hε)).exists
    obtain ⟨C, _, hC⟩ := hcover i n j
    refine ⟨C, C.finite_toSet, hC.trans ?_⟩
    exact iUnion_mono fun z ↦ iUnion_mono fun _ ↦ ball_subset_ball hj.le
  let (i n : ℕ) : Nonempty (B i n) := ⟨b i n⟩
  have ht (i : ℕ) : TotallyBounded (range fun n ↦ toGHSpace (B i n)) := by
    have hdiam (n : ℕ) : diam (univ : Set (B i n)) ≤ 2 * R i := by
      rw [← isometry_subtypeVal.diam_range, Subtype.range_coe]
      exact Metric.diam_closedBall (hR₀ i)
    have hcompact := isCompact_closure_range_toGHSpace_of_uniform_finite_cover
      (fun n ↦ ↥(B i n)) hr hdiam (hcover i)
    exact hcompact.totallyBounded.subset subset_closure
  obtain ⟨φ, hφ, p, c, hc⟩ := exists_common_subseq_markedGHConverges_of_totallyBounded b ht
  exact ⟨φ, hφ, exists_properSpace_markedGHConverges_closedBall_of_compact_stages hR₀ hR hRtop
    (fun n ↦ x (φ n))
    (fun i ↦ (p i).Rep) c hc⟩

end Assembly

end TauCeti
