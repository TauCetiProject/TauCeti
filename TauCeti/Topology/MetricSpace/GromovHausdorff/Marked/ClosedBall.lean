/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.GromovHausdorff.Marked.Embedding
public import TauCeti.Topology.MetricSpace.GromovHausdorff.Compactness
public import TauCeti.Topology.MetricSpace.InductiveLimit
public import TauCeti.Topology.MetricSpace.Length.Proper
import TauCeti.Topology.MetricSpace.Isometry.Restrict
import Mathlib.Tactic.Linarith

/-!
# Proper limits of sequences with compact marked balls

In geodesic spaces, the radial inclusions of closed balls pass to the marked limits,
including the boundary. The compact limit stages therefore assemble into one proper
metric space whose closed balls retain the marked convergence.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Section 5.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Filter Set Metric GromovHausdorff
open scoped ENNReal Topology

namespace TauCeti

private theorem exists_dist_closedBall_restrict_le {X : Type*}
    [PseudoMetricSpace X] [IsGeodesicSpace X]
    {x : X} {r R ε : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) {z : closedBall x R}
    (hz : dist (z : X) x ≤ r + ε) (hε : 0 ≤ ε) :
    ∃ w, dist (Set.MapsTo.restrict id _ _ (closedBall_subset_closedBall hrR) w) z ≤ ε := by
  by_cases hz' : dist (z : X) x ≤ r
  · refine ⟨⟨z, hz'⟩, ?_⟩
    -- Both subtype points have the same ambient value.
    change dist (z : X) (z : X) ≤ ε
    simpa only [dist_self] using hε
  have hd : 0 < dist x (z : X) := by rw [dist_comm]; linarith
  let t := r / dist x (z : X)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hr hd.le, (div_le_one hd).2 (by rw [dist_comm]; linarith)⟩
  obtain ⟨c, hc⟩ := IsGeodesicSpace.exists_isGeodesicSegment x (z : X)
  have hmul : t * dist x (z : X) = r := div_mul_cancel₀ _ hd.ne'
  have hw : c t ∈ closedBall x r := by
    rw [mem_closedBall, dist_comm (c t), hc.dist_source_apply ht, hmul]
  refine ⟨⟨c t, hw⟩, ?_⟩
  -- Use the ambient distance to apply the geodesic segment formula.
  change dist (c t) (z : X) ≤ ε
  rw [hc.dist_apply_target ht]
  rw [dist_comm (z : X) x] at hz
  nlinarith

section Transition

variable {ι : Type*} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
  [∀ i, IsGeodesicSpace (X i)]
  {A B : Type*} [PseudoMetricSpace A] [CompactSpace A] [MetricSpace B] [CompactSpace B]

/-- The marked limit of the closed `r`-balls of geodesic spaces embeds isometrically onto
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
      ∀ᶠ i in l, ∀ z ∈ closedBall (⟨x i, mem_closedBall_self (hr.trans hrR)⟩ :
        closedBall (x i) R) (r + ε), ∃ w, dist (f i w) z ≤ ε :=
    .of_forall fun _ _ hz ↦ exists_dist_closedBall_restrict_le hr hrR hz hε.le
  obtain ⟨e, he, hbase, hcover⟩ := ha.exists_isometry_closedBall_subset_range hb
    f (.of_forall fun _ ↦ isometry_id.mapsToRestrict (closedBall_subset_closedBall hrR))
    (.of_forall fun _ ↦ rfl) hnear
  have hsource (z : A) : z ∈ closedBall a r := by
    rw [mem_closedBall]
    by_contra! hz
    let ε := dist z a - r
    have hε : 0 < ε := sub_pos.mpr hz
    obtain ⟨i, S, hS, hmark, hD⟩ := ((markedGHConverges_def _ _ _).mp ha ε hε).exists
    obtain ⟨v, hv⟩ := (isCorrespondence_iff.mp hS).2 z
    have hdist := abs_dist_sub_dist_lt_of_distortion_lt hv hmark hD
    have hvbound := mem_closedBall.mp v.property
    -- Compare the distortion bound and ball membership in the ambient metric.
    change |dist (v : X i) (x i) - dist z a| < ε at hdist
    dsimp [ε] at hdist
    linarith [(abs_lt.mp hdist).1]
  refine ⟨e, he, hbase, subset_antisymm ?_ hcover⟩
  rintro _ ⟨z, rfl⟩
  simpa only [hbase] using he.mapsTo_closedBall a r (hsource z)

end Transition

section Assembly

variable {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, IsGeodesicSpace (X n)]

private theorem exists_proper_markedGH_limit_of_compact_stages
    (x : ∀ n, X n) (Y : ℕ → Type u) [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    (y : ∀ i, Y i)
    (h : ∀ i : ℕ, MarkedGHConverges (fun n ↦
      (⟨x n, mem_closedBall_self (Nat.cast_nonneg i)⟩ : closedBall (x n) (i : ℝ))) atTop (y i)) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : ProperSpace Z) (z : Z),
      ∀ i : ℕ, MarkedGHConverges (fun n ↦
        (⟨x n, mem_closedBall_self (Nat.cast_nonneg i)⟩ : closedBall (x n) (i : ℝ))) atTop
        (⟨z, mem_closedBall_self (Nat.cast_nonneg i)⟩ : closedBall z (i : ℝ)) := by
  classical
  have hnext (i : ℕ) : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ i
  choose f hf hfy hball using fun i ↦ (h i).exists_isometry_range_closedBall
    (Nat.cast_nonneg i) (hnext i) (h (i + 1))
  let z := toInductiveLimit hf 0 (y 0)
  have hradi : Monotone (fun i : ℕ ↦ (i : ℝ)) := fun _ _ hij ↦ Nat.cast_le.mpr hij
  let : ProperSpace (InductiveLimit hf) :=
    properSpace_inductiveLimit y hfy hradi tendsto_natCast_atTop_atTop hball
  refine ⟨InductiveLimit hf, inferInstance, inferInstance, z, fun i ↦ ?_⟩
  have hri : range (toInductiveLimit hf i) = closedBall z (i : ℝ) :=
    range_toInductiveLimit_eq_closedBall y hfy hradi hball i
  let g (u : Y i) : closedBall z (i : ℝ) := ⟨toInductiveLimit hf i u, hri ▸ mem_range_self u⟩
  have hg : Isometry g := Isometry.of_dist_eq (toInductiveLimit_isometry hf i).dist_eq
  have hsurj : Function.Surjective g := by
    intro w
    have hw : (w : InductiveLimit hf) ∈ range (toInductiveLimit hf i) := by
      rw [hri]
      exact w.property
    obtain ⟨v, hv⟩ := hw
    exact ⟨v, Subtype.ext hv⟩
  let e : Y i ≃ᵢ closedBall z (i : ℝ) := ⟨Equiv.ofBijective g ⟨hg.injective, hsurj⟩, hg⟩
  have hyi : e (y i) = ⟨z, mem_closedBall_self (Nat.cast_nonneg i)⟩ :=
    Subtype.ext (toInductiveLimit_basepoint y hfy i)
  exact hyi ▸ (h i).isometryEquiv e

/-- If for each integer radius and accuracy the closed balls of a sequence of pointed proper
geodesic spaces have uniformly bounded finite covers, a single subsequence has marked
Gromov–Hausdorff limits on every integer-radius closed ball of one proper metric space. -/
theorem exists_subseq_markedGHConverges_closedBall_of_uniform_finite_cover [∀ n, ProperSpace (X n)]
    (x : ∀ n, X n) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (N : ℕ → ℕ → ℕ)
    (hcover : ∀ (i n j : ℕ), ∃ C : Finset (closedBall (x n) (i : ℝ)),
      C.card ≤ N i j ∧ univ ⊆ ⋃ z ∈ C, ball z (r j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y) (y : Y),
        ∀ i : ℕ, MarkedGHConverges (fun n ↦ (⟨x (φ n), mem_closedBall_self (Nat.cast_nonneg i)⟩ :
          closedBall (x (φ n)) (i : ℝ))) atTop
          (⟨y, mem_closedBall_self (Nat.cast_nonneg i)⟩ : closedBall y (i : ℝ)) := by
  let B (i n : ℕ) := closedBall (x n) (i : ℝ)
  let b (i n : ℕ) : B i n := ⟨x n, mem_closedBall_self (Nat.cast_nonneg i)⟩
  let (i n : ℕ) : CompactSpace (B i n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let (i n : ℕ) : Nonempty (B i n) := ⟨b i n⟩
  have ht (i : ℕ) : TotallyBounded (range fun n ↦ toGHSpace (B i n)) := by
    have hdiam (n : ℕ) : diam (univ : Set (B i n)) ≤ 2 * i := by
      apply diam_le_of_forall_dist_le (by positivity)
      intro u _ v _
      have huv := dist_triangle (u : X n) (x n) (v : X n)
      rw [dist_comm (x n)] at huv
      exact huv.trans (by linarith [mem_closedBall.mp u.property, mem_closedBall.mp v.property])
    have hcompact := isCompact_closure_range_toGHSpace_of_uniform_finite_cover
      (fun n ↦ ↥(B i n)) hr hdiam (hcover i)
    exact hcompact.totallyBounded.subset subset_closure
  obtain ⟨φ, hφ, p, c, hc⟩ := exists_common_subseq_markedGHConverges_of_totallyBounded b ht
  exact ⟨φ, hφ, exists_proper_markedGH_limit_of_compact_stages (fun n ↦ x (φ n))
    (fun i ↦ (p i).Rep) c hc⟩

end Assembly

end TauCeti
