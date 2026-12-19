/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.MetricSpace.Gluing
public import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Data.Nat.Recursion

/-!
# Metric inductive limits

Suppose a sequence of pointed metric spaces has isometric transitions that identify each stage
with a closed ball in the next stage. If the radii are nondecreasing, each stage identifies
with the same closed ball about the common basepoint in the metric inductive limit. If the
stages are compact and the radii tend to infinity, the inductive limit is proper and complete.

A compatible family of maps descends uniquely from the inductive limit into any sort. If the
stage maps are isometries, so is the induced map. When the stage images exhaust the target,
this gives the unique isometric equivalence that agrees with the given embeddings.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Section 5.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Filter Set

namespace Metric

variable {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {f : ∀ n, X n → X (n + 1)}
variable (I : ∀ n, Isometry (f n))

/-- Every point of the metric inductive limit has a representative in some stage. -/
theorem exists_toInductiveLimit_eq (z : InductiveLimit I) :
    ∃ (n : ℕ) (x : X n), toInductiveLimit I n x = z := by
  refine Quotient.inductionOn z ?_
  rintro ⟨n, x⟩
  -- The stage map sends a point to the quotient class of the corresponding sigma pair.
  exact ⟨n, x, rfl⟩

/-- Every point of the inductive limit lies in the image of a stage. -/
theorem iUnion_range_toInductiveLimit_eq_univ :
    (⋃ n, range (toInductiveLimit I n)) = univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨n, x, rfl⟩ := exists_toInductiveLimit_eq I z
  exact mem_iUnion.2 ⟨n, mem_range_self x⟩

/-- A stage point and its image in the next stage represent the same limit point. -/
@[simp] theorem toInductiveLimit_apply_succ (n : ℕ) (x : X n) :
    toInductiveLimit I (n + 1) (f n x) = toInductiveLimit I n x :=
  congrFun (toInductiveLimit_commute I n) x

/-- Stage images in the metric inductive limit are nested. -/
theorem monotone_range_toInductiveLimit :
    Monotone (fun n ↦ range (toInductiveLimit I n)) := by
  apply monotone_nat_of_le_succ
  rintro n _ ⟨x, rfl⟩
  exact ⟨f n x, toInductiveLimit_apply_succ I n x⟩

/-- Maps out of the metric inductive limit agree if they agree on every stage. -/
theorem inductiveLimit_hom_ext {Z : Sort*} {u v : InductiveLimit I → Z}
    (h : ∀ n x, u (toInductiveLimit I n x) = v (toInductiveLimit I n x)) : u = v := by
  funext z
  obtain ⟨n, x, rfl⟩ := exists_toInductiveLimit_eq I z
  exact h n x

/-- The distance between stage images is the pseudometric distance between their
representatives in the disjoint union of stages. -/
theorem dist_toInductiveLimit {n k : ℕ} (x : X n) (y : X k) :
    dist (toInductiveLimit I n x) (toInductiveLimit I k y) =
      inductiveLimitDist f ⟨n, x⟩ ⟨k, y⟩ := by
  -- The separation quotient inherits its distance from `inductivePremetric I`.
  rfl

/-- The distance of two stage representatives is computed after passing to any common stage. -/
theorem dist_toInductiveLimit_eq_dist_leRecOn {n k : ℕ} (x : X n) (y : X k)
    (m : ℕ) (hn : n ≤ m) (hk : k ≤ m) :
    dist (toInductiveLimit I n x) (toInductiveLimit I k y) =
      dist (Nat.leRecOn hn (f _) x : X m) (Nat.leRecOn hk (f _) y : X m) := by
  rw [dist_toInductiveLimit, inductiveLimitDist_eq_dist I ⟨n, x⟩ ⟨k, y⟩ m hn hk]

variable {I}

/-- Every compatible stage basepoint maps to the point represented by the first basepoint. -/
theorem toInductiveLimit_basepoint (p : ∀ n, X n) (hp : ∀ n, f n (p n) = p (n + 1))
    (n : ℕ) : toInductiveLimit I n (p n) = toInductiveLimit I 0 (p 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← hp n]
    exact (toInductiveLimit_apply_succ I n (p n)).trans ih

/-- The distance from a stage point to the inductive-limit basepoint equals its distance to
the basepoint `p n` in its own stage. -/
theorem dist_toInductiveLimit_basepoint
    (p : ∀ n, X n) (hp : ∀ n, f n (p n) = p (n + 1)) (n : ℕ) (x : X n) :
    dist (toInductiveLimit I n x) (toInductiveLimit I 0 (p 0)) = dist x (p n) := by
  rw [← toInductiveLimit_basepoint (I := I) p hp n, (toInductiveLimit_isometry I n).dist_eq]

variable (p : ∀ n, X n) (hp : ∀ n, f n (p n) = p (n + 1)) {r : ℕ → ℝ}

include hp

/-- A point of a later stage lying within an earlier radius is represented in that earlier stage. -/
private theorem toInductiveLimit_mem_range_of_le_of_dist_le (hr : Monotone r)
    (hball : ∀ n, range (f n) = closedBall (p (n + 1)) (r n))
    {n m : ℕ} (hnm : n ≤ m) :
    ∀ (x : X m), dist x (p m) ≤ r n → toInductiveLimit I m x ∈ range (toInductiveLimit I n) := by
  induction m, hnm using Nat.le_induction with
  | base => exact fun x _ ↦ mem_range_self x
  | succ m hnm ih =>
    intro x hx
    have hx' : x ∈ range (f m) := by
      rw [hball m, mem_closedBall]
      exact hx.trans (hr hnm)
    obtain ⟨y, rfl⟩ := hx'
    rw [← hp m, (I m).dist_eq] at hx
    simpa only [toInductiveLimit_apply_succ] using ih y hx

/-- Each stage image is the corresponding closed ball in the metric inductive limit. -/
theorem range_toInductiveLimit_eq_closedBall (hr : Monotone r)
    (hball : ∀ n, range (f n) = closedBall (p (n + 1)) (r n)) (n : ℕ) :
    range (toInductiveLimit I n) = closedBall (toInductiveLimit I 0 (p 0)) (r n) := by
  apply subset_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [mem_closedBall, dist_toInductiveLimit_basepoint p hp]
    have hx : f n x ∈ closedBall (p (n + 1)) (r n) := hball n ▸ mem_range_self x
    simpa only [mem_closedBall, ← hp n, (I n).dist_eq] using hx
  · intro x hx
    obtain ⟨m, y, rfl⟩ := exists_toInductiveLimit_eq I x
    rcases le_total m n with hmn | hnm
    · exact monotone_range_toInductiveLimit I hmn (mem_range_self y)
    rw [mem_closedBall, dist_toInductiveLimit_basepoint p hp] at hx
    exact toInductiveLimit_mem_range_of_le_of_dist_le p hp hr hball hnm y hx

/-- Compact stages that are the closed balls of an unbounded increasing sequence of radii
make the metric inductive limit proper. -/
theorem properSpace_inductiveLimit [∀ n, CompactSpace (X n)] (hr : Monotone r)
    (hrTop : Tendsto r atTop atTop)
    (hball : ∀ n, range (f n) = closedBall (p (n + 1)) (r n)) :
    ProperSpace (InductiveLimit I) := by
  refine ProperSpace.of_seq_closedBall (x := toInductiveLimit I 0 (p 0)) hrTop
    (.of_forall fun n ↦ ?_)
  rw [← range_toInductiveLimit_eq_closedBall p hp hr hball n]
  exact isCompact_range (toInductiveLimit_isometry I n).continuous

omit hp

section Lift

variable (I)
variable {Y : Sort*} (g : ∀ n, X n → Y)
variable (hcomp : ∀ n x, g (n + 1) (f n x) = g n x)

/-- A compatible family of maps out of the stages descends to the metric inductive limit. -/
def inductiveLimitLift : InductiveLimit I → Y := by
  letI := inductivePremetric I
  refine Quotient.lift (fun x : Σ n, X n ↦ g x.1 x.2) ?_
  intro x y hxy
  let m := max x.1 y.1
  have hx : x.1 ≤ m := le_max_left _ _
  have hy : y.1 ≤ m := le_max_right _ _
  have hdist : dist x y = 0 := Metric.inseparable_iff.mp hxy
  -- The distance field of `inductivePremetric I` is definitionally `inductiveLimitDist f`.
  have hcommon : inductiveLimitDist f x y = 0 := hdist
  rw [inductiveLimitDist_eq_dist I x y m hx hy] at hcommon
  have hstage := dist_eq_zero.mp hcommon
  simpa only [Nat.apply_leRecOn_eq g hcomp] using congrArg (g m) hstage

/-- The induced map restricts to the given map on each stage. -/
@[simp]
theorem inductiveLimitLift_toInductiveLimit (n : ℕ) (x : X n) :
    inductiveLimitLift I g hcomp (toInductiveLimit I n x) = g n x := by
  rfl

/-- The induced map is the unique map agreeing with the given maps on each stage. -/
theorem inductiveLimitLift_unique (u : InductiveLimit I → Y)
    (hu : ∀ n x, u (toInductiveLimit I n x) = g n x) :
    u = inductiveLimitLift I g hcomp :=
  inductiveLimit_hom_ext I fun n x ↦
    (hu n x).trans (inductiveLimitLift_toInductiveLimit I g hcomp n x).symm

end Lift

section SurjectiveLift

variable (I)
variable {Y : Type*} (g : ∀ n, X n → Y)
variable (hcomp : ∀ n x, g (n + 1) (f n x) = g n x)

/-- The induced map is surjective whenever the stage images exhaust the target. -/
theorem inductiveLimitLift_surjective (hcover : (⋃ n, range (g n)) = univ) :
    Function.Surjective (inductiveLimitLift I g hcomp) := by
  intro y
  have hy : y ∈ ⋃ n, range (g n) := by rw [hcover]; exact mem_univ y
  obtain ⟨n, x, rfl⟩ := mem_iUnion.1 hy
  exact ⟨toInductiveLimit I n x, inductiveLimitLift_toInductiveLimit I g hcomp n x⟩

end SurjectiveLift

section MetricLift

variable (I)
variable {Y : Type*} [PseudoMetricSpace Y] (g : ∀ n, X n → Y)
variable (hg : ∀ n, Isometry (g n)) (hcomp : ∀ n x, g (n + 1) (f n x) = g n x)

include I hg hcomp

/-- A compatible family of isometries preserves the distance computed in a common stage. -/
private theorem dist_stage_apply_eq (x y : Σ n, X n) :
    dist (g x.1 x.2) (g y.1 y.2) = inductiveLimitDist f x y := by
  let m := max x.1 y.1
  have hx : x.1 ≤ m := le_max_left _ _
  have hy : y.1 ≤ m := le_max_right _ _
  rw [inductiveLimitDist_eq_dist I x y m hx hy, ← (hg m).dist_eq,
    Nat.apply_leRecOn_eq g hcomp, Nat.apply_leRecOn_eq g hcomp]

/-- The induced map out of the metric inductive limit is an isometry. -/
theorem inductiveLimitLift_isometry : Isometry (inductiveLimitLift I g hcomp) := by
  apply Isometry.of_dist_eq
  intro a b
  obtain ⟨n, x, rfl⟩ := exists_toInductiveLimit_eq I a
  obtain ⟨m, y, rfl⟩ := exists_toInductiveLimit_eq I b
  rw [inductiveLimitLift_toInductiveLimit, inductiveLimitLift_toInductiveLimit,
    dist_toInductiveLimit]
  exact dist_stage_apply_eq I g hg hcomp ⟨n, x⟩ ⟨m, y⟩

/-- An exhausting isometric realization of the stages is canonically equivalent to
their metric inductive limit. -/
noncomputable def inductiveLimitIsometryEquiv (hcover : (⋃ n, range (g n)) = univ) :
    InductiveLimit I ≃ᵢ Y where
  toEquiv := Equiv.ofBijective (inductiveLimitLift I g hcomp)
    ⟨(inductiveLimitLift_isometry I g hg hcomp).injective,
      inductiveLimitLift_surjective I g hcomp hcover⟩
  isometry_toFun := inductiveLimitLift_isometry I g hg hcomp

/-- The forward map of the isometric equivalence is the induced map. -/
@[simp]
theorem coe_inductiveLimitIsometryEquiv (hcover : (⋃ n, range (g n)) = univ) :
    ⇑(inductiveLimitIsometryEquiv I g hg hcomp hcover) =
      inductiveLimitLift I g hcomp := by
  unfold inductiveLimitIsometryEquiv
  rfl

/-- The isometric equivalence respects the stage maps, in particular the basepoint
given by the first stage. -/
theorem inductiveLimitIsometryEquiv_toInductiveLimit (hcover : (⋃ n, range (g n)) = univ)
    (n : ℕ) (x : X n) :
    inductiveLimitIsometryEquiv I g hg hcomp hcover (toInductiveLimit I n x) = g n x := by
  rw [coe_inductiveLimitIsometryEquiv, inductiveLimitLift_toInductiveLimit]

/-- The inverse sends a point of a stage image to its class in the inductive limit. -/
@[simp]
theorem inductiveLimitIsometryEquiv_symm_apply (hcover : (⋃ n, range (g n)) = univ)
    (n : ℕ) (x : X n) :
    (inductiveLimitIsometryEquiv I g hg hcomp hcover).symm (g n x) =
      toInductiveLimit I n x := by
  rw [← inductiveLimitIsometryEquiv_toInductiveLimit I g hg hcomp hcover n x,
    IsometryEquiv.symm_apply_apply]

/-- The induced isometric equivalence is determined by its values on the stages. -/
theorem inductiveLimitIsometryEquiv_unique (hcover : (⋃ n, range (g n)) = univ)
    (e : InductiveLimit I ≃ᵢ Y) (he : ∀ n x, e (toInductiveLimit I n x) = g n x) :
    e = inductiveLimitIsometryEquiv I g hg hcomp hcover := by
  apply IsometryEquiv.ext
  exact congrFun ((inductiveLimitLift_unique I g hcomp e he).trans
    (coe_inductiveLimitIsometryEquiv I g hg hcomp hcover).symm)

end MetricLift

end Metric
