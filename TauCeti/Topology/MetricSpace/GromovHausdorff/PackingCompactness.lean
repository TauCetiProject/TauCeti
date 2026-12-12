/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Topology.MetricSpace.GromovHausdorff.Basic

/-!
# Gromov–Hausdorff compactness from covering bounds

Uniform covering bounds at every positive scale and a uniform diameter bound give total
boundedness in Gromov–Hausdorff space and compact closure for the classes of a family of
compact nonempty metric spaces.

At a fixed radius, compact closed balls with uniform covering bounds have compact closure
in Gromov–Hausdorff space. At countably many such radii, a single subsequence converges
at every radius.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §5.3.1, Theorem 5.28.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Filter Metric Set
open scoped NNReal Topology

namespace TauCeti.GromovHausdorff

open _root_.GromovHausdorff

/-- Uniform bounds on internal covering numbers at every positive scale give total boundedness
in Gromov–Hausdorff space when diameters are uniformly bounded. -/
theorem totallyBounded_of_uniform_coveringNumber {s : Set GHSpace} {D : ℝ}
    (hdiam : ∀ p ∈ s, diam (univ : Set p.Rep) ≤ D)
    (hcov : ∀ r : ℝ≥0, 0 < r → ∃ N : ℕ, ∀ p ∈ s, coveringNumber r (univ : Set p.Rep) ≤ N) :
    TotallyBounded s := by
  let r : ℕ → ℝ≥0 := fun n ↦ 1 / ((n : ℝ≥0) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hlim : Tendsto (fun n ↦ 2 * (r n : ℝ)) atTop (𝓝 0) := by
    simpa [r] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  choose N hN using fun n ↦ hcov (r n) (hr n)
  refine _root_.GromovHausdorff.totallyBounded (K := N) hlim hdiam fun p hp n ↦ ?_
  have hfin : coveringNumber (r n) (univ : Set p.Rep) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hN n p hp)
  obtain ⟨C, _, _, hC, hcard⟩ := exists_set_encard_eq_coveringNumber hfin
  refine ⟨C, Cardinal.toENat_le_natCast.mp ?_, ?_⟩
  · simpa only [Set.toENat_cardinalMk] using hcard.trans_le (hN n p hp)
  · intro x hx
    obtain ⟨z, hz, hdist⟩ := mem_iUnion₂.mp (hC.subset_iUnion_closedBall hx)
    exact mem_iUnion₂.mpr ⟨z, hz, (mem_closedBall.mp hdist).trans_lt
      (by linarith [NNReal.coe_pos.mpr (hr n)])⟩

/-- Uniform covering and diameter bounds on a family of compact nonempty carriers give a compact
closure of their Gromov–Hausdorff classes. -/
theorem isCompact_closure_range_toGHSpace_of_uniform_coveringNumber
    {ι : Type*} (X : ι → Type*) [∀ i, MetricSpace (X i)]
    [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)] {D : ℝ}
    (hdiam : ∀ i, diam (univ : Set (X i)) ≤ D)
    (hcov : ∀ r : ℝ≥0, 0 < r → ∃ N : ℕ, ∀ i, coveringNumber r (univ : Set (X i)) ≤ N) :
    IsCompact (closure (range (fun i ↦ toGHSpace (X i)))) := by
  classical
  let e (i : ι) := (nonempty_isometryEquiv_toGHSpace_rep (X i)).some
  refine (totallyBounded_of_uniform_coveringNumber (D := D) ?_ ?_).closure.isCompact_of_isClosed
    isClosed_closure
  · rintro _ ⟨i, rfl⟩
    rw [← (e i).surjective.range_eq, (e i).isometry.diam_range]
    exact hdiam i
  · intro r hr
    obtain ⟨N, hN⟩ := hcov r hr
    refine ⟨N, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (coveringNumber_toGHSpace_rep (X i) r).le.trans (hN i)

/-- At a fixed radius, a family of compact closed balls has compact closure in
Gromov–Hausdorff space if the covering numbers are uniformly bounded at every positive scale. -/
theorem isCompact_closure_range_closedBall_toGHSpace_of_uniform_coveringNumber
    {ι : Type*} (X : ι → Type*) [∀ i, MetricSpace (X i)]
    (p : ∀ i, X i) {R : ℝ} (hR : 0 ≤ R)
    (hcompact : ∀ i, IsCompact (closedBall (p i) R))
    (hcov : ∀ r : ℝ≥0, 0 < r → ∃ N : ℕ, ∀ i,
      coveringNumber r (univ : Set (closedBall (p i) R)) ≤ N) :
    let _ : ∀ i, Nonempty (closedBall (p i) R) := fun i ↦ ⟨⟨p i, mem_closedBall_self hR⟩⟩
    let _ : ∀ i, CompactSpace (closedBall (p i) R) :=
      fun i ↦ isCompact_iff_compactSpace.mp (hcompact i)
    IsCompact (closure (range (fun i ↦ toGHSpace (closedBall (p i) R)))) := by
  intro _ _
  have hdiam (i : ι) : diam (univ : Set (closedBall (p i) R)) ≤ 2 * R := by
    rw [← isometry_subtypeVal.diam_range, Subtype.range_coe]
    exact diam_closedBall hR
  exact isCompact_closure_range_toGHSpace_of_uniform_coveringNumber
    (fun i ↦ closedBall (p i) R) hdiam hcov

/-- If the closed balls at each radius in a countable family are compact and their covering
numbers are uniformly bounded at every positive scale, then a single subsequence converges
in Gromov–Hausdorff space at every radius in the family. -/
theorem exists_subseq_tendsto_closedBall_toGHSpace_of_uniform_coveringNumber
    {ι : Type*} [Countable ι]
    (X : ℕ → Type*) [∀ i, MetricSpace (X i)]
    (p : ∀ i, X i) (R : ι → ℝ) (hR : ∀ j, 0 ≤ R j)
    (hcompact : ∀ i j, IsCompact (closedBall (p i) (R j)))
    (hcov : ∀ j, ∀ r : ℝ≥0, 0 < r → ∃ N : ℕ, ∀ i,
      coveringNumber r (univ : Set (closedBall (p i) (R j))) ≤ N) :
    let _ : ∀ i j, Nonempty (closedBall (p i) (R j)) :=
      fun i j ↦ ⟨⟨p i, mem_closedBall_self (hR j)⟩⟩
    let _ : ∀ i j, CompactSpace (closedBall (p i) (R j)) :=
      fun i j ↦ isCompact_iff_compactSpace.mp (hcompact i j)
    ∃ q : ι → GHSpace, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ j, Tendsto (fun i ↦ toGHSpace (closedBall (p (φ i)) (R j))) atTop (𝓝 (q j)) := by
  intro _ _
  let B (i : ℕ) (j : ι) : GHSpace := toGHSpace (closedBall (p i) (R j))
  let K (j : ι) := closure (range (fun i ↦ B i j))
  have hK (j : ι) : IsCompact (K j) :=
    isCompact_closure_range_closedBall_toGHSpace_of_uniform_coveringNumber
      X p (hR j) (fun i ↦ hcompact i j) (hcov j)
  have hprod := isCompact_pi_infinite hK
  obtain ⟨q, _, φ, hφ, hlim⟩ := hprod.tendsto_subseq (x := B)
    (fun i j ↦ subset_closure (mem_range_self i))
  exact ⟨q, φ, hφ, tendsto_pi_nhds.mp hlim⟩

end TauCeti.GromovHausdorff
