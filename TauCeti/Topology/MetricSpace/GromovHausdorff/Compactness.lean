/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.MetricSpace.GromovHausdorff
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Topology.MetricSpace.GromovHausdorff.Diameter

/-!
# Gromov–Hausdorff compactness of a family with finite covers

When compact nonempty metric spaces have uniformly bounded diameter and the same finite
covering bounds at a sequence of radii tending to zero, their Gromov–Hausdorff classes
form a totally bounded set, which has compact closure. Conversely, if the classes form a totally
bounded set, then the diameters are uniformly bounded and, at every positive radius, the spaces are
covered by a uniformly bounded number of balls.

## Main results

* `TauCeti.totallyBounded_range_toGHSpace_of_uniform_finite_cover`: the criterion for total
  boundedness.
* `TauCeti.isCompact_closure_range_toGHSpace_of_uniform_finite_cover`: the compactness criterion.
* `TauCeti.totallyBounded_range_toGHSpace_iff`: the conditions on diameters and covers characterize
  total boundedness.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 5.28.
* G. Miermont, *Tessellations of random maps of arbitrary genus*, Ann. Sci. Éc. Norm. Supér. 42
  (2009), 725–781; read in arXiv:0712.3688v2, Proposition 5 (ii), p. 39, for the characterization,
  stated there for relatively compact sets.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Filter Metric Set
open scoped Topology

namespace TauCeti

open GromovHausdorff

/-- The Gromov–Hausdorff classes of a family of compact nonempty metric spaces form a totally
bounded set if their diameters are uniformly bounded and they admit a uniform finite cover
at each radius of a sequence tending to zero. The covers are given on the original carriers. -/
theorem totallyBounded_range_toGHSpace_of_uniform_finite_cover
    {ι : Type*} (X : ι → Type*) [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, Nonempty (X i)] {D : ℝ} {r : ℕ → ℝ} {N : ℕ → ℕ}
    (hr : Tendsto r atTop (𝓝 0)) (hdiam : ∀ i, diam (univ : Set (X i)) ≤ D)
    (hcover : ∀ i n, ∃ C : Finset (X i),
      C.card ≤ N n ∧ univ ⊆ ⋃ z ∈ C, ball z (r n)) :
    TotallyBounded (range fun i ↦ toGHSpace (X i)) := by
  classical
  let e (i : ι) : X i ≃ᵢ (toGHSpace (X i)).Rep :=
    (toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp (GHSpace.toGHSpace_rep _).symm).some
  refine totallyBounded (C := D) (K := N) hr ?_ ?_
  · rintro _ ⟨i, rfl⟩
    rw [← (e i).diam_univ]
    exact hdiam i
  · rintro _ ⟨i, rfl⟩ n
    obtain ⟨C, hC, hcov⟩ := hcover i n
    refine ⟨↑(C.map (e i).toEquiv.toEmbedding), ?_, ?_⟩
    · rw [Finset.coe_sort_coe, Cardinal.mk_coe_finset, Finset.card_map]
      exact_mod_cast hC
    · intro x _
      obtain ⟨z, hz, hdist⟩ := mem_iUnion₂.mp (hcov (mem_univ ((e i).symm x)))
      refine mem_iUnion₂.mpr ⟨e i z, Finset.mem_map.mpr ⟨z, hz, rfl⟩, ?_⟩
      rw [mem_ball, ← (e i).symm.dist_eq, (e i).symm_apply_apply]
      exact hdist

/-- The Gromov–Hausdorff classes of a family of compact nonempty metric spaces have compact
closure if their diameters are uniformly bounded and they admit a uniform finite cover
at each radius of a sequence tending to zero. The covers are given on the original carriers. -/
theorem isCompact_closure_range_toGHSpace_of_uniform_finite_cover
    {ι : Type*} (X : ι → Type*) [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, Nonempty (X i)] {D : ℝ} {r : ℕ → ℝ} {N : ℕ → ℕ}
    (hr : Tendsto r atTop (𝓝 0)) (hdiam : ∀ i, diam (univ : Set (X i)) ≤ D)
    (hcover : ∀ i n, ∃ C : Finset (X i),
      C.card ≤ N n ∧ univ ⊆ ⋃ z ∈ C, ball z (r n)) :
    IsCompact (closure (range fun i ↦ toGHSpace (X i))) :=
  (totallyBounded_range_toGHSpace_of_uniform_finite_cover X hr hdiam
    hcover).closure.isCompact_of_isClosed isClosed_closure

/-- The spaces of a family whose Gromov–Hausdorff classes form a totally bounded set are covered,
at every positive radius, by a uniformly bounded number of balls. -/
private theorem exists_forall_finite_cover_of_totallyBounded_range_toGHSpace
    {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, Nonempty (X i)] (h : TotallyBounded (range fun i ↦ toGHSpace (X i))) {r : ℝ}
    (hr : 0 < r) :
    ∃ N : ℕ, ∀ i, ∃ s : Finset (X i), s.card ≤ N ∧ univ ⊆ ⋃ x ∈ s, ball x r := by
  classical
  have hr5 : 0 < r / 5 := by positivity
  obtain ⟨F, hF, hcov⟩ := totallyBounded_range_iff.1 h (r / 5) hr5
  choose s _ hs hsc using fun i ↦ finite_cover_balls_of_compact (isCompact_univ (X := X i)) hr5
  refine ⟨hF.toFinset.sup fun j ↦ (hs j).toFinset.card, fun i ↦ ?_⟩
  obtain ⟨j, hj, hij⟩ := hcov i
  rw [dist_comm, ← ghDist] at hij
  -- An approximate isometry from `X j` carries a finite net of `X j` to one of `X i`.
  obtain ⟨f, hf, hfd⟩ := exists_approximation_of_ghDist_lt hij
  refine ⟨(hs j).toFinset.image f, Finset.card_image_le.trans
    (Finset.le_sup (f := fun j ↦ (hs j).toFinset.card) (hF.mem_toFinset.2 hj)), fun y _ ↦ ?_⟩
  obtain ⟨x, hx⟩ := hfd y
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hsc j (mem_univ x))
  refine mem_iUnion₂.2 ⟨f z, Finset.mem_image_of_mem f ((hs j).mem_toFinset.2 hz), ?_⟩
  rw [mem_ball] at hxz ⊢
  linarith [dist_triangle_left y (f z) (f x), (abs_lt.1 (hf x z)).2]

/-- **Total boundedness in the Gromov–Hausdorff space.** The classes of a family of compact nonempty
metric spaces form a totally bounded set exactly when the diameters are uniformly bounded and, for
every `r > 0`, the spaces are covered by a uniformly bounded number of balls of radius `r`. -/
theorem totallyBounded_range_toGHSpace_iff {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)] :
    TotallyBounded (range fun i ↦ toGHSpace (X i)) ↔
      (∃ C : ℝ, ∀ i, diam (univ : Set (X i)) ≤ C) ∧
        ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ i, ∃ s : Finset (X i),
          s.card ≤ N ∧ univ ⊆ ⋃ x ∈ s, ball x r := by
  refine ⟨fun h ↦ ⟨?_, fun r ↦ exists_forall_finite_cover_of_totallyBounded_range_toGHSpace h⟩, ?_⟩
  · -- The diameter is twice the distance to a point.
    obtain ⟨R, hR⟩ := h.isBounded.subset_closedBall (toGHSpace Unit)
    refine ⟨2 * R, fun i ↦ ?_⟩
    have hi := mem_closedBall.1 (hR (mem_range_self i))
    rw [← ghDist, ghDist_eq_diam_div_two_of_subsingleton] at hi
    linarith
  · rintro ⟨⟨C, hC⟩, hN⟩
    choose N hN using fun n : ℕ ↦ hN (1 / (n + 1)) Nat.one_div_pos_of_nat
    exact totallyBounded_range_toGHSpace_of_uniform_finite_cover X
      tendsto_one_div_add_atTop_nhds_zero_nat hC fun i n ↦ hN n i

end TauCeti
