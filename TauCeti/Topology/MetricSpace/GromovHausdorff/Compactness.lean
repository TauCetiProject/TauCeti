/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.MetricSpace.GromovHausdorff

/-!
# Gromov–Hausdorff compactness of a family with finite covers

When compact nonempty metric spaces have uniformly bounded diameter and the same finite
covering bounds at a sequence of radii tending to zero, their Gromov–Hausdorff classes
have compact closure.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 5.28.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Filter Metric Set
open scoped Topology

namespace TauCeti

open GromovHausdorff

/-- The Gromov–Hausdorff classes of a family of compact nonempty metric spaces have compact
closure if their diameters are uniformly bounded and they admit a uniform finite cover
at each radius of a sequence tending to zero. The covers are given on the original carriers. -/
theorem isCompact_closure_range_toGHSpace_of_uniform_finite_cover
    {ι : Type*} (X : ι → Type*) [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, Nonempty (X i)] {D : ℝ} {r : ℕ → ℝ} {N : ℕ → ℕ}
    (hr : Tendsto r atTop (𝓝 0)) (hdiam : ∀ i, diam (univ : Set (X i)) ≤ D)
    (hcover : ∀ i n, ∃ C : Finset (X i),
      C.card ≤ N n ∧ univ ⊆ ⋃ z ∈ C, ball z (r n)) :
    IsCompact (closure (range fun i ↦ toGHSpace (X i))) := by
  classical
  let e (i : ι) : X i ≃ᵢ (toGHSpace (X i)).Rep :=
    (toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp (GHSpace.toGHSpace_rep _).symm).some
  refine (totallyBounded (C := D) (K := N) hr ?_ ?_).closure.isCompact_of_isClosed isClosed_closure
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

end TauCeti
