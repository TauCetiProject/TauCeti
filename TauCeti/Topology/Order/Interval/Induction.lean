/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UnitInterval

/-!
# Induction over short intervals

Let `Q c d` be a property of real intervals `[c, d]`, `c < d`, which passes from two consecutive
intervals to their union. If `Q` holds for all sufficiently short subintervals of `[u, v]`, where
the admissible length may depend on the place, then it holds for `[u, v]`, `u < v`
(`TauCeti.induction_of_short_intervals`): by compactness `[u, v]` is subdivided into finitely many
short intervals, and these are joined one after the other. This is how local solutions of an
equation along a path are glued to a solution along the whole path.

`TauCeti.interval_induction` is an induction principle for intervals of a complete linear order,
for properties which also hold for degenerate intervals.

## Main results

* `TauCeti.induction_of_short_intervals`: a property of intervals which holds locally and passes to
  unions of consecutive intervals holds for `[u, v]`, `u < v`.
-/

public section

open Set
open scoped Topology

namespace TauCeti

/-- **Induction over short intervals.** Let `u < v`, and let `Q` be a property of intervals which
passes from two consecutive nondegenerate intervals to their union. If every point of `[u, v]` has a
neighbourhood within `[u, v]` such that `Q` holds for the nondegenerate subintervals of `[u, v]`
contained in it, then `Q` holds for `[u, v]`. -/
theorem induction_of_short_intervals {Q : ℝ → ℝ → Prop} {u v : ℝ} (huv : u < v)
    (join : ∀ r s t, r < s → s < t → Q r s → Q s t → Q r t)
    (short : ∀ t ∈ Icc u v, ∃ U ∈ 𝓝[Icc u v] t, ∀ c d, c < d → Icc c d ⊆ Icc u v → Icc c d ⊆ U →
      Q c d) : Q u v := by
  choose! U hU hshort using short
  -- Subdivide `[u, v]` into intervals contained in one of these neighbourhoods.
  obtain ⟨s, hs0, hmono, ⟨m, hm⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc huv.le
    (c := fun i : Icc u v ↦ interior (Subtype.val ⁻¹' U i)) (fun _ ↦ isOpen_interior)
    fun x _ ↦ mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2
      (preimage_coe_mem_nhds_subtype.2 (hU x x.property))⟩
  -- Join them. The reflexive closure allows repeated points of the subdivision.
  let R (r t : ℝ) : Prop := r < t ∧ Q r t
  have : IsTrans ℝ R := ⟨fun r s t h h' ↦ ⟨h.1.trans h'.1, join r s t h.1 h'.1 h.2 h'.2⟩⟩
  have key (n : ℕ) : Relation.ReflGen R (s n) (s (n + 1)) := by
    rcases (hmono n.le_succ).eq_or_lt with h | h
    · rw [← h]
    · obtain ⟨i, hi⟩ := hsub n
      have hi' := image_subset_iff.2 (hi.trans interior_subset)
      rw [image_subtypeVal_Icc] at hi'
      exact .single ⟨h, hshort i i.property _ _ h
        (Icc_subset_Icc (s n).property.1 (s (n + 1)).property.2) hi'⟩
  have h := Nat.rel_of_forall_rel_succ_of_le (Relation.ReflGen R) (f := fun n ↦ (s n : ℝ)) key
    (Nat.zero_le m)
  rw [hs0, hm m le_rfl] at h
  exact ((Relation.reflGen_iff R u v).1 h).elim (fun h ↦ absurd h huv.ne') And.right

end TauCeti
