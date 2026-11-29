/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Grouping double series by their index gaps

An unconditionally convergent series on `ℕ × ℕ` can be summed by pairing each term with its
transpose. The new indices record the gap and the smaller index. A diagonal term is kept once.
-/

public section

open Filter Finset

namespace HasSum

/-- The ordered pairs with prescribed gap and smaller index. -/
private def gapFiber (e j : ℕ) : Finset (ℕ × ℕ) := {(j, j + e), (j + e, j)}

private theorem mem_gapFiber {v : ℕ × ℕ} {e j : ℕ} :
    v ∈ gapFiber e j ↔ (max v.1 v.2 - min v.1 v.2, min v.1 v.2) = (e, j) := by
  obtain ⟨i, k⟩ := v
  rcases le_total i k with hik | hki
  · simp only [gapFiber, mem_insert, mem_singleton, Prod.mk.injEq,
      max_eq_right hik, min_eq_left hik]
    omega
  · simp only [gapFiber, mem_insert, mem_singleton, Prod.mk.injEq,
      max_eq_left hki, min_eq_right hki]
    omega

/-- Regroup an unconditionally convergent double series by the gap `e` and smaller index `j`.
On the diagonal (`e = 0`) take `f (j,j)` once; elsewhere add the two orders of the pair. -/
theorem nat_pair_gap {A : Type*} [AddCommMonoid A] [TopologicalSpace A]
    {f : ℕ × ℕ → A} {a : A} (h : HasSum f a) :
    HasSum (fun (ej : ℕ × ℕ) ↦ if ej.1 = 0 then f (ej.2, ej.2)
      else f (ej.2, ej.2 + ej.1) + f (ej.2 + ej.1, ej.2)) a := by
  let fibers (s : Finset (ℕ × ℕ)) := s.biUnion fun ej ↦ gapFiber ej.1 ej.2
  have hfibers : Tendsto fibers atTop atTop := by
    refine tendsto_atTop.2 fun t ↦ ?_
    let gap (v : ℕ × ℕ) := (max v.1 v.2 - min v.1 v.2, min v.1 v.2)
    filter_upwards [eventually_ge_atTop (t.image gap)] with s hs v hv
    exact mem_biUnion.mpr ⟨gap v, hs (mem_image_of_mem _ hv), mem_gapFiber.mpr rfl⟩
  rw [HasSum, SummationFilter.unconditional_filter] at h ⊢
  refine (h.comp hfibers).congr fun s ↦ ?_
  simp only [Function.comp_apply, fibers]
  rw [sum_biUnion (fun x _ y _ hxy ↦ disjoint_left.mpr fun v hx hy ↦
    hxy ((mem_gapFiber.mp hx).symm.trans (mem_gapFiber.mp hy)))]
  refine sum_congr rfl fun ⟨e, j⟩ _ ↦ ?_
  by_cases he : e = 0
  · simp [gapFiber, he]
  · have hne : (j, j + e) ≠ (j + e, j) := by simpa using he
    simp [gapFiber, he, hne]

end HasSum
