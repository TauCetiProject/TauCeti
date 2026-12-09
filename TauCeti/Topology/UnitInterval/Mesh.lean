/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Topology.UnitInterval

/-!
# Interval meshes with prescribed and forbidden times

A uniform mesh of the unit interval can avoid countably many forbidden times. Refining a
finite mesh by prescribed times then keeps each new interval inside an original interval.
This allows subdivisions subordinate to a cover to include the breakpoints of a piecewise
affine path and avoid its wall crossings.

Adapted from `Mei/Topology/UnitInterval.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

open Set

namespace Set.Countable

/-- Choose an arbitrarily small uniform mesh whose clamped vertices miss a
countable exceptional set. The endpoints must already avoid that set. -/
theorem exists_pos_addNSMul_notMem {S : Set ℝ} (hS : S.Countable)
    (h0 : 0 ∉ S) (h1 : 1 ∉ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioo (0 : ℝ) ε, ∀ n : ℕ,
      (Icc.addNSMul (zero_le_one : (0 : ℝ) ≤ 1) δ n : ℝ) ∉ S := by
  let B := ⋃ n : ℕ, (fun s : ℝ => s / n) '' S
  have hB : B.Countable := countable_iUnion fun n => hS.image (fun s => s / n)
  obtain ⟨δ, hδ, hδB⟩ := (hB.dense_compl ℝ).inter_open_nonempty
    (Ioo (0 : ℝ) ε) isOpen_Ioo (nonempty_Ioo.mpr hε)
  refine ⟨δ, hδ, fun n hn => ?_⟩
  have he : (Icc.addNSMul (zero_le_one : (0 : ℝ) ≤ 1) δ n : ℝ) =
      min 1 ((n : ℝ) * δ) := by
    simp [Icc.coe_addNSMul zero_le_one hδ.1.le, nsmul_eq_mul]
  rw [he] at hn
  by_cases htop : 1 ≤ (n : ℝ) * δ
  · exact h1 (by simpa only [min_eq_left htop] using hn)
  · have hn0 : n ≠ 0 := by
      rintro rfl
      exact h0 (by simpa using hn)
    apply hδB
    refine mem_iUnion.mpr ⟨n, ?_⟩
    refine ⟨(n : ℝ) * δ, by simpa only [min_eq_right (le_of_not_ge htop)] using hn, ?_⟩
    exact mul_div_cancel_left₀ δ (Nat.cast_ne_zero.mpr hn0)

end Set.Countable

namespace unitInterval

/-- A mesh of the unit interval starting at `0` and eventually equal to `1` can be refined to
a monotone mesh passing through finitely many prescribed times. Every vertex of the refinement
is an original vertex or a prescribed time. Every cell of the refinement lies between two
consecutive original vertices, so for a monotone original mesh it lies in an original cell. -/
theorem exists_monotone_refinement (t : ℕ → I) (ht0 : t 0 = 0) {m : ℕ}
    (htail : ∀ n, m ≤ n → t n = 1) (T : Finset I) :
    ∃ (m' : ℕ) (t' : ℕ → I), t' 0 = 0 ∧ Monotone t' ∧ (∀ n, m' ≤ n → t' n = 1) ∧
      (∀ n, (∃ a, t' n = t a) ∨ t' n ∈ T) ∧ (∀ τ ∈ T, ∃ a, t' a = τ) ∧
      ∀ a, ∃ c, t c ≤ t' a ∧ t' (a + 1) ≤ t (c + 1) := by
  classical
  let A : Finset I := (Finset.range (m + 1)).image t ∪ T
  have hmemA (a : ℕ) : t a ∈ A := by
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨min a m, by simp, ?_⟩)
    rcases le_total a m with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, htail a h, htail m le_rfl]
  have hk : 0 < A.card := Finset.card_pos.mpr ⟨_, hmemA 0⟩
  let g := A.orderEmbOfFin rfl
  -- Enumerate the ordered union of vertices and clip the index at its final element.
  let t' (n : ℕ) : I := g ⟨min n (A.card - 1), by omega⟩
  have ht'_eq (j : Fin A.card) : t' j = g j := by
    have hj : j.val ≤ A.card - 1 := by omega
    simp [t', min_eq_left hj]
  have hfirst : t' 0 = 0 := by
    have hz : t' 0 = g ⟨0, hk⟩ := ht'_eq ⟨0, hk⟩
    rw [hz, A.orderEmbOfFin_zero rfl hk]
    exact le_antisymm (ht0 ▸ A.min'_le _ (hmemA 0)) (nonneg _)
  have hlast (n : ℕ) (hn : A.card - 1 ≤ n) : t' n = 1 := by
    simp only [t', g, min_eq_right hn, A.orderEmbOfFin_last rfl hk]
    exact le_antisymm (le_one _) (htail m le_rfl ▸ A.le_max' _ (hmemA m))
  have hnext (a : ℕ) {x : I} (hx : x ∈ A) (hax : t' a < x) : t' (a + 1) ≤ x := by
    obtain ⟨j, rfl⟩ : x ∈ Set.range g := by rwa [A.range_orderEmbOfFin rfl]
    have hj : min a (A.card - 1) < j.val := g.lt_iff_lt.mp hax
    exact g.monotone (Fin.mk_le_mk.mpr (by omega))
  refine ⟨A.card - 1, t', hfirst, fun a b hab => g.monotone (Fin.mk_le_mk.mpr (by omega)),
    hlast, fun n => Finset.mem_union.mp (A.orderEmbOfFin_mem rfl _) |>.imp
      (fun h => (Finset.mem_image.mp h).imp fun _ h => h.2.symm) id, fun τ hτ => ?_, fun a => ?_⟩
  · obtain ⟨j, hj⟩ : τ ∈ Set.range g := by
      rw [A.range_orderEmbOfFin rfl]
      exact Finset.mem_union_right _ hτ
    exact ⟨j.val, (ht'_eq j).trans hj⟩
  · -- The last original vertex below the new one bounds its cell on the left.
    let c := Nat.findGreatest (fun c => t c ≤ t' a) m
    have hc : t c ≤ t' a :=
      Nat.findGreatest_spec (P := fun c => t c ≤ t' a) (Nat.zero_le m) (ht0 ▸ nonneg _)
    refine ⟨c, hc, ?_⟩
    by_cases hcm : c < m
    · exact hnext a (hmemA (c + 1)) (not_le.mp
        (Nat.findGreatest_is_greatest (Nat.lt_succ_self c) (by omega)))
    · rw [htail (c + 1) (by omega)]
      exact le_one _

end unitInterval
