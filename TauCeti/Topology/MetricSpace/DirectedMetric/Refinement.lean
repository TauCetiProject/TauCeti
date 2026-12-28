/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.DirectedMetric.Geodesic
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Algebra.Order.BigOperators.Fin

/-!
# Refining directed path partitions

Under the reverse triangle inequality, retaining all old nodes and adding new ones
decreases the partition sum weakly. Along any family of partitions eventually
containing each time, the sums therefore converge to the directed path length.
This includes infinite lengths and requires no continuity of the path.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {X : Type*} {e : X × ℝ → X × ℝ → EReal}

private theorem sum_block_le (h : ∀ x y z, e x y + e y z ≤ e x z)
    (p : ℕ → X × ℝ) {a b : ℕ} (hab : a < b) :
    ∑ i ∈ Finset.Ico a b, e (p i) (p (i + 1)) ≤ e (p a) (p b) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hab).ne'
  have hb : a + n + 1 = b := by
    rw [Nat.add_assoc, ← Nat.succ_eq_add_one, ← hn, Nat.add_sub_of_le hab.le]
  rw [Finset.sum_Ico_eq_sum_range, hn, Finset.sum_range]
  simpa only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last, Nat.add_zero,
    ← Nat.add_assoc, hb] using
    Fin.sum_le_of_reverse_triangle h (fun i : Fin (n + 2) ↦ p (a + i.val))

private theorem sum_blocks_le (h : ∀ x y z, e x y + e y z ≤ e x z)
    (p : ℕ → X × ℝ) {n : ℕ} {φ : Fin (n + 2) → ℕ} (hm : StrictMono φ) :
    ∑ i ∈ Finset.Ico (φ 0) (φ (Fin.last (n + 1))), e (p i) (p (i + 1)) ≤
      ∑ j : Fin (n + 1), e (p (φ j.castSucc)) (p (φ j.succ)) := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_one]
    exact sum_block_le h p (hm (by decide))
  | succ n ih =>
    have h₁ : φ 0 < φ (Fin.succ 0) := hm (Fin.succ_pos _)
    rw [Fin.sum_univ_succ, ← Finset.sum_Ico_consecutive _ h₁.le (hm.monotone (Fin.le_last _))]
    exact add_le_add (sum_block_le h p h₁) (ih (hm.comp Fin.strictMono_succ))

/-- The sum along a finer partition is bounded by the sum along a coarser one
with the same endpoints. Only the reverse triangle inequality is required. -/
theorem directedPathSum_le_of_range_subset (h : ∀ x y z, e x y + e y z ≤ e x z)
    (γ : ℝ → X) {m n : ℕ} {σ : Fin (m + 2) → ℝ} {τ : Fin (n + 2) → ℝ}
    (hσ : StrictMono σ) (hτ : StrictMono τ) (h₀ : σ 0 = τ 0)
    (hl : σ (Fin.last (m + 1)) = τ (Fin.last (n + 1))) (hr : range τ ⊆ range σ) :
    ∑ i : Fin (m + 1), e (γ (σ i.castSucc), σ i.castSucc) (γ (σ i.succ), σ i.succ) ≤
      ∑ j : Fin (n + 1), e (γ (τ j.castSucc), τ j.castSucc) (γ (τ j.succ), τ j.succ) := by
  choose φ hφ using fun j ↦ (show ∃ i, σ i = τ j from hr (mem_range_self j))
  have hm : StrictMono φ := fun i j hij ↦ hσ.lt_iff_lt.mp (by rw [hφ, hφ]; exact hτ hij)
  let p (i : ℕ) := (γ (σ (Fin.ofNat (m + 2) i)), σ (Fin.ofNat (m + 2) i))
  have hp (i : Fin (m + 2)) : p i.val = (γ (σ i), σ i) := by simp [p]
  have H := sum_blocks_le h p (Fin.val_strictMono.comp hm)
  simp only [Function.comp_apply, hσ.injective ((hφ 0).trans h₀.symm),
    hσ.injective ((hφ _).trans hl.symm), Fin.val_zero, Fin.val_last,
    Nat.Ico_zero_eq_range, hp, hφ] at H
  rw [← Fin.sum_univ_eq_sum_range] at H
  refine le_trans (le_of_eq ?_) H
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact congrArg₂ e (hp i.castSucc).symm (hp i.succ).symm

/-- Partition sums converge to the directed path length if every time in the
interval eventually belongs to the partition. The partitions need not be nested. -/
theorem tendsto_sum_directedPathLength (h : ∀ x y z, e x y + e y z ≤ e x z)
    (γ : ℝ → X) {s t : ℝ} {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    {σ : (i : ι) → Fin (n i + 2) → ℝ} (hm : ∀ᶠ i in l, StrictMono (σ i))
    (hs : ∀ᶠ i in l, σ i 0 = s) (ht : ∀ᶠ i in l, σ i (Fin.last (n i + 1)) = t)
    (hr : ∀ r ∈ Icc s t, ∀ᶠ i in l, r ∈ range (σ i)) :
    Tendsto (fun i ↦ ∑ j : Fin (n i + 1),
      e (γ (σ i j.castSucc), σ i j.castSucc) (γ (σ i j.succ), σ i j.succ))
      l (𝓝 (directedPathLength e γ s t)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [hm, hs, ht] with i hi h₀ hl
    exact ha.trans_le (directedPathLength_le_sum hi h₀ hl)
  intro b hb
  have H := mt le_directedPathLength_iff.mpr (not_le.mpr hb)
  push Not at H
  obtain ⟨m, τ, hτ, h₀, hl, hlt⟩ := H
  have hall : ∀ᶠ i in l, ∀ j, τ j ∈ range (σ i) :=
    eventually_all.mpr fun j ↦ hr _ ⟨h₀.ge.trans (hτ.monotone (Fin.zero_le j)),
      (hτ.monotone (Fin.le_last j)).trans hl.le⟩
  filter_upwards [hall, hm, hs, ht] with i hi hmi hsi hti
  exact (directedPathSum_le_of_range_subset h γ hmi hτ (hsi.trans h₀.symm)
    (hti.trans hl.symm) (range_subset_iff.mpr hi)).trans_lt hlt

end TauCeti
