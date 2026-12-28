/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.DirectedMetric.Geodesic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Fin.Tuple

/-!
# Concatenating directed geodesics

Under the reverse triangle inequality across a cut, inserting that cut can only decrease
a partition sum. This gives superadditivity of
directed path length and a gluing criterion without finiteness assumptions.
-/

public section

namespace TauCeti

variable {X : Type*} {e : X × ℝ → X × ℝ → EReal} {γ : ℝ → X} {s u t : ℝ}

/-- Carry the sum of the prefix already traversed in `a`. The bound `b` applies to
every completion of this prefix up to the cut. -/
private theorem le_partition_of_cut
    (h : ∀ r v, s ≤ r → r < u → u < v → v ≤ t →
      e (γ r, r) (γ u, u) + e (γ u, u) (γ v, v) ≤ e (γ r, r) (γ v, v))
    (hs : s < u) (ht : u < t) {a b : EReal}
    (hb : ∀ (m : ℕ) (σ : Fin (m + 2) → ℝ), StrictMono σ → σ 0 = s →
      σ (Fin.last (m + 1)) = u → b ≤ a +
        ∑ i : Fin (m + 1), e (γ (σ i.castSucc), σ i.castSucc) (γ (σ i.succ), σ i.succ))
    (n : ℕ) (τ : Fin (n + 2) → ℝ) (hm : StrictMono τ) (h₀ : τ 0 = s)
    (hn : τ (Fin.last (n + 1)) = t) :
    b + directedPathLength e γ u t ≤ a +
      ∑ i : Fin (n + 1), e (γ (τ i.castSucc), τ i.castSucc) (γ (τ i.succ), τ i.succ) := by
  induction n generalizing a s <;>
    have direct : b ≤ a + e (γ s, s) (γ u, u) := by
      simpa using hb 0 ![s, u] (strictMono_vecEmpty.vecCons hs) rfl rfl
  case zero =>
    have K := add_le_add direct (directedPathLength_le e γ ht)
    rw [add_assoc] at K
    have h₁ : τ 1 = t := by simpa using hn
    simpa [h₀, h₁] using
      K.trans (add_le_add_right (h s t le_rfl hs ht le_rfl) a)
  case succ n ih =>
    let σ : Fin (n + 2) → ℝ := fun i ↦ τ i.succ
    have hσt : σ (Fin.last (n + 1)) = t := by simpa only [σ, Fin.succ_last] using hn
    have hσ : StrictMono σ := hm.comp Fin.strictMono_succ
    have hl : s < σ 0 := h₀ ▸ hm (show (0 : Fin (n + 3)) < Fin.succ 0 by simp)
    rw [Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero, h₀, ← Fin.succ_castSucc]
    rcases lt_trichotomy (σ 0) u with hu | hu | hu
    · rw [← add_assoc]
      refine ih (fun r v hr ↦ h r v (hl.le.trans hr)) hu ?_ σ hσ rfl hσt
      intro m ρ hρ h₁ h₂
      have hc : StrictMono (Fin.cons s ρ : Fin (m + 3) → ℝ) :=
        Fin.strictMono_cons.mpr
          ⟨fun i ↦ hl.trans_le (h₁.ge.trans (hρ.monotone (Fin.zero_le i))), hρ⟩
      have H := hb (m + 1) _ hc (by simp) (by simpa using h₂)
      rw [Fin.sum_univ_succ, ← add_assoc] at H
      simpa [← Fin.succ_castSucc, h₁, σ] using H
    · rw [← add_assoc]
      refine add_le_add ?_ (directedPathLength_le_sum hσ hu hσt)
      rw [← hu] at direct
      exact direct
    · have hc : StrictMono (Fin.cons u σ : Fin (n + 3) → ℝ) :=
        Fin.strictMono_cons.mpr ⟨fun i ↦ hu.trans_le (hσ.monotone (Fin.zero_le i)), hσ⟩
      have H := directedPathLength_le_sum (e := e) (γ := γ) hc
        (s := u) (t := t) (by simp) (by simpa using hσt)
      rw [Fin.sum_univ_succ] at H
      simp only [← Fin.succ_castSucc, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ] at H
      apply (add_le_add direct H).trans
      rw [add_assoc, ← add_assoc (e _ _)]
      have hv : σ 0 ≤ t :=
        (hσ.monotone (Fin.le_last 0)).trans hσt.le
      exact add_le_add le_rfl (add_le_add (h s _ le_rfl hs hu hv) le_rfl)

/-- Directed length is superadditive at a cut. Only the reverse triangle inequalities
crossing that cut along the path are needed. -/
theorem directedPathLength_add_le
    (h : ∀ r v, s ≤ r → r < u → u < v → v ≤ t →
      e (γ r, r) (γ u, u) + e (γ u, u) (γ v, v) ≤ e (γ r, r) (γ v, v))
    (hs : s < u) (ht : u < t) :
    directedPathLength e γ s u + directedPathLength e γ u t ≤ directedPathLength e γ s t := by
  refine le_directedPathLength_iff.mpr fun n τ hm h₀ hn ↦ ?_
  simpa only [zero_add] using le_partition_of_cut h hs ht (a := 0)
    (b := directedPathLength e γ s u)
    (fun _ _ hσ h₁ h₂ ↦ by rw [zero_add]; exact directedPathLength_le_sum hσ h₁ h₂)
    n τ hm h₀ hn

/-- Under the reverse triangle inequalities across the cut, two geodesic pieces form
a geodesic when the join realizes the endpoint value. Lengths may be infinite. -/
theorem IsDirectedGeodesic.concat (hl : IsDirectedGeodesic e γ s u)
    (hr : IsDirectedGeodesic e γ u t)
    (h : ∀ r v, s ≤ r → r < u → u < v → v ≤ t →
      e (γ r, r) (γ u, u) + e (γ u, u) (γ v, v) ≤ e (γ r, r) (γ v, v))
    (hs : s ≤ u) (ht : u ≤ t)
    (he : e (γ s, s) (γ u, u) + e (γ u, u) (γ t, t) = e (γ s, s) (γ t, t)) :
    IsDirectedGeodesic e γ s t := by
  obtain hs | rfl := hs.lt_or_eq
  · obtain ht | rfl := ht.lt_or_eq
    · have H := directedPathLength_add_le h hs ht
      rw [isDirectedGeodesic_iff] at hl hr ⊢
      rw [hl, hr, he] at H
      exact le_antisymm (directedPathLength_le e γ (hs.trans ht)) H
    · exact hl
  · exact hr

/-- Glue separate geodesics meeting at a cut. The reverse triangle inequalities
across the cut and equality for the outer endpoints suffice. -/
theorem IsDirectedGeodesic.piecewise {δ : ℝ → X} (hl : IsDirectedGeodesic e γ s u)
    (hr : IsDirectedGeodesic e δ u t) (hs : s ≤ u) (ht : u ≤ t) (hu : γ u = δ u)
    (h : ∀ r v, s ≤ r → r < u → u < v → v ≤ t →
      e (γ r, r) (γ u, u) + e (γ u, u) (δ v, v) ≤ e (γ r, r) (δ v, v))
    (he : e (γ s, s) (γ u, u) + e (γ u, u) (δ t, t) = e (γ s, s) (δ t, t)) :
    IsDirectedGeodesic e (fun r ↦ if r ≤ u then γ r else δ r) s t := by
  let η := fun r ↦ if r ≤ u then γ r else δ r
  have left : Set.EqOn η γ (Set.Icc s u) := fun _ hr ↦ ite_eq_left hr.2
  have right : Set.EqOn η δ (Set.Icc u t) := by
    intro r hr
    obtain hru | rfl := hr.1.lt_or_eq
    · exact ite_eq_right hru.not_ge
    · exact (ite_eq_left le_rfl).trans hu
  refine ((isDirectedGeodesic_congr hs left).mpr hl).concat
    ((isDirectedGeodesic_congr ht right).mpr hr) ?_ hs ht ?_
  · intro r v hsr hru huv hvt
    rw [left ⟨hsr, hru.le⟩, left ⟨hs, le_rfl⟩, right ⟨huv.le, hvt⟩]
    exact h r v hsr hru huv hvt
  · rw [left ⟨le_rfl, hs⟩, left ⟨hs, le_rfl⟩, right ⟨ht, le_rfl⟩]
    exact he

end TauCeti
