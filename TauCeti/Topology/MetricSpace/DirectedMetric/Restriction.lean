/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.DirectedMetric.Geodesic
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Order.Fin.Basic

/-!
# Restrictions of directed geodesics

Under the reverse triangle inequality, a directed geodesic attains equality at every
interior cut (`IsDirectedGeodesic.add_eq`). If its endpoint value is finite, each cut
gives two geodesics (`IsDirectedGeodesic.split`), and the path remains geodesic on
every nondegenerate subinterval (`IsDirectedGeodesic.restrict`).

An infinite summand can mask a loss on a subinterval. See
`isDirectedGeodesic_timeCutoff_dirichletMetric_sq_and_not_isDirectedGeodesic` in
`TauCeti.Topology.MetricSpace.DirectedMetric.Cutoff`.
-/

public section

namespace TauCeti.IsDirectedGeodesic

variable {X : Type*} {e : X × ℝ → X × ℝ → EReal} {γ : ℝ → X} {s u v t : ℝ}

/-- A point on a directed geodesic realizes equality in the reverse triangle inequality. -/
theorem add_eq (hg : IsDirectedGeodesic e γ s t)
    (h : ∀ x y z, e x y + e y z ≤ e x z) (hs : s < u) (ht : u < t) :
    e (γ s, s) (γ u, u) + e (γ u, u) (γ t, t) = e (γ s, s) (γ t, t) := by
  have hm : StrictMono (![s, u, t] : Fin 3 → ℝ) :=
    (strictMono_vecEmpty.vecCons ht).vecCons hs
  simpa [Fin.sum_univ_two] using
    (isDirectedGeodesic_iff_forall_sum_eq h (hs.trans ht)).mp hg 1 ![s, u, t] hm rfl rfl

/-- Cutting a geodesic of finite endpoint value gives two geodesics. -/
theorem split (hg : IsDirectedGeodesic e γ s t)
    (h : ∀ x y z, e x y + e y z ≤ e x z)
    (hb : e (γ s, s) (γ t, t) ≠ ⊥) (ha : e (γ s, s) (γ t, t) ≠ ⊤)
    (hs : s < u) (ht : u < t) :
    IsDirectedGeodesic e γ s u ∧ IsDirectedGeodesic e γ u t := by
  have he := hg.add_eq h hs ht
  rw [← he] at hb ha
  obtain ⟨hl, hr⟩ := EReal.add_ne_bot_iff.mp hb
  obtain ⟨hl', hr'⟩ := (EReal.add_ne_top_iff_ne_top₂ hl hr).mp ha
  have hp := (isDirectedGeodesic_iff_forall_sum_eq h (hs.trans ht)).mp hg
  constructor
  · refine (isDirectedGeodesic_iff_forall_sum_eq h hs).mpr ?_
    intro n τ hm h₀ hn
    have hτ := Fin.strictMono_snoc hm (a := t) fun i ↦
      (hm.monotone (Fin.le_last i)).trans_lt (hn ▸ ht : τ (Fin.last _) < t)
    have H := hp (n + 1) _ hτ (by simpa using h₀) (by simp)
    rw [Fin.sum_univ_castSucc, ← he] at H
    have hc := EReal.addLECancellable_coe (e (γ u, u) (γ t, t)).toReal
    rw [EReal.coe_toReal hr' hr] at hc
    apply hc.inj_left.mp
    simpa only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last,
      hn] using H
  · refine (isDirectedGeodesic_iff_forall_sum_eq h ht).mpr ?_
    intro n τ hm h₀ hn
    have hτ : StrictMono (Fin.cons s τ : Fin (n + 3) → ℝ) :=
      Fin.strictMono_cons.mpr ⟨fun i ↦ hs.trans_le (h₀.ge.trans (hm.monotone (Fin.zero_le i))), hm⟩
    have H := hp (n + 1) _ hτ (by simp) (by simpa using hn)
    rw [Fin.sum_univ_succ, ← he] at H
    have hc := EReal.addLECancellable_coe (e (γ s, s) (γ u, u)).toReal
    rw [EReal.coe_toReal hl' hl] at hc
    apply hc.inj_right.mp
    simpa [← Fin.succ_castSucc, h₀] using H

/-- A directed geodesic with finite endpoint value remains geodesic on every
nondegenerate subinterval, including those sharing an endpoint. -/
theorem restrict (hg : IsDirectedGeodesic e γ s t)
    (h : ∀ x y z, e x y + e y z ≤ e x z)
    (hb : e (γ s, s) (γ t, t) ≠ ⊥) (ha : e (γ s, s) (γ t, t) ≠ ⊤)
    (hs : s ≤ u) (huv : u < v) (ht : v ≤ t) :
    IsDirectedGeodesic e γ u v := by
  rcases ht.eq_or_lt with rfl | hvt
  · rcases hs.eq_or_lt with rfl | hsu
    · exact hg
    exact (hg.split h hb ha hsu huv).2
  have hsv := hs.trans_lt huv
  have gl := (hg.split h hb ha hsv hvt).1
  rcases hs.eq_or_lt with rfl | hsu
  · exact gl
  rw [← hg.add_eq h hsv hvt] at hb ha
  obtain ⟨hl, hr⟩ := EReal.add_ne_bot_iff.mp hb
  exact (gl.split h hl ((EReal.add_ne_top_iff_ne_top₂ hl hr).mp ha).1 hsu huv).2

end TauCeti.IsDirectedGeodesic
