/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Gluing sections on ordered intervals

Sections of a dependent family over a linear order with order-closed topology can be glued on
overlapping intervals while preserving a pointwise property that depends only on the section
near each point. On a compact real interval, uniqueness on overlaps and a uniform radius for
local solutions allow extension from any prescribed left endpoint value.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

section

variable {X : Type*} [LinearOrder X] [TopologicalSpace X] [OrderClosedTopology X]
  {F : X → Type*} {Q : ((t : X) → F t) → X → Prop}

/-- Paste two sections agreeing on `[m, t]`, keeping the left section on `[l, t]` and the
right section on `[m, r]`. A pointwise property preserved by eventual equality in `𝓝 u`
holds on the combined interval `[l, r]`. -/
theorem exists_section_Icc_of_eqOn_overlap
    (hcongr : ∀ ⦃U V u⦄, (∀ᶠ z in 𝓝 u, U z = V z) → Q U u → Q V u)
    {l m t r : X} (hmt : m < t)
    {U V : (u : X) → F u} (hU : ∀ u ∈ Icc l t, Q U u) (hV : ∀ u ∈ Icc m r, Q V u)
    (heq : ∀ u ∈ Icc m t, U u = V u) :
    ∃ W : (u : X) → F u, (∀ u ∈ Icc l t, W u = U u) ∧ (∀ u ∈ Icc m r, W u = V u) ∧
      ∀ u ∈ Icc l r, Q W u := by
  let W : (u : X) → F u := fun u ↦ if u ≤ t then U u else V u
  have hright : ∀ u ≥ m, W u = V u := by
    intro u hu
    by_cases hut : u ≤ t
    · simpa only [W, ite_eq_left hut] using heq u ⟨hu, hut⟩
    · exact ite_eq_right hut
  refine ⟨W, fun _ hu ↦ ite_eq_left hu.2, fun u hu ↦ hright u hu.1, fun u hu ↦ ?_⟩
  rcases lt_or_ge u t with hut | htu
  · exact hcongr (V := W) ((eventually_lt_nhds hut).mono fun _ hz ↦ (ite_eq_left hz.le).symm)
      (hU u ⟨hu.1, hut.le⟩)
  · exact hcongr ((eventually_gt_nhds (hmt.trans_le htu)).mono fun z hz ↦ (hright z hz.le).symm)
      (hV u ⟨hmt.le.trans htu, hu.2⟩)

end

variable {F : ℝ → Type*} {Q : ((t : ℝ) → F t) → ℝ → Prop}

/-- Local solutions defined for every initial value on intervals of uniform radius `ρ` extend
to `[a - ρ / 2, b]`. For this it suffices that the pointwise property is preserved by eventual
equality and that solutions on subintervals of `[a, b]` agree if they match at their right
endpoint. -/
theorem exists_section_Icc_of_uniform_local
    (hcongr : ∀ ⦃U V u⦄, (∀ᶠ z in 𝓝 u, U z = V z) → Q U u → Q V u)
    {a b ρ : ℝ} (hab : a ≤ b) (hρ : 0 < ρ)
    (huniq : ∀ ⦃l r U V⦄, Icc l r ⊆ Icc a b → l < r →
      (∀ z ∈ Icc l r, Q U z) → (∀ z ∈ Icc l r, Q V z) → U r = V r → ∀ z ∈ Icc l r, U z = V z)
    (hloc : ∀ t ∈ Icc a b, ∀ v : F t,
      ∃ V : (u : ℝ) → F u, V t = v ∧ ∀ u ∈ Icc (t - ρ) (t + ρ), Q V u)
    (v : F a) : ∃ V : (u : ℝ) → F u, V a = v ∧ ∀ u ∈ Icc (a - ρ / 2) b, Q V u := by
  rcases hab.eq_or_lt with rfl | hab'
  · obtain ⟨U, ha, hU⟩ := hloc a ⟨le_rfl, le_rfl⟩ v
    exact ⟨U, ha, fun u hu ↦ hU u ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
  have hstep (n : ℕ) : ∃ U : (u : ℝ) → F u, U a = v ∧
      ∀ u ∈ Icc (a - ρ / 2) (min (a + (↑n + 1) * (ρ / 2)) b), Q U u := by
    induction n with
    | zero =>
      obtain ⟨U, ha, hU⟩ := hloc a ⟨le_rfl, hab⟩ v
      refine ⟨U, ha, fun u hu ↦ hU u ⟨by linarith [hu.1], ?_⟩⟩
      have hu' := hu.2.trans (min_le_left _ _)
      simp only [Nat.cast_zero, zero_add, one_mul] at hu'
      linarith
    | succ n ih =>
      obtain ⟨U, ha, hU⟩ := ih
      let t := min (a + (↑n + 1) * (ρ / 2)) b
      have hat : a < t := lt_min (lt_add_of_pos_right _ (by positivity)) hab'
      have ht : t ∈ Icc a b := ⟨hat.le, min_le_right _ _⟩
      obtain ⟨V, hv, hV⟩ := hloc t ht (U t)
      let m := max a (t - ρ)
      have ham : a ≤ m := le_max_left _ _
      have hlm : a - ρ / 2 ≤ m := (by linarith : a - ρ / 2 ≤ a).trans ham
      have hmt : m < t := max_lt hat (sub_lt_self _ hρ)
      have htr : t ≤ t + ρ := le_add_of_nonneg_right hρ.le
      have hV' (u : ℝ) (hu : u ∈ Icc m (t + ρ)) : Q V u :=
        hV u ⟨(le_max_right _ _).trans hu.1, hu.2⟩
      have heq := huniq (l := m) (r := t) (fun u hu ↦ ⟨ham.trans hu.1,
        hu.2.trans ht.2⟩) hmt (fun u hu ↦ hU u ⟨hlm.trans hu.1, hu.2⟩)
        (fun u hu ↦ hV' u ⟨hu.1, hu.2.trans htr⟩) hv.symm
      obtain ⟨W, hWU, _, hW⟩ := exists_section_Icc_of_eqOn_overlap hcongr hmt hU hV' heq
      refine ⟨W, (hWU a ⟨by linarith, ht.1⟩).trans ha, fun u hu ↦ hW u ⟨hu.1, ?_⟩⟩
      have hupper : min (a + (↑(n + 1) + 1) * (ρ / 2)) b ≤ t + ρ / 2 := by
        dsimp only [t]
        rw [← min_add_add_right, Nat.cast_succ]
        exact min_le_min (le_of_eq (by ring)) (by linarith)
      linarith [hu.2]
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (ρ / 2))
  have hreach := (div_lt_iff₀ (half_pos hρ)).mp hn
  have hnext := mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ ↑n + 1 by linarith) (half_pos hρ).le
  have hn' : min (a + (↑n + 1) * (ρ / 2)) b = b := min_eq_right (by linarith [hreach, hnext])
  simpa only [hn'] using hstep n

end TauCeti
