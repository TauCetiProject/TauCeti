/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.WithTop

/-!
# Neighborhood bases with optional order bounds

`nhds_basis_Ioo_imp` presents the interval basis of an order topology using endpoints
in the original order, by applying `nhds_basis_Ioo'` in the order with endpoints adjoined.
-/

open Filter Set
open scoped Topology

/-- In an order topology, intervals with optional lower and upper bounds form a neighborhood
basis. A bound that does not strictly bound the center on the specified side is ignored. -/
public theorem nhds_basis_Ioo_imp {R : Type*} [LinearOrder R] [TopologicalSpace R]
    [OrderTopology R] (x : R) :
    (𝓝 x).HasBasis (fun _ : R × R => True)
      (fun p => {y | (p.1 < x → p.1 < y) ∧ (x < p.2 → y < p.2)}) := by
  let e : R → WithBot (WithTop R) := fun y => ↑(↑y : WithTop R)
  have he : Topology.IsEmbedding e := WithBot.isEmbedding_coe.comp WithTop.isEmbedding_coe
  have hb := he.isInducing.basis_nhds
    (nhds_basis_Ioo' (a := e x) ⟨⊥, by simp [e]⟩
      ⟨↑(⊤ : WithTop R), WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)⟩)
  refine hb.to_hasBasis' ?_ ?_
  · rintro ⟨l, u⟩ ⟨hl, hu⟩
    have lower : ∃ a : R, ∀ y, (a < x → a < y) → l < e y := by
      induction l using WithBot.recBotCoe with
      | bot => exact ⟨x, by simp [e]⟩
      | coe l =>
        induction l using WithTop.recTopCoe with
        | top => simp [e] at hl
        | coe a =>
          exact ⟨a, fun y hy => by simpa [e] using hy (by simpa [e] using hl)⟩
    have upper : ∃ b : R, ∀ y, (x < b → y < b) → e y < u := by
      induction u using WithBot.recBotCoe with
      | bot => simp at hu
      | coe u =>
        induction u using WithTop.recTopCoe with
        | top => exact ⟨x, fun y _ => WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)⟩
        | coe b =>
          exact ⟨b, fun y hy => by simpa [e] using hy (by simpa [e] using hu)⟩
    obtain ⟨a, ha⟩ := lower
    obtain ⟨b, hb⟩ := upper
    exact ⟨(a, b), trivial, fun y hy => ⟨ha y hy.1, hb y hy.2⟩⟩
  · rintro ⟨a, b⟩ -
    have hlo : {y | a < x → a < y} ∈ 𝓝 x := by
      by_cases h : a < x
      · simp only [h, true_implies]
        exact Ioi_mem_nhds h
      · simp only [h, false_implies, ofPred_true, univ_mem]
    have hhi : {y | x < b → y < b} ∈ 𝓝 x := by
      by_cases h : x < b
      · simp only [h, true_implies]
        exact Iio_mem_nhds h
      · simp only [h, false_implies, ofPred_true, univ_mem]
    exact inter_mem hlo hhi
