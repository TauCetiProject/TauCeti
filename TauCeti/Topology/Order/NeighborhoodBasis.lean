/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Neighborhood bases with optional order bounds

`nhds_basis_Ioo_imp` presents the interval basis of an order topology using endpoints
in the original order, by applying `nhds_basis_Ioo'` in the order with endpoints adjoined.
In a finite product, the boxes of such intervals form a basis of the neighborhoods of a point
(`nhds_basis_orderBox`), and `mem_closure_iff_forall_box_meets` uses it to characterize closure.
`Set.Finite.exists_ordConnected_mem_nhds` gives a point an order-connected neighbourhood that
avoids the other points of a finite set. `Filter.Eventually.exists_mem_Ioo_left` and
`Filter.Eventually.exists_mem_Ioo_right` find a point of a given interval with a property that
holds near one of its endpoints. `TauCeti.exists_mem_Ico_eventually_le_nhds` and
`TauCeti.exists_mem_Ioc_eventually_ge_nhds` bound a neighborhood of an endpoint of an interval by a
point of the interval, in an order which need not be dense.
-/

open Filter Set
open scoped Topology

/-- In an order topology every point has an order-connected neighbourhood that contains no other
point of a given finite set. -/
public theorem Set.Finite.exists_ordConnected_mem_nhds {R : Type*} [LinearOrder R]
    [TopologicalSpace R] [OrderTopology R] {F : Set R} (hF : F.Finite) (x : R) :
    ∃ N ∈ 𝓝 x, N.OrdConnected ∧ N ∩ F ⊆ {x} := by
  have hFx : (F \ {x})ᶜ ∈ 𝓝 x := hF.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨b, c, -, hN, hNF⟩ := exists_Icc_mem_subset_of_mem_nhds hFx
  exact ⟨_, hN, ordConnected_Icc, fun y hy => by_contra fun h => hNF hy.1 ⟨hy.2, h⟩⟩

/-- In a dense order, a property that holds near `x` on the left holds at a point of `(a, x)`, for
every `a < x`. -/
public theorem Filter.Eventually.exists_mem_Ioo_left {R : Type*} [LinearOrder R] [DenselyOrdered R]
    [TopologicalSpace R] [OrderTopology R] {p : R → Prop} {a x : R} (h : ∀ᶠ y in 𝓝[<] x, p y)
    (hax : a < x) : ∃ y ∈ Ioo a x, p y :=
  haveI := nhdsLT_neBot_of_exists_lt ⟨a, hax⟩
  (Filter.Eventually.and (Ioo_mem_nhdsLT hax) h).exists

/-- In a dense order, a property that holds near `x` on the right holds at a point of `(x, b)`, for
every `b > x`. -/
public theorem Filter.Eventually.exists_mem_Ioo_right {R : Type*} [LinearOrder R] [DenselyOrdered R]
    [TopologicalSpace R] [OrderTopology R] {p : R → Prop} {x b : R} (h : ∀ᶠ y in 𝓝[>] x, p y)
    (hxb : x < b) : ∃ y ∈ Ioo x b, p y :=
  haveI := nhdsGT_neBot_of_exists_gt ⟨b, hxb⟩
  (Filter.Eventually.and (Ioo_mem_nhdsGT hxb) h).exists

namespace TauCeti

/-- If `a < c`, some point of `[a, c)` is an upper bound of a neighborhood of `a`. The point is `a`
itself if `a ⋖ c`. -/
public theorem exists_mem_Ico_eventually_le_nhds {R : Type*} [LinearOrder R] [TopologicalSpace R]
    [ClosedIciTopology R] {a c : R} (hac : a < c) : ∃ d ∈ Ico a c, ∀ᶠ x in 𝓝 a, x ≤ d := by
  by_cases h : a ⋖ c
  · exact ⟨a, left_mem_Ico.2 hac, (eventually_lt_nhds hac).mono fun _ ↦ h.le_of_lt⟩
  · obtain ⟨d, had, hdc⟩ := (not_covBy_iff hac).1 h
    exact ⟨d, ⟨had.le, hdc⟩, eventually_le_nhds had⟩

/-- If `c < b`, some point of `(c, b]` is a lower bound of a neighborhood of `b`. The point is `b`
itself if `c ⋖ b`. -/
public theorem exists_mem_Ioc_eventually_ge_nhds {R : Type*} [LinearOrder R] [TopologicalSpace R]
    [ClosedIicTopology R] {b c : R} (hcb : c < b) : ∃ d ∈ Ioc c b, ∀ᶠ x in 𝓝 b, d ≤ x := by
  obtain ⟨d, ⟨hbd, hdc⟩, hd⟩ := exists_mem_Ico_eventually_le_nhds (R := Rᵒᵈ) hcb.dual
  exact ⟨d.ofDual, ⟨hdc, hbd⟩, hd⟩

/-- If a property holds in a neighborhood of `t`, it holds at some `s` whose upper interval
`Ici s` is a neighborhood of `t`. -/
public theorem exists_mem_Ici_nhds_of_eventually {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] {p : α → Prop} {t : α} (h : ∀ᶠ s in 𝓝 t, p s) :
    ∃ s, p s ∧ Ici s ∈ 𝓝 t := by
  by_cases hbot : 𝓝[<] t = ⊥
  · exact ⟨t, mem_of_mem_nhds h, by simpa [← nhdsLT_sup_nhdsGE, hbot] using self_mem_nhdsWithin⟩
  · let : NeBot (𝓝[<] t) := Filter.neBot_iff.mpr hbot
    obtain ⟨s, hst, hs⟩ := h.exists_lt; exact ⟨s, hs, Ici_mem_nhds hst⟩

/-- If a property holds in a neighborhood of `t`, it holds at some `s` whose lower interval
`Iic s` is a neighborhood of `t`. -/
public theorem exists_mem_Iic_nhds_of_eventually {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] {p : α → Prop} {t : α} (h : ∀ᶠ s in 𝓝 t, p s) :
    ∃ s, p s ∧ Iic s ∈ 𝓝 t := by
  have h' : ∀ᶠ s : αᵒᵈ in 𝓝 (OrderDual.toDual t), p (OrderDual.ofDual s) :=
    (continuous_ofDual.tendsto (OrderDual.toDual t)).eventually h
  obtain ⟨s, hs, hsI⟩ := exists_mem_Ici_nhds_of_eventually (t := OrderDual.toDual t) h'
  refine ⟨OrderDual.ofDual s, hs, ?_⟩
  have hpre : OrderDual.toDual ⁻¹' Ici s ∈ 𝓝 t := (continuous_toDual.tendsto t).eventually hsI
  rw [Set.Iic_ofDual]; exact hpre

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
    refine ⟨(a, b), trivial, ?_⟩
    intro y hy
    simp only [Function.comp_apply, Set.mem_preimage, Set.mem_Ioo]
    exact ⟨ha y hy.1, hb y hy.2⟩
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
    rw [Set.ofPred_and]
    exact inter_mem hlo hhi

/-- The box around `x` that uses only the bounds in `p` strictly below or above `x`
on their specified side. -/
public def orderBox {ι R : Type*} [LT R] (x : ι → R) (p : ι → R × R) : Set (ι → R) :=
  {y | ∀ i, ((p i).1 < x i → (p i).1 < y i) ∧ (x i < (p i).2 → y i < (p i).2)}

/-- Membership in `orderBox` tests the active lower and upper bounds in each coordinate. -/
@[simp] public theorem mem_orderBox {ι R : Type*} [LT R] {x y : ι → R} {p : ι → R × R} :
    y ∈ orderBox x p ↔
      ∀ i, ((p i).1 < x i → (p i).1 < y i) ∧ (x i < (p i).2 → y i < (p i).2) := Iff.rfl

/-- In a finite product of order topologies, the boxes with optional bounds around a point form a
neighborhood basis. -/
public theorem nhds_basis_orderBox {ι R : Type*} [Finite ι] [LinearOrder R]
    [TopologicalSpace R] [OrderTopology R] (x : ι → R) :
    (𝓝 x).HasBasis (fun _ : ι → R × R => True) (orderBox x) := by
  have hb := Filter.HasBasis.iInf_of_finite fun i : ι =>
    (nhds_basis_Ioo_imp (x i)).comap (fun y : ι → R => y i)
  rw [← Filter.pi, ← nhds_pi] at hb
  convert hb using 1
  · simp
  · ext p y
    simp

/-- In a finite product of order topologies, a point belongs to the closure of `s`
exactly when every optional-bound box around it meets `s`.
This is not tagged `@[simp]`: it expands closure membership into quantification over boxes. -/
public theorem mem_closure_iff_forall_box_meets {ι R : Type*} [Finite ι] [LinearOrder R]
    [TopologicalSpace R] [OrderTopology R] {s : Set (ι → R)} {x : ι → R} :
    x ∈ closure s ↔ ∀ p : ι → R × R, ∃ y ∈ s, y ∈ orderBox x p := by
  simp only [mem_closure_iff_nhds_basis (nhds_basis_orderBox x), forall_const]

end TauCeti
