/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import TauCeti.Topology.Sets.OuterInnerLimit
import Mathlib.Order.Filter.AtTopBot.Group

/-!
# Inner limits of subgroups

The Painlevé–Kuratowski inner limit of subgroups along any filter is
a closed subgroup. A family of conjugates along a one-parameter group
has an inner limit which the same group normalizes. Translation of the
parameter gives this result without continuity of the parameter map.
-/

public section

open Set Filter Topology

namespace Subgroup

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The closed subgroup of points whose every neighborhood meets the
subgroups eventually along `l`. -/
@[expose] def innerLimit (l : Filter ι) (H : ι → Subgroup G) : Subgroup G where
  carrier := TauCeti.innerLimit l fun i ↦ (H i : Set G)
  one_mem' := TauCeti.mem_innerLimit_of_tendsto
    (Eventually.of_forall fun i ↦ (H i).one_mem) tendsto_const_nhds
  mul_mem' := by
    intro x y hx hy
    rw [TauCeti.mem_innerLimit_iff] at hx hy ⊢
    intro U hU
    obtain ⟨A, hA, B, hB, h⟩ := mem_nhds_prod_iff.mp
      (continuous_mul.continuousAt.preimage_mem_nhds (x := (x, y)) hU)
    filter_upwards [hx A hA, hy B hB] with i hi hj
    obtain ⟨a, ha, ha'⟩ := hi
    obtain ⟨b, hb, hb'⟩ := hj
    exact ⟨a * b, (H i).mul_mem ha hb, h (show (a, b) ∈ A ×ˢ B from ⟨ha', hb'⟩)⟩
  inv_mem' := by
    intro x hx
    rw [TauCeti.mem_innerLimit_iff] at hx ⊢
    intro U hU
    filter_upwards [hx _ (continuous_inv.continuousAt.preimage_mem_nhds (x := x) hU)] with i hi
    obtain ⟨a, ha, ha'⟩ := hi
    exact ⟨a⁻¹, (H i).inv_mem ha, ha'⟩

@[simp] theorem coe_innerLimit (l : Filter ι) (H : ι → Subgroup G) :
    (innerLimit l H : Set G) = TauCeti.innerLimit l fun i ↦ (H i : Set G) :=
  rfl

theorem isClosed_innerLimit (l : Filter ι) (H : ι → Subgroup G) :
    IsClosed (innerLimit l H : Set G) :=
  TauCeti.isClosed_innerLimit _ _

variable {T : Type*} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
  {w : T → G}

/-- The image of an additive parameter group normalizes the inner limit of
its conjugates of any subgroup. -/
theorem mem_normalizer_innerLimit_map_conj (V : Subgroup G)
    (hm : ∀ a b, w (a + b) = w a * w b) (s : T) :
    w s ∈ normalizer (innerLimit atTop
      (fun t ↦ V.map (MulAut.conj (w t)).toMonoidHom) : Set G) := by
  let H (t : T) := V.map (MulAut.conj (w t)).toMonoidHom
  have hc (a : T) {x : G} (hx : x ∈ innerLimit atTop H) :
      w a * x * (w a)⁻¹ ∈ innerLimit atTop H := by
    rw [← SetLike.mem_coe, coe_innerLimit, TauCeti.mem_innerLimit_iff] at hx ⊢
    intro U hU
    have ht : Tendsto (fun t : T ↦ t + -a) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    have hf : Continuous (fun y ↦ w a * y * (w a)⁻¹) := by fun_prop
    filter_upwards [ht.eventually (hx _ (hf.continuousAt.preimage_mem_nhds (x := x) hU))]
      with t ht'
    obtain ⟨_, ⟨v, hv, rfl⟩, hv'⟩ := ht'
    refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
    change w a * (w (t + -a) * v * (w (t + -a))⁻¹) * (w a)⁻¹ ∈ U at hv'
    change w t * v * (w t)⁻¹ ∈ U
    have he : w a * w (t + -a) = w t := by rw [← hm, add_comm t, add_neg_cancel_left]
    rwa [← mul_assoc, ← mul_assoc, he, mul_assoc, ← mul_inv_rev, he] at hv'
  refine mem_normalizer_iff.mpr fun x ↦ ⟨hc s, fun h ↦ ?_⟩
  have h₀ : w 0 = 1 := mul_left_cancel
    (show w 0 * w 0 = w 0 * 1 by rw [← hm, add_zero, mul_one])
  have he : w (-s) = (w s)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← hm, neg_add_cancel, h₀])
  simpa only [he, inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using hc (-s) h

end Subgroup
