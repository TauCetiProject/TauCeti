/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import TauCeti.ModelTheory.SetTheory.Function
public import TauCeti.SetTheory.ZFC.Ordinal

/-!
# Cofinal set functions

A function with values in a von Neumann ordinal is cofinal when every member of that ordinal is
included in some value of the function. More generally one can ask for cofinality in any set of
sets ordered by inclusion. This file connects this condition on graphs of set functions to
Mathlib's order-theoretic cofinality. In particular, for infinite initial ordinals it relates
regularity relative to a class of sets to the absence of cofinal graphs in that class.
-/

public section

universe u

open Cardinal Ordinal

namespace ZFSet

variable {x y f : ZFSet.{u}}

/-- A set function is cofinal when every element of its target is included in one of its values.
For an ordinal target this says that the range is cofinal in the ordinal. -/
@[mk_iff]
structure IsCofinalFunc (x y f : ZFSet.{u}) : Prop where
  /-- The set is a graph of a function from the source to the target. -/
  isFunc : IsFunc x y f
  /-- Every element of the target is bounded above by a value of the function. -/
  cofinal : ∀ a ∈ y, ∃ b ∈ x, ∃ c ∈ y, a ⊆ c ∧ pair b c ∈ f

/-- A cofinal set function bounds the cofinality of its target by the cardinality of its
source. -/
theorem IsCofinalFunc.cof_le (hf : IsCofinalFunc x y f) : Order.cof y ≤ #x := by
  obtain ⟨g, hg⟩ := hf.isFunc.exists_fun
  refine (Order.cof_le (s := Set.range g) ?_).trans Cardinal.mk_range_le
  intro a
  obtain ⟨b, hb, c, _, hac, hbc⟩ := hf.cofinal a.val a.prop
  have he := hf.isFunc.eq_of_pair_mem (hg ⟨b, hb⟩) hbc
  have hle : a.val ⊆ (g ⟨b, hb⟩).val := by rwa [he]
  exact ⟨g ⟨b, hb⟩, Set.mem_range_self _, hle⟩

/-- A set whose cardinality is the cofinality of the target is the domain of a cofinal set
function into that target. -/
theorem exists_isCofinalFunc_of_mk_eq_cof (h : #x = Order.cof y) :
    ∃ f, IsCofinalFunc x y f := by
  classical
  obtain ⟨s, hs, hs'⟩ := Order.exists_cof_eq y
  obtain ⟨e⟩ := Cardinal.eq.1 (h.trans hs'.symm)
  let g (a : ZFSet.{u}) : ZFSet.{u} := if ha : a ∈ x then (e ⟨a, ha⟩).val.val else ∅
  let _ : Definable₁ g := Classical.allZFSetDefinable _
  have hg (a : x) : g a.val = (e a).val.val := by simp [g, a.prop]
  refine ⟨map g x, (map_isFunc.2 fun a ha ↦ ?_), fun a ha ↦ ?_⟩
  · rw [hg ⟨a, ha⟩]
    exact (e ⟨a, ha⟩).val.prop
  · obtain ⟨c, hc, hac⟩ := hs ⟨a, ha⟩
    let b := e.symm ⟨c, hc⟩
    have hgb : g b.val = c.val := by rw [hg, Equiv.apply_symm_apply]
    exact ⟨b.val, b.prop, c.val, c.prop, hac,
      mem_map.2 ⟨b.val, b.prop, congrArg (pair b.val) hgb⟩⟩

end ZFSet

namespace Ordinal

/-- The order on the members of a von Neumann ordinal has the cofinality of that ordinal. -/
@[simp]
theorem cof_toZFSet (o : Ordinal.{u}) : Order.cof o.toZFSet = Cardinal.lift.{u + 1} o.cof := by
  rw [← o.iioToZFSetOrderIso.cof_congr, cof_Iio, lift_cof]

end Ordinal

namespace ZFSet

/-- A cofinal set function into a von Neumann ordinal bounds its cofinality by the cardinality
of the source. -/
theorem IsCofinalFunc.cof_le_card {x f : ZFSet.{u}} {o : Ordinal.{u}}
    (hf : IsCofinalFunc x o.toZFSet f) : o.cof ≤ card x := by
  simpa only [cof_toZFSet, cardinalMk_coe_sort, Cardinal.lift_le] using hf.cof_le

/-- There is a cofinal set function from the initial ordinal of the cofinality of an ordinal into
that ordinal. -/
theorem exists_isCofinalFunc_cof (o : Ordinal.{u}) :
    ∃ f, IsCofinalFunc o.cof.ord.toZFSet o.toZFSet f :=
  exists_isCofinalFunc_of_mk_eq_cof (by simp [cardinalMk_coe_sort])

end ZFSet
