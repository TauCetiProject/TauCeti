/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Ordinal.Basic

/-!
# Canonical well-orders of ordinals

For ordinals `o₁ ≤ o₂`, every ordinal below `o₁` is below `o₂`, which gives an order embedding
`o₁.ToType ↪o o₂.ToType` of the canonical well-orders. We also characterize when `α.ToType` is in
bijection with a type `V` in an arbitrary universe: precisely when `α` lies between the initial
ordinal of `#V` and that of `Order.succ #V`. Finally, the ordinal represented by an element of
`o.ToType` is the order type of the elements below it.

## Main definitions

* `TauCeti.toTypeOrderEmbeddingOfLE`: the order embedding `o₁.ToType ↪o o₂.ToType` for `o₁ ≤ o₂`.

## Main results

* `TauCeti.toOrd_toTypeOrderEmbeddingOfLE`: the embedding preserves the ordinal represented by
  each element.
* `TauCeti.nonempty_toType_equiv_iff_ord_le_and_lt_ord_succ`: `α.ToType ≃ V` exists iff `α` lies
  in `[#V.ord, (Order.succ #V).ord)` after universe lifting.
* `Ordinal.ToType.typein_lt_eq_toOrd`: `typein` on `o.ToType` is the ordinal represented by an
  element.
* `Ordinal.ToType.cardinalMk_Iio`: the number of elements below an element of `o.ToType`.
-/

public section

universe u w

open Ordinal

namespace TauCeti

variable {o₁ o₂ : Ordinal.{u}}

/-- For `o₁ ≤ o₂`, the order embedding `o₁.ToType ↪o o₂.ToType` sending the element representing
an ordinal `a < o₁` to the element representing `a < o₂`. -/
noncomputable def toTypeOrderEmbeddingOfLE (h : o₁ ≤ o₂) : o₁.ToType ↪o o₂.ToType :=
  OrderEmbedding.ofStrictMono
    (fun a => ToType.mk ⟨(ToType.toOrd a).val, (ToType.toOrd a).property.trans_le h⟩)
    fun _ _ hxy => ToType.mk.strictMono (Subtype.mk_lt_mk.2 (ToType.mk.symm.strictMono hxy))

/-- `toTypeOrderEmbeddingOfLE` preserves the ordinal represented by each element. -/
@[simp]
theorem toOrd_toTypeOrderEmbeddingOfLE (h : o₁ ≤ o₂) (a : o₁.ToType) :
    (ToType.toOrd (toTypeOrderEmbeddingOfLE h a) : Ordinal) = ToType.toOrd a :=
  congrArg Subtype.val (ToType.mk.symm_apply_apply _)

/-- **Ordinals of a given cardinality.** The canonical well-order `α.ToType` is in bijection with a
type `V`, in any universe, if and only if `α` lies in `[#V.ord, (Order.succ #V).ord)` after
lifting to a common universe. -/
theorem nonempty_toType_equiv_iff_ord_le_and_lt_ord_succ {V : Type u} {α : Ordinal.{w}} :
    Nonempty (α.ToType ≃ V) ↔
      Ordinal.lift.{w} (Cardinal.mk V).ord ≤ Ordinal.lift.{u} α ∧
        Ordinal.lift.{u} α < Ordinal.lift.{w} (Order.succ (Cardinal.mk V)).ord := by
  rw [← Cardinal.lift_mk_eq', Cardinal.mk_toType, le_antisymm_iff]
  simp only [Ordinal.lift_card, Cardinal.lift_ord, Cardinal.lift_succ, Cardinal.ord_le,
    Cardinal.lt_ord, Order.lt_succ_iff]
  exact and_comm

end TauCeti

namespace Ordinal.ToType

variable {o : Ordinal.{u}}

/-- The order type of the elements of `o.ToType` below `a` is the ordinal represented by `a`. -/
@[simp]
theorem typein_lt_eq_toOrd (a : o.ToType) :
    typein (α := o.ToType) (· < ·) a = (toOrd a : Ordinal) := by
  let f : InitialSeg (α := o.ToType) (β := Ordinal.{u}) (· < ·) (· < ·) :=
    ⟨⟨⟨fun a ↦ (toOrd a : Ordinal), Subtype.val_injective.comp mk.symm.injective⟩,
      Subtype.coe_lt_coe.trans mk.symm.lt_iff_lt⟩,
      fun a b hb ↦ ⟨mk ⟨b, hb.trans (toOrd a).property⟩, by simp⟩⟩
  exact InitialSeg.eq (typein (α := o.ToType) (· < ·) : InitialSeg _ _) f a

/-- The number of elements of `o.ToType` below `a` is the cardinality of the ordinal represented
by `a`. -/
@[simp]
theorem cardinalMk_Iio (a : o.ToType) : Cardinal.mk (Set.Iio a) = (toOrd a : Ordinal).card := by
  rw [← typein_lt_eq_toOrd, ← type_Iio_lt, card_type]

end Ordinal.ToType
