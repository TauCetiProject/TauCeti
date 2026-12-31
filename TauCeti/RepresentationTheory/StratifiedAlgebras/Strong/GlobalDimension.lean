/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.GlobalDimension
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Strong.Basic

/-!
# Global dimension of left strongly quasihereditary rings

For a left strongly quasihereditary ring the standards cost at most one more
degree. This gives Ringel's layer bound over semiprimary rings, with layers
numbered from one and heights counting strict steps from zero.

## References

* C. M. Ringel, [Iyama's finiteness theorem via strongly quasi-hereditary
  algebras](https://arxiv.org/abs/0912.5001), §4, Proposition.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [PartialOrder I]
  {D : LabelledCovers.{u, v} R I} [IsSemiprimaryRing R] [EnoughInjectives (ModuleCat.{v} R)]

namespace IsLeftStronglyQuasihereditary

/-- The projective dimension of a simple is at most its one-based rank. -/
theorem projectiveDimension_simple_le (h : IsLeftStronglyQuasihereditary D) (i : I) :
    projectiveDimension (D.L i) ≤ (Order.height i : WithBot ℕ∞) + 1 := by
  obtain ⟨hs, he⟩ := (isLeftStronglyQuasihereditary_def D).mp h
  exact he.projectiveDimension_simple_le (d := 1) i fun j _ ↦
    (projectiveDimension_le_iff _ 1).2 (((isLeftStronglyPrestandardlyStratified_def D).mp hs).2 j)

/-- Ringel's layer bound for a strictly increasing layer function, numbered
from one. The function can give incomparable labels the same layer. -/
theorem projectiveDimension_simple_le_of_layer (h : IsLeftStronglyQuasihereditary D)
    (layer : I → ℕ) (hl : StrictMono layer) (hp : ∀ i, 0 < layer i) (i : I) :
    projectiveDimension (D.L i) ≤ (layer i : WithBot ℕ∞) := by
  have hm : StrictMono (fun j ↦ layer j - 1) := by
    intro j k hjk
    exact Nat.sub_lt_sub_right (hp j) (hl hjk)
  have hi := Order.height_le_height_apply_of_strictMono _ hm i
  rw [Order.height_nat] at hi
  apply (h.projectiveDimension_simple_le i).trans
  apply ENat.WithBot.add_one_le_natCast_iff.mpr
  rw [← WithBot.coe_natCast]
  exact WithBot.coe_lt_coe.mpr (hi.trans_lt (Nat.cast_lt.mpr (Nat.sub_lt (hp i) Nat.one_pos)))

/-- If all layers are numbered from one through `m`, global dimension is at most `m`. -/
theorem globalDimension_le_of_layer (h : IsLeftStronglyQuasihereditary D)
    (layer : I → ℕ) (hl : StrictMono layer) (hp : ∀ i, 0 < layer i)
    {m : ℕ} (hm : ∀ i, layer i ≤ m) :
    globalDimension.{v} R ≤ (m : WithBot ℕ∞) := by
  rw [D.globalDimension_eq_iSup_simple]
  exact iSup_le fun i ↦ (h.projectiveDimension_simple_le_of_layer layer hl hp i).trans
    (Nat.cast_le.mpr (hm i))

/-- Global dimension is bounded by the number of labels in a longest chain. -/
theorem globalDimension_le_krullDim_add_one (h : IsLeftStronglyQuasihereditary D) :
    globalDimension.{v} R ≤ Order.krullDim I + 1 := by
  obtain ⟨hs, he⟩ := (isLeftStronglyQuasihereditary_def D).mp h
  exact he.globalDimension_le_krullDim_add (d := 1) fun i ↦
    (projectiveDimension_le_iff _ 1).2 (((isLeftStronglyPrestandardlyStratified_def D).mp hs).2 i)

/-- In particular, global dimension is at most the number of simple classes. -/
theorem globalDimension_le_natCard (h : IsLeftStronglyQuasihereditary D) :
    globalDimension.{v} R ≤ (Nat.card I : WithBot ℕ∞) := by
  have := D.finite
  let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card]
  exact h.globalDimension_le_krullDim_add_one.trans
    (ENat.WithBot.add_one_le_natCast_iff.mpr
      (Order.krullDim_lt_coe_iff.mpr fun p ↦ p.length_lt_card))

end IsLeftStronglyQuasihereditary

end TauCeti.StratifiedAlgebras
