/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.KrullDimension
public import TauCeti.Algebra.Module.ProjectiveCover.GlobalDimension
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Strong.Basic
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperStandard.Comparison
import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Chains

/-!
# Global dimension from projective dimensions of standards

A nonzero extension from a simple descends to an extension from a standard
by `exists_series_of_ext_ne_zero`. Each strict step costs one degree. Thus a
bound on the projective dimensions of the standards below a label, including
the label itself, gives a bound for the simple after adding the label's height.
Division endomorphism rings suffice for descent, without any flag hypothesis.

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

namespace HasDivisionStandardEnds

variable {d : ℕ}

/-- Only standards at or below `i` contribute to the bound for the simple at `i`. -/
theorem projectiveDimension_simple_le (h : HasDivisionStandardEnds D) (i : I)
    (hd : ∀ j ≤ i, HasProjectiveDimensionLE (standardQuotient D.P j) d) :
    projectiveDimension (D.L i) ≤ (Order.height i : WithBot ℕ∞) + d := by
  let := HasExt.standard (ModuleCat.{v} R)
  refine projectiveDimension_le_of_forall_lt fun n hn ↦ ?_
  rw [hasProjectiveDimensionLT_iff]
  intro m hm N x
  by_contra hx
  obtain ⟨p, b, rfl, rfl, y, hy⟩ := exists_series_of_ext_ne_zero (D := D)
    (fun j _ _ hz ↦ D.exists_simple_ext_ne_zero_of_supportedOn_of_isSemiprimaryRing
      (supportedOn_ker_standardHead D j ((hasDivisionStandardEnds_def D).mp h j).2) hz) hx
  have := hd p.head p.head_le_last
  have hb : b ≤ d := le_of_not_gt fun hlt ↦
    hy (y.eq_zero_of_hasProjectiveDimensionLT (d + 1) hlt)
  apply hn.not_ge
  refine (Nat.cast_le.mpr hm).trans ?_
  rw [Nat.cast_add]
  exact add_le_add (by exact_mod_cast Order.length_le_height_last (p := p)) (Nat.cast_le.mpr hb)

/-- For arbitrary modules it suffices to bound the heights on the support and
the projective dimensions of standards in its downward closure. -/
theorem projectiveDimension_le_of_supportedOn (h : HasDivisionStandardEnds D)
    {M : ModuleCat.{v} R} {s : Set I} (hM : D.supportedOn s M)
    {a : ℕ∞} (hs : ∀ i ∈ s, Order.height i ≤ a)
    (hd : ∀ i ∈ s, ∀ j ≤ i, HasProjectiveDimensionLE (standardQuotient D.P j) d) :
    projectiveDimension M ≤ (a : WithBot ℕ∞) + d := by
  refine projectiveDimension_le_of_forall_lt fun n hn ↦ ?_
  apply D.hasProjectiveDimensionLT_of_supportedOn hM
  intro i hi
  apply projectiveDimension_lt_iff.mp
  exact (h.projectiveDimension_simple_le i (hd i hi)).trans_lt
    ((add_le_add_left (WithBot.coe_le_coe.mpr (hs i hi)) _).trans_lt hn)

/-- A uniform bound for standards gives a global bound after adding the maximal
number of strict steps in the order. -/
theorem globalDimension_le_krullDim_add (h : HasDivisionStandardEnds D)
    (hd : ∀ i, HasProjectiveDimensionLE (standardQuotient D.P i) d) :
    globalDimension.{v} R ≤ Order.krullDim I + d := by
  rw [D.globalDimension_eq_iSup_simple]
  exact iSup_le fun i ↦ (h.projectiveDimension_simple_le i (fun j _ ↦ hd j)).trans
    (add_le_add (Order.height_le_krullDim i) le_rfl)

end HasDivisionStandardEnds

namespace IsLeftStronglyQuasihereditary

/-- The projective dimension of a simple is at most its one-based rank. -/
theorem projectiveDimension_simple_le (h : IsLeftStronglyQuasihereditary D) (i : I) :
    projectiveDimension (D.L i) ≤ (Order.height i : WithBot ℕ∞) + 1 := by
  obtain ⟨hs, he⟩ := (isLeftStronglyQuasihereditary_def D).mp h
  simpa only [Nat.cast_one] using he.projectiveDimension_simple_le i
    (fun j _ ↦ ((isLeftStronglyPrestandardlyStratified_def D).mp hs).2 j)

private theorem height_add_one_le {i : I} {m : ℕ} (hm : 0 < m)
    (hi : Order.height i ≤ ((m - 1 : ℕ) : ℕ∞)) :
    (Order.height i : WithBot ℕ∞) + 1 ≤ (m : WithBot ℕ∞) := by
  calc
    _ ≤ ((m - 1 : ℕ) : WithBot ℕ∞) + 1 := by
      rw [← WithBot.coe_natCast]
      exact add_le_add (WithBot.coe_le_coe.mpr hi) le_rfl
    _ = _ := by rw [← Nat.cast_one (R := WithBot ℕ∞), ← Nat.cast_add, Nat.sub_add_cancel hm]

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
  exact height_add_one_le (hp i) hi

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
  simpa only [Nat.cast_one] using he.globalDimension_le_krullDim_add
    ((isLeftStronglyPrestandardlyStratified_def D).mp hs).2

/-- In particular, global dimension is at most the number of simple classes. -/
theorem globalDimension_le_natCard (h : IsLeftStronglyQuasihereditary D) :
    globalDimension.{v} R ≤ (Nat.card I : WithBot ℕ∞) := by
  have := D.finite
  let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card, D.globalDimension_eq_iSup_simple]
  refine iSup_le fun i ↦ (h.projectiveDimension_simple_le i).trans ?_
  have hi : Order.height i ≤ (↑(Fintype.card I - 1) : ℕ∞) := by
    apply Order.height_le
    intro p _
    exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt p.length_lt_card)
  have : Nonempty I := ⟨i⟩
  exact height_add_one_le Fintype.card_pos hi

end IsLeftStronglyQuasihereditary

end TauCeti.StratifiedAlgebras
