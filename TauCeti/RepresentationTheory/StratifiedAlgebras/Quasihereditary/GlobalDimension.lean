/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.GlobalDimension
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Quasihereditary.Dimension
import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Dimension
import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.GlobalDimension

/-!
# Global dimension of a quasihereditary ring

The global dimension is at most twice the maximum number of strict steps in
a chain of labels. In particular a quasihereditary Artin algebra with `n` simple
classes has global dimension at most `2n - 2`. Both statements concern all left
modules. The bound by the label order also applies over every semiprimary ring,
even for standards of infinite length.

The argument combines detection on the simple factors of radical layers with
the two chains detected by a nonzero extension from a simple module.

## References

* M. Auslander, M. I. Platzeck and G. Todorov,
  [Homological theory of idempotent ideals](https://doi.org/10.1090/S0002-9947-1992-1052903-5),
  Theorem 5.4 and Corollary 5.9, for the Artin algebra approach via idempotent ideals.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [PartialOrder I]
  {D : LabelledCovers.{u, v} R I}

section Semiprimary

variable [IsSemiprimaryRing R] [EnoughInjectives (ModuleCat.{v} R)]

/-- The global dimension is at most `Order.krullDim I + Order.krullDim I`.
Both sides are bottom for the empty labelling of the zero ring. -/
theorem IsQuasihereditary.globalDimension_le_krullDim_add_krullDim
    (h : IsQuasihereditary D) :
    globalDimension.{v} R ≤ Order.krullDim I + Order.krullDim I := by
  obtain ⟨hs, he⟩ := (isQuasihereditary_def D).mp h
  exact he.globalDimension_le_krullDim_add hs.projectiveDimension_standardQuotient_le_krullDim

/-- If every chain of labels has at most `d` strict steps, the global dimension
is at most `2 * d`, including when there are no labels. -/
theorem IsQuasihereditary.globalDimension_le_of_length_le
    (h : IsQuasihereditary D) {d : ℕ} (hd : ∀ p : LTSeries I, p.length ≤ d) :
    globalDimension.{v} R ≤ ((2 * d : ℕ) : WithBot ℕ∞) := by
  have hb : Order.krullDim I ≤ (d : WithBot ℕ∞) :=
    iSup_le fun p ↦ Nat.cast_le.mpr (hd p)
  rw [two_mul, Nat.cast_add]
  exact h.globalDimension_le_krullDim_add_krullDim.trans (add_le_add hb hb)

/-- The global dimension is at most `2 * Nat.card I - 2`. Subtraction takes place
in the natural numbers, so the bound is zero for the empty labelling. -/
theorem IsQuasihereditary.globalDimension_le_two_mul_natCard_sub_two (h : IsQuasihereditary D) :
    globalDimension.{v} R ≤ ((2 * Nat.card I - 2 : ℕ) : WithBot ℕ∞) := by
  have := D.finite
  let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card, show 2 * Fintype.card I - 2 = 2 * (Fintype.card I - 1) by omega]
  apply h.globalDimension_le_of_length_le
  intro p
  have := p.length_lt_card
  omega

/-- Quasiheredity implies finite global dimension. -/
theorem IsQuasihereditary.globalDimension_lt_top (h : IsQuasihereditary D) :
    globalDimension.{v} R < ⊤ :=
  h.globalDimension_le_two_mul_natCard_sub_two.trans_lt (by
    rw [← WithBot.coe_natCast, ← WithBot.coe_top]
    exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _))

end Semiprimary

/-- A quasihereditary left Artinian ring with simples labelled by a finite poset `I`
has global dimension at most `2 * Fintype.card I - 2`, with subtraction in `ℕ`.
The standard modules automatically have finite length. -/
theorem globalDimension_le_of_isQuasihereditary [Small.{v} R] [IsArtinianRing R]
    [Fintype I] (D : LabelledCovers.{u, v} R I) (h : IsQuasihereditary D) :
    globalDimension.{v} R ≤ ((2 * Fintype.card I - 2 : ℕ) : WithBot ℕ∞) := by
  simpa only [Nat.card_eq_fintype_card] using h.globalDimension_le_two_mul_natCard_sub_two

end TauCeti.StratifiedAlgebras
