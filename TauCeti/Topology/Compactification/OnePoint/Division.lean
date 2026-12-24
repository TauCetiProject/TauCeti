/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-!
# Division on the projective line

For a division ring `F`, the projective line `ℙ¹(F) = F ∪ {∞}` is `OnePoint F`. This file
defines the quotient `a / b` of two of its points by the usual extended arithmetic:
`a / 0 = ∞` for `a ≠ 0`, `a / ∞ = 0` for `a ≠ ∞`, `∞ / b = ∞` for `b ≠ ∞`, and the quotient
in `F` of two finite points with nonzero denominator. In particular `1 / 0 = ∞` and
`1 / ∞ = 0`, so `X ↦ 1 / X` is the inversion of the projective line.

The two *indeterminate* quotients `0 / 0` and `∞ / ∞` have no meaningful value. The predicate
`OnePoint.IsIndeterminateDiv` singles them out, so that constructions using projective
quotients, such as the five-term relations of projective presentations of Bloch groups, can
exclude them. `OnePoint.projDiv` gives them the value `∞`, which agrees with the rule for a zero
denominator and with the rule for an infinite numerator.

## Main definitions

* `OnePoint.projDiv a b`: the quotient `a / b` of two points of the projective line.
* `OnePoint.IsIndeterminateDiv a b`: the quotient `a / b` is `0 / 0` or `∞ / ∞`.

## Main results

* `OnePoint.map_projDiv`: homomorphisms of division rings commute with these quotients.
-/

public section

namespace OnePoint

section DivisionRing

variable {F : Type*} [DivisionRing F]

open scoped Classical in
/-- The quotient `a / b` of two points of the projective line `OnePoint F`: `a / 0 = ∞` for
`a ≠ 0`, `a / ∞ = 0` for `a ≠ ∞`, `∞ / b = ∞` for `b ≠ ∞`, and the quotient in `F` for finite
`a` and finite nonzero `b`. The indeterminate quotients `0 / 0` and `∞ / ∞`
(`OnePoint.IsIndeterminateDiv`) are given the value `∞`. -/
noncomputable def projDiv : OnePoint F → OnePoint F → OnePoint F
  | ∞, _ => ∞
  | some _, ∞ => ((0 : F) : OnePoint F)
  | some a, some b => if b = 0 then ∞ else ((a / b : F) : OnePoint F)

@[simp]
theorem infty_projDiv (b : OnePoint F) : projDiv ∞ b = ∞ := by
  cases b <;> simp [projDiv]

@[simp]
theorem coe_projDiv_infty (a : F) : projDiv (a : OnePoint F) ∞ = ((0 : F) : OnePoint F) := by
  simp [projDiv]

@[simp]
theorem coe_projDiv_coe_zero (a : F) : projDiv (a : OnePoint F) ((0 : F) : OnePoint F) = ∞ := by
  simp [projDiv]

@[simp]
theorem coe_projDiv_coe (a : F) {b : F} (hb : b ≠ 0) :
    projDiv (a : OnePoint F) (b : OnePoint F) = ((a / b : F) : OnePoint F) := by
  simp [projDiv, hb]

/-- Homomorphisms of division rings commute with the quotient of points of the projective line. -/
@[simp]
theorem map_projDiv {F' : Type*} [DivisionRing F'] (f : F →+* F') (a b : OnePoint F) :
    (projDiv a b).map f = projDiv (a.map f) (b.map f) := by
  induction a using OnePoint.rec with
  | infty => simp
  | coe a =>
    induction b using OnePoint.rec with
    | infty => simp
    | coe b => rcases eq_or_ne b 0 with rfl | hb <;> simp [*]

end DivisionRing

section Zero

variable {F : Type*} [Zero F]

/-- The quotient `a / b` of two points of the projective line is *indeterminate* when it is
`0 / 0` or `∞ / ∞`. -/
def IsIndeterminateDiv (a b : OnePoint F) : Prop :=
  a = ((0 : F) : OnePoint F) ∧ b = ((0 : F) : OnePoint F) ∨ a = ∞ ∧ b = ∞

theorem isIndeterminateDiv_iff {a b : OnePoint F} :
    IsIndeterminateDiv a b ↔
      a = ((0 : F) : OnePoint F) ∧ b = ((0 : F) : OnePoint F) ∨ a = ∞ ∧ b = ∞ :=
  Iff.rfl

end Zero

end OnePoint
