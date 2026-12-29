/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Algebra.Field.Basic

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
* `OnePoint.coe_mul_projDiv_coe_mul`, `OnePoint.map_one_sub_projDiv`,
  `OnePoint.one_projDiv_projDiv` and `OnePoint.projDiv_projDiv_projDiv`: the rules of calculation
  with fractions `a / b` of elements of `F`, including those with `b = 0`.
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

/-- A homomorphism of division rings commutes with the projective quotient. -/
@[simp]
theorem map_projDiv {K : Type*} [DivisionRing K] (f : F →+* K) (a b : OnePoint F) :
    (projDiv a b).map f = projDiv (a.map f) (b.map f) := by
  induction a using OnePoint.rec with
  | infty => simp
  | coe a =>
    induction b using OnePoint.rec with
    | infty => simp
    | coe b =>
      rcases eq_or_ne b 0 with rfl | hb
      · simp
      · simp [hb, (map_ne_zero f).2 hb]

/-- The quotient `a / b` of elements of `F` is `∞` exactly when `b = 0`. -/
@[simp]
theorem coe_projDiv_coe_eq_infty_iff {a b : F} :
    projDiv (a : OnePoint F) (b : OnePoint F) = ∞ ↔ b = 0 := by
  rcases eq_or_ne b 0 with rfl | hb <;> simp [*]

/-- Cancelling a common nonzero right factor does not change a projective quotient. -/
theorem coe_mul_projDiv_coe_mul {c : F} (hc : c ≠ 0) (a b : F) :
    projDiv ((a * c : F) : OnePoint F) ((b * c : F) : OnePoint F) =
      projDiv (a : OnePoint F) (b : OnePoint F) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · rw [coe_projDiv_coe _ (mul_ne_zero hb hc), coe_projDiv_coe _ hb, mul_div_mul_right _ _ hc]

/-- The map `X ↦ 1 - X` of the projective line sends `a / b` to `(b - a) / b`. -/
theorem map_one_sub_projDiv (a b : F) :
    (projDiv (a : OnePoint F) (b : OnePoint F)).map (fun x : F => 1 - x) =
      projDiv ((b - a : F) : OnePoint F) (b : OnePoint F) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · simp [hb, sub_div]

/-- The projective inverse of `a / b` is `b / a`, unless `a / b` is the indeterminate `0 / 0`. -/
theorem one_projDiv_projDiv {a b : F} (h : a ≠ 0 ∨ b ≠ 0) :
    projDiv ((1 : F) : OnePoint F) (projDiv (a : OnePoint F) (b : OnePoint F)) =
      projDiv (b : OnePoint F) (a : OnePoint F) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [h.resolve_right (not_not.2 rfl)]
  · rcases eq_or_ne a 0 with rfl | ha
    · simp [hb]
    · simp [ha, hb]

end DivisionRing

section Field

variable {F : Type*} [Field F]

/-- The projective quotient of `a / b` by `c / d` is `(a d) / (b c)`, when `c / d` is not `0 / 0`.
This includes the indeterminate quotients, where both sides are `∞`. -/
theorem projDiv_projDiv_projDiv (a b : F) {c d : F} (hcd : c ≠ 0 ∨ d ≠ 0) :
    projDiv (projDiv (a : OnePoint F) (b : OnePoint F))
        (projDiv (c : OnePoint F) (d : OnePoint F)) =
      projDiv ((a * d : F) : OnePoint F) ((b * c : F) : OnePoint F) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rcases eq_or_ne d 0 with rfl | hd
  · have hc : c ≠ 0 := by simpa using hcd
    simp [hb, hc]
  rcases eq_or_ne c 0 with rfl | hc
  · simp [hb, hd]
  · simp [hb, hc, hd, div_div_div_eq]

end Field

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
