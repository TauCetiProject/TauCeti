/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Norm.Character
public import TauCeti.RingTheory.Norm.Complex
public import TauCeti.RingTheory.Norm.Equiv
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Order.Ring.Units

/-!
# Norm groups of finite real extensions

Every finite extension of `ℝ` is isomorphic to `ℝ` or `ℂ`, by Mathlib's
`Real.nonempty_algEquiv_or`. Its norm group is therefore all real units in degree one,
and the positive units in degree two. In both cases its norm index equals its degree.
The degree-two computation uses `TauCeti.normGroup_real_complex` and Mathlib's
`Units.index_posSubgroup`.

The norm character `η_{ℂ/ℝ}` is therefore the sign: it is `1` at the positive reals and `-1` at
the negative reals (`TauCeti.normCharacter_real_complex_eq_one_iff`,
`TauCeti.normCharacter_real_complex_eq_neg_one_iff`), and it is continuous
(`TauCeti.continuous_normCharacter_real_complex`).
-/

public section

namespace TauCeti

/-- The norm group of a finite real extension is all real units in degree one and the
positive real units in degree two. -/
theorem normGroup_real_eq (L : Type*) [Field L] [Algebra ℝ L] [FiniteDimensional ℝ L] :
    normGroup ℝ L = if Module.finrank ℝ L = 1 then ⊤ else Units.posSubgroup ℝ := by
  rcases Real.nonempty_algEquiv_or L with h | h
  · obtain ⟨e⟩ := h
    rw [e.normGroup_eq, e.toLinearEquiv.finrank_eq, Module.finrank_self, ite_eq_left rfl,
      normGroup_self]
  · obtain ⟨e⟩ := h
    rw [e.normGroup_eq, e.toLinearEquiv.finrank_eq, Complex.finrank_real_complex,
      ite_eq_right (by decide), normGroup_real_complex]

/-- Norms from a quadratic field over the reals are exactly the positive units. -/
theorem normGroup_real_of_isQuadraticExtension (L : Type*) [Field L] [Algebra ℝ L]
    [Algebra.IsQuadraticExtension ℝ L] :
    normGroup ℝ L = Units.posSubgroup ℝ := by
  rw [normGroup_real_eq,
    Algebra.IsQuadraticExtension.finrank_eq_two, ite_eq_right (by decide)]

/-- The norm index of every finite extension of the reals equals its degree. -/
@[simp]
theorem index_normGroup_real (L : Type*) [Field L] [Algebra ℝ L] [FiniteDimensional ℝ L] :
    (normGroup ℝ L).index = Module.finrank ℝ L := by
  rcases Real.nonempty_algEquiv_or L with h | h
  · obtain ⟨e⟩ := h
    rw [normGroup_real_eq, e.toLinearEquiv.finrank_eq, Module.finrank_self, ite_eq_left rfl,
      Subgroup.index_top]
  · obtain ⟨e⟩ := h
    rw [normGroup_real_eq, e.toLinearEquiv.finrank_eq, Complex.finrank_real_complex,
      ite_eq_right (by decide), Units.index_posSubgroup]

section Real

/-- **The norm character of `ℂ/ℝ` is the sign**: it is `1` exactly at the positive reals, which
are the norms `|z|²` of nonzero complex numbers. -/
theorem normCharacter_real_complex_eq_one_iff (a : ℝˣ) :
    normCharacter ℝ ℂ a = 1 ↔ 0 < (a : ℝ) := by
  have h : (Algebra.normUnits ℝ : ℂˣ →* ℝˣ).range.index ∣ 2 := by
    rw [← normGroup_def, normGroup_real_complex, Units.index_posSubgroup]
  rw [normCharacter_eq_one_iff h, ← normGroup_def, normGroup_real_complex, Units.mem_posSubgroup]

/-- The norm character of `ℂ/ℝ` is `-1` exactly at the negative reals. -/
theorem normCharacter_real_complex_eq_neg_one_iff (a : ℝˣ) :
    normCharacter ℝ ℂ a = -1 ↔ (a : ℝ) < 0 := by
  rw [← Int.units_ne_iff_eq_neg, ne_eq, normCharacter_real_complex_eq_one_iff, not_lt,
    a.ne_zero.le_iff_lt]

/-- The norm character of `ℂ/ℝ` is continuous: its kernel, the positive reals, is open. -/
theorem continuous_normCharacter_real_complex : Continuous (normCharacter ℝ ℂ) := by
  refine continuous_normCharacter ?_
  rw [← normGroup_def, normGroup_real_complex, Units.coe_posSubgroup]
  exact isOpen_Ioi.preimage Units.continuous_val

end Real

/-- The norm index of every finite field extension of the reals divides two. -/
theorem index_normGroup_real_dvd_two (L : Type*) [Field L] [Algebra ℝ L] [FiniteDimensional ℝ L] :
    (normGroup ℝ L).index ∣ 2 := by
  rw [normGroup_real_eq]
  split <;> simp [Units.index_posSubgroup]

end TauCeti
