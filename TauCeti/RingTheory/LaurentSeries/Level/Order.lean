/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Level.Basis
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Int.LinearCongruence
import TauCeti.RingTheory.Valuation.Orthogonality

/-!
# Order of a Laurent series in the power basis

The order of the term of index `i` lies in the class of `i` modulo the ramification index.
Thus the minimum finite order cannot cancel. The formula includes the zero vector.
-/

public section

open Module HahnSeries
open scoped LaurentSeries

namespace TauCeti.LaurentSeries.Level

variable {k : Type*} [Field k] (r : ℕ+)

private noncomputable def levelOrd : AddValuation (Level k r) (WithTop ℤ) :=
  (HahnSeries.addVal ℤ k).comap (ringEquivLaurentSeries k r).toRingHom

private theorem levelOrd_eq (x : Level k r) :
    levelOrd r x = (ringEquivLaurentSeries k r x).orderTop := rfl

private theorem val_term (t : k⸨X⸩) (i : Fin r) :
    levelOrd r (t • basis k r i) = r.val • t.orderTop + ↑(i.val : ℤ) := by
  rw [Level.basis_apply, Algebra.smul_def, AddValuation.map_mul, AddValuation.map_pow]
  simp only [levelOrd_eq, Level.algebraMap_apply, _root_.LaurentSeries.orderTop_expand,
    Level.ringEquiv_parameter, orderTop_single one_ne_zero]
  simp only [← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]

/-- The order in the ramified coordinate is the minimum of the weighted coefficient orders. -/
theorem orderTop_ringEquivLaurentSeries_basis_equivFun_symm (x : Fin r → k⸨X⸩) :
    (ringEquivLaurentSeries k r ((basis k r).equivFun.symm x)).orderTop =
      Finset.univ.inf (fun i => r.val • (x i).orderTop + ↑(i.val : ℤ)) := by
  rw [← levelOrd_eq, Basis.equivFun_symm_apply, AddValuation.map_sum_eq_inf_of_ne]
  · simp_rw [val_term]
  intro i _ j _ hij hi hj he
  rw [val_term, val_term] at he
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (show (x i).orderTop ≠ ⊤ by
    intro ht; rw [orderTop_eq_top.mp ht] at hi; simp at hi)
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (show (x j).orderTop ≠ ⊤ by
    intro ht; rw [orderTop_eq_top.mp ht] at hj; simp at hj)
  simp only [← hs, ← ht, ← WithTop.coe_nsmul, ← WithTop.coe_add, WithTop.coe_eq_coe,
    nsmul_eq_mul] at he
  apply hij
  apply Fin.ext
  apply Int.eq_of_add_mul_modEq 1 (by simp) (c := 0) i.isLt j.isLt
  apply Int.modEq_iff_dvd.mpr
  refine ⟨s - t, ?_⟩
  simp only [zero_add, mul_one]
  linear_combination -he

end TauCeti.LaurentSeries.Level
