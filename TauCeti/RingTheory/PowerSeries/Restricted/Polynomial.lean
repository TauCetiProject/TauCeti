/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Weierstrass.Strassmann
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Order.Filter.TendstoCofinite

/-!
# Polynomial intersections on a closed ultrametric disc

A polynomial in restricted power series that is nonzero at some point has
only finitely many zeros along a finite-to-one parameter. For an injective
parameter, Strassmann's theorem bounds the number of zeros by the distinguished
degree of the substituted series.

Both results use `TauCeti.PowerSeries.IsRestricted.evalAt_aeval` from
`TauCeti.RingTheory.PowerSeries.EvalAt` to evaluate the substituted series.
-/

public section

open PowerSeries PowerSeries.IsRestricted

namespace TauCeti.PowerSeries.IsRestricted

variable {ι T : Type*} {c : ℝ}

variable {K L : Type*} [NormedField K] [IsUltrametricDist K] [NormedField L]
  [NormedAlgebra K L] [CompleteSpace L]
  (F : ι → IsRestricted.subring (R := K) c) (p : MvPolynomial ι K)
  {z : T → L} (hz : ∀ t, ‖z t‖ ≤ c)

include hz

/-- A polynomial that does not vanish identically on the parametrized
family has just finitely many zeros along a finite-to-one parameter. -/
theorem finite_setOf_aeval_eq_zero (hfin : Filter.TendstoCofinite z)
    (hne : ∃ t, MvPolynomial.aeval (fun i ↦ (F i : PowerSeries K).evalAt (z t)) p ≠ 0) :
    {t | MvPolynomial.aeval (fun i ↦ (F i : PowerSeries K).evalAt (z t)) p = 0}.Finite := by
  have : IsUltrametricDist L := .of_normedAlgebra K
  have h : (MvPolynomial.aeval F p : PowerSeries K) ≠ 0 := by
    obtain ⟨t, ht⟩ := hne
    intro he
    apply ht
    rw [← evalAt_aeval (hz t), he, evalAt_zero]
  have hr : IsRestricted c (MvPolynomial.aeval F p : PowerSeries K) :=
    (MvPolynomial.aeval F p).property
  have hZ := hr.finite_setOf_norm_le_and_evalAt_eq_zero (L := L) h
  refine (Filter.TendstoCofinite.finite_preimage z hZ).subset fun t ht ↦ ⟨hz t, ?_⟩
  rw [evalAt_aeval (hz t)]
  exact ht

/-- An injectively parametrized family meets a polynomial equation at most
as many times as the distinguished degree of the substituted series. -/
theorem encard_setOf_aeval_eq_zero_le {s : ℕ} (hi : Function.Injective z)
    (hd : TauCeti.PowerSeries.IsDistinguished c s (MvPolynomial.aeval F p : PowerSeries K)) :
    {t | MvPolynomial.aeval (fun i ↦ (F i : PowerSeries K).evalAt (z t)) p = 0}.encard ≤ s := by
  have : IsUltrametricDist L := .of_normedAlgebra K
  refine (Set.encard_le_encard_of_injOn ?_ hi.injOn).trans
    (hd.encard_setOf_evalAt_eq_zero_le (L := L) (MvPolynomial.aeval F p).property)
  intro t ht
  refine ⟨hz t, ?_⟩
  rw [evalAt_aeval (hz t)]
  exact ht

end TauCeti.PowerSeries.IsRestricted
