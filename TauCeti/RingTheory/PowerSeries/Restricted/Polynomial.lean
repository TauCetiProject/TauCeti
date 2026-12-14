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

Polynomial relations on a tuple of restricted power series specialize to
polynomial relations on their values. If a form fails at one point, its
zero set in the parameter space is finite whenever the parameter has finite
fibres. For injective parameters there is also a Strassmann bound.
-/

public section

namespace PowerSeries.IsRestricted

variable {ι T : Type*} {c : ℝ}

section

variable {R A : Type*} [NormedCommRing R] [NormedCommRing A] [Algebra R A]
  [IsBoundedSMul R A] [IsUltrametricDist R] [IsUltrametricDist A] [CompleteSpace A]

/-- Evaluation on the closed disc commutes with polynomial substitution
in restricted series, including evaluation in a complete extension. -/
theorem evalAt_aeval {x : A} (hx : ‖x‖ ≤ c)
    (F : ι → IsRestricted.subring (R := R) c) (p : MvPolynomial ι R) :
    (MvPolynomial.aeval F p : PowerSeries R).evalAt x =
      MvPolynomial.aeval (fun i ↦ (F i : PowerSeries R).evalAt x) p := by
  have he : (evalAtHom R hx).comp (algebraMap R (IsRestricted.subring (R := R) c)) =
      algebraMap R A := by
    ext a
    simp [evalAtHom_apply, evalAt_C]
  rw [← evalAtHom_apply hx, MvPolynomial.map_aeval, he, MvPolynomial.aeval_eq_eval₂Hom]
  simp only [evalAtHom_apply]

end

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

end PowerSeries.IsRestricted
