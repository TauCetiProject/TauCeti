/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Limits of polynomial roots

A convergent family of roots gives a root of the limit polynomial when the degrees
have a common bound and the coefficients up to that bound converge.
-/

public section

open Filter Polynomial Topology

namespace TauCeti

/-- An eventual root relation passes to a limit along any nontrivial filter.
Only the coefficients up to the common degree bound need to converge. -/
theorem eval_eq_zero_of_tendsto_coeff
    {ι R : Type*} [Semiring R] [TopologicalSpace R] [IsTopologicalSemiring R] [T1Space R]
    {l : Filter ι} [l.NeBot] {p : ι → R[X]} {q : R[X]} {f : ι → R} {t : R} {d : ℕ}
    (hcoeff : ∀ i ≤ d, Tendsto (fun y ↦ (p y).coeff i) l (𝓝 (q.coeff i)))
    (hdeg : ∀ᶠ y in l, (p y).natDegree ≤ d) (hdeg₀ : q.natDegree ≤ d)
    (hf : ∀ᶠ y in l, (p y).eval (f y) = 0) (ht : Tendsto f l (𝓝 t)) :
    q.eval t = 0 := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg₀)]
  symm
  apply (tendsto_const_nhds_iff (l := l)).mp
  refine (tendsto_finsetSum (Finset.range (d + 1)) fun i hi ↦
    (hcoeff i (Finset.mem_range_succ_iff.mp hi)).mul (ht.pow i)).congr' ?_
  filter_upwards [hdeg, hf] with y hyd hy
  exact (eval_eq_sum_range' (Nat.lt_succ_of_le hyd) (f y)).symm.trans hy

end TauCeti
