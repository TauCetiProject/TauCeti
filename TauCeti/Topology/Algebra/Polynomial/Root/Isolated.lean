/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Roots of a polynomial are isolated

A nonzero polynomial over `R` has finitely many roots in an integral domain `A` that is a faithful
`R`-algebra. When `A` carries a T₁ topology, finite sets are closed, so every point `x` of `A` has
a neighbourhood containing no root of the polynomial other than (possibly) `x` itself
(`Polynomial.eventually_aeval_ne_zero`, `Polynomial.eventually_aeval_eq_zero_imp_eq`).

Over a topological field, it follows that if `p ≠ 0` vanishes at `x` and `q` does not, the
quotient `p / q` tends to `0` at `x` without reaching it, away from `x`
(`Polynomial.tendsto_eval_div_eval_nhdsNE`).

On a real interval `[a, b]` with `a < b`, the points where a nonzero polynomial does not vanish are
dense (`Polynomial.dense_setOf_eval_ne_zero_Icc`), so an inequality between continuous functions
that holds off the roots of the polynomial holds on all of `[a, b]`
(`Polynomial.le_of_forall_eval_ne_zero_le_Icc`).
-/

public section

open Filter Set Topology

namespace Polynomial

variable {R A : Type*} [CommSemiring R] [CommRing A] [IsDomain A] [Algebra R A] [FaithfulSMul R A]
  [TopologicalSpace A] [T1Space A] {f : R[X]}

/-- A nonzero polynomial does not vanish near any point `x` of a T₁ faithful algebra that is an
integral domain, except possibly at `x` itself. -/
theorem eventually_aeval_ne_zero (hf : f ≠ 0) (x : A) : ∀ᶠ w in 𝓝[≠] x, aeval w f ≠ 0 := by
  have hf' : f.map (algebraMap R A) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective R A)).2 hf
  filter_upwards [(eventually_eval_ne_zero_cofinite hf').filter_mono (nhdsNE_le_cofinite x)]
    with w hw
  rwa [eval_map_algebraMap] at hw

/-- The roots of a nonzero polynomial are isolated: near any point `x` of a T₁ faithful algebra
that is an integral domain, every root of the polynomial is `x`. -/
theorem eventually_aeval_eq_zero_imp_eq (hf : f ≠ 0) (x : A) :
    ∀ᶠ w in 𝓝 x, aeval w f = 0 → w = x := by
  filter_upwards [eventually_nhdsWithin_iff.1 (eventually_aeval_ne_zero hf x)] with w hw h0
  by_contra hne
  exact hw hne h0

/-- Over a T₁ topological field, if `p ≠ 0` vanishes at `x` and `q` does not, then `p / q` tends
to `0` at `x` without reaching it, away from `x`. -/
theorem tendsto_eval_div_eval_nhdsNE {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalDivisionRing K] [T1Space K] {p q : K[X]} {x : K} (hp : p ≠ 0)
    (hpx : p.eval x = 0) (hqx : q.eval x ≠ 0) :
    Tendsto (fun z ↦ p.eval z / q.eval z) (𝓝[≠] x) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := ((p.continuous.tendsto x).div (q.continuous.tendsto x) hqx).mono_left
      (nhdsWithin_le_nhds (s := {x}ᶜ))
    rwa [hpx, zero_div] at this
  · filter_upwards [(eventually_eval_ne_zero_codiscrete hp).filter_mono (nhdsNE_le_codiscrete x),
      (q.continuous.continuousAt.eventually_ne hqx).filter_mono nhdsWithin_le_nhds]
      with z hpz hqz
    exact div_ne_zero hpz hqz

section Icc

variable {a b : ℝ}

/-- For `a < b`, the points of `[a, b]` at which a nonzero real polynomial does not vanish are dense
in `[a, b]`. -/
theorem dense_setOf_eval_ne_zero_Icc (c : ℝ[X]) (hc : c ≠ 0) (hab : a < b) :
    Dense {x : Icc a b | c.eval (x : ℝ) ≠ 0} := by
  have : Nontrivial (Icc a b) :=
    ⟨⟨a, left_mem_Icc.2 hab.le⟩, ⟨b, right_mem_Icc.2 hab.le⟩, by simp [hab.ne]⟩
  have hfin : {x : Icc a b | c.eval (x : ℝ) = 0}.Finite :=
    (c.rootSet_finite ℝ).preimage Subtype.val_injective.injOn |>.subset fun x hx ↦ by
      simp_all [mem_rootSet]
  convert dense_univ.sdiff_finite hfin using 1
  ext
  simp

/-- Off the zeros of a nonzero real polynomial `c`, an inequality between continuous functions on
`[a, b]`, `a < b`, extends to all of `[a, b]`. -/
theorem le_of_forall_eval_ne_zero_le_Icc (c : ℝ[X]) (hc : c ≠ 0) (hab : a < b)
    {u v : Icc a b → ℝ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ x : Icc a b, c.eval (x : ℝ) ≠ 0 → u x ≤ v x) (x : Icc a b) : u x ≤ v x := by
  have hsub : closure {x : Icc a b | c.eval (x : ℝ) ≠ 0} ⊆ {x | u x ≤ v x} :=
    (isClosed_le hu hv).closure_subset_iff.mpr h
  rw [(c.dense_setOf_eval_ne_zero_Icc hc hab).closure_eq] at hsub
  exact hsub (mem_univ x)

end Icc

end Polynomial
