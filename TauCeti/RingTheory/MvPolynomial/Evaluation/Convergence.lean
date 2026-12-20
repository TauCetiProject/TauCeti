/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Evaluation.BoundedDegree
public import Mathlib.Topology.Algebra.Module.Basic
import TauCeti.Topology.Algebra.Module.ConvergenceLocus

/-!
# The convergence set of polynomial tests of bounded degree

The points where a family of polynomial tests converges form a common
zero set. It suffices to test polynomials with the original degree bound.
The test space must be finite dimensional. Finitely many coordinates suffice.
The coordinate map need not separate points.

Margulis and Tomanov (1994), §10.5, Step 2, motivate this criterion for
polynomial tests on a conjugation orbit.
-/

public section

open TauCeti Filter Module Topology MvPolynomial

/-- A polynomial family converges at a point if all polynomials of the same
degree bound that vanish at the convergence points also vanish there. -/
theorem Filter.tendsto_iff_forall_eval_eq_zero_of_mem_polynomialsDegLEVia
    {X I K ι : Type*} [Field K] [TopologicalSpace K] [ContinuousAdd K]
    [ContinuousConstSMul K K]
    {c : X → I → K} {d : ℕ} [FiniteDimensional K (polynomialsDegLEVia c d)] {f : ι → X → K}
    (l : Filter ι) (h : ∀ i, f i ∈ polynomialsDegLEVia c d) (x : X) :
    (∃ a, Tendsto (fun i ↦ f i x) l (𝓝 a)) ↔
      ∀ p : MvPolynomial I K, p.totalDegree ≤ d →
        (∀ y, (∃ b, Tendsto (fun i ↦ f i y) l (𝓝 b)) → eval (c y) p = 0) → eval (c x) p = 0 := by
  refine ⟨fun hx _ _ hp ↦ hp x hx, fun hx ↦ ?_⟩
  let V := polynomialsDegLEVia c d
  let F (i : ι) : V := ⟨f i, h i⟩
  let ev (y : X) : Dual K V := (LinearMap.proj y).comp V.subtype
  obtain ⟨W, hW⟩ := l.exists_submodule_tendsto_iff_forall_eq_zero (K := K) F
  have hw (y : X) := hW (ev y)
  simp only [ev, F, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply] at hw
  apply (hw x).mpr
  intro p hp
  obtain ⟨q, hd, hq⟩ := mem_polynomialsDegLEVia_iff.mp p.property
  rw [← hq]
  apply hx q hd
  intro y hy
  rw [hq]
  exact (hw y).mp hy p hp
