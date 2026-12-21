/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Evaluation of a Lagrange interpolant at a moving argument

For fixed nodes, both the sample values and the evaluation point may vary.
-/

public section

open Filter Polynomial
open scoped Topology

namespace Lagrange

/-- For fixed nodes, the value of the interpolant converges when the sample values
and the argument converge. -/
theorem tendsto_eval_interpolate {I K α : Type*} [DecidableEq I] [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] (s : Finset I) (v : I → K)
    {l : Filter α} {f : α → I → K} {g : I → K} (hf : Tendsto f l (𝓝 g))
    {t : α → K} {u : K} (ht : Tendsto t l (𝓝 u)) :
    Tendsto (fun i ↦ (interpolate s v (f i)).eval (t i)) l
      (𝓝 ((interpolate s v g).eval u)) := by
  simp only [interpolate_apply, eval_finsetSum, eval_mul, eval_C]
  refine tendsto_finsetSum _ fun i _ ↦ ?_
  exact (tendsto_pi_nhds.mp hf i).mul
    ((Lagrange.basis s v i).continuous.continuousAt.tendsto.comp ht)

end Lagrange
