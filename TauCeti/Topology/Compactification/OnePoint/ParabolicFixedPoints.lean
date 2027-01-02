/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Fixed boundary points of parabolic elements

A parabolic element `g` of `PSL(2, ℂ)` has exactly one fixed point on the Riemann sphere, the
parabolic fixed point `parabolicFixedPoint g` (`IsParabolic.smul_eq_self_iff`). This file records
the fixed-point set and uniqueness formulations, together with the trace-`±2` criterion: a matrix
`A : SL(2, ℂ)` with trace `±2` is central or parabolic, and a noncentral one therefore has a
unique boundary fixed point.

## Main results

* `OnePoint.fixedPoints_eq_singleton_of_isParabolic`: the fixed-point set of a parabolic element is
  the singleton of its parabolic fixed point.
* `OnePoint.existsUnique_fixedPoint_of_isParabolic`: a parabolic element has a unique fixed point
  on the Riemann sphere.
* `OnePoint.eq_one_or_isParabolic_of_trace_eq_two_or_neg_two`: a matrix of `SL(2, ℂ)` with trace
  `2` or `-2` is central or parabolic in `PSL(2, ℂ)`.
* `OnePoint.isParabolic_of_trace_eq_two_or_neg_two` and
  `OnePoint.fixedPoints_eq_singleton_of_trace_eq_two_or_neg_two`: a noncentral matrix of trace
  `±2` is parabolic and fixes exactly one boundary point.
-/

public section

noncomputable section

open scoped MatrixGroups

namespace OnePoint

open Matrix
open Matrix.ProjectiveSpecialLinearGroup

/-- The fixed-point set of a parabolic element of `PSL(2, ℂ)` is the singleton of its parabolic
fixed point. -/
theorem fixedPoints_eq_singleton_of_isParabolic {g : PSL(2, ℂ)} (hg : IsParabolic g) :
    {x : OnePoint ℂ | g • x = x} = {parabolicFixedPoint g} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact IsParabolic.smul_eq_self_iff hg

/-- A parabolic element of `PSL(2, ℂ)` has a unique fixed point on the Riemann sphere. -/
theorem existsUnique_fixedPoint_of_isParabolic {g : PSL(2, ℂ)} (hg : IsParabolic g) :
    ∃! x : OnePoint ℂ, g • x = x :=
  ⟨parabolicFixedPoint g, hg.smul_parabolicFixedPoint, fun _ hx =>
    (IsParabolic.smul_eq_self_iff hg).mp hx⟩

/-- A matrix of `SL(2, ℂ)` with trace `2` or `-2` is central or parabolic in `PSL(2, ℂ)`. -/
theorem eq_one_or_isParabolic_of_trace_eq_two_or_neg_two {A : SL(2, ℂ)}
    (htr : A.val.trace = 2 ∨ A.val.trace = -2) :
    (A : PSL(2, ℂ)) = 1 ∨ IsParabolic (A : PSL(2, ℂ)) := by
  have hsq : (A : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 = 4 := by
    rcases htr with h | h <;> rw [h] <;> norm_num
  exact eq_one_or_isParabolic_of_trace_sq_eq_four hsq

/-- A noncentral matrix of `SL(2, ℂ)` with trace `2` or `-2` is parabolic in `PSL(2, ℂ)`. -/
theorem isParabolic_of_trace_eq_two_or_neg_two {A : SL(2, ℂ)}
    (htr : A.val.trace = 2 ∨ A.val.trace = -2) (hne : (A : PSL(2, ℂ)) ≠ 1) :
    IsParabolic (A : PSL(2, ℂ)) :=
  (eq_one_or_isParabolic_of_trace_eq_two_or_neg_two htr).resolve_left hne

/-- A noncentral matrix of `SL(2, ℂ)` with trace `2` or `-2` fixes exactly one boundary point. -/
theorem fixedPoints_eq_singleton_of_trace_eq_two_or_neg_two {A : SL(2, ℂ)}
    (htr : A.val.trace = 2 ∨ A.val.trace = -2) (hne : (A : PSL(2, ℂ)) ≠ 1) :
    {x : OnePoint ℂ | (A : PSL(2, ℂ)) • x = x} = {parabolicFixedPoint (A : PSL(2, ℂ))} :=
  fixedPoints_eq_singleton_of_isParabolic (isParabolic_of_trace_eq_two_or_neg_two htr hne)

/-- A noncentral matrix of `SL(2, ℂ)` with trace `2` or `-2` has a unique boundary fixed point. -/
theorem existsUnique_fixedPoint_of_trace_eq_two_or_neg_two {A : SL(2, ℂ)}
    (htr : A.val.trace = 2 ∨ A.val.trace = -2) (hne : (A : PSL(2, ℂ)) ≠ 1) :
    ∃! x : OnePoint ℂ, (A : PSL(2, ℂ)) • x = x :=
  existsUnique_fixedPoint_of_isParabolic (isParabolic_of_trace_eq_two_or_neg_two htr hne)

end OnePoint

end

end
