/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-!
# Complex polynomials as continuous functions on a real interval

For real endpoints `a` and `b`, evaluating a complex polynomial at the points of the real interval
`[a, b]` is a `ℂ`-algebra map `ℂ[X] →ₐ[ℂ] C([a, b], ℂ)`. Mathlib's `Polynomial.toContinuousMapOn`
only restricts a polynomial to a subset of its own coefficient ring.

## Main declarations

* `TauCeti.complexPolyToContinuousMapIccAlgHom`: the evaluation map.
* `TauCeti.complexPolyToContinuousMapIccAlgHom_apply`: its values.
* `TauCeti.complexPolyToContinuousMapIccAlgHom_injective`: for `a < b`, it is injective.
* `TauCeti.complexPolyToContinuousMapIccAlgHom_map_conj`: conjugating the coefficients conjugates
  the values.
-/

public section

noncomputable section

open Complex Polynomial Set
open scoped ComplexConjugate

namespace TauCeti

variable {a b : ℝ}

/-- Evaluation of a complex polynomial on the real interval `[a, b]`, as a continuous function:
the `ℂ`-algebra map sending `p : ℂ[X]` to `x ↦ p(x)` in `C([a, b], ℂ)`. The endpoints `a` and `b`
are real; Mathlib's `Polynomial.toContinuousMapOn` only restricts to subsets of the coefficient
ring. -/
def complexPolyToContinuousMapIccAlgHom (a b : ℝ) : ℂ[X] →ₐ[ℂ] C(Icc a b, ℂ) :=
  aeval ⟨fun x ↦ ((x : ℝ) : ℂ), continuous_ofReal.comp continuous_subtypeVal⟩

/-- The restriction of a complex polynomial evaluates it at the corresponding real point. -/
@[simp]
theorem complexPolyToContinuousMapIccAlgHom_apply (p : ℂ[X]) (x : Icc a b) :
    complexPolyToContinuousMapIccAlgHom a b p x = p.eval ((x : ℝ) : ℂ) :=
  aeval_continuousMap_apply p _ x

/-- If `a < b`, a complex polynomial is determined by its values on the real interval `[a, b]`. -/
theorem complexPolyToContinuousMapIccAlgHom_injective (hab : a < b) :
    Function.Injective (complexPolyToContinuousMapIccAlgHom a b) := by
  intro p q h
  refine eq_of_infinite_eval_eq p q (((Icc_infinite hab).image ofReal_injective.injOn).mono ?_)
  intro z hz
  obtain ⟨x, hx, rfl⟩ := hz
  simpa using congrArg (fun g : C(Icc a b, ℂ) ↦ g ⟨x, hx⟩) h

/-- On the real interval `[a, b]`, conjugating the coefficients of a complex polynomial `p`
conjugates the value of `p` at every point `x` of the interval. -/
theorem complexPolyToContinuousMapIccAlgHom_map_conj (p : ℂ[X]) (x : Icc a b) :
    complexPolyToContinuousMapIccAlgHom a b (p.map (starRingEnd ℂ)) x =
      conj (complexPolyToContinuousMapIccAlgHom a b p x) := by
  simp only [complexPolyToContinuousMapIccAlgHom_apply]
  simpa using eval_map_apply (f := starRingEnd ℂ) (p := p) ((x : ℝ) : ℂ)

/-- On the real interval `[a, b]`, the complexification of a real polynomial `q` is the
complexification of the continuous real function induced by `q`. -/
@[simp]
theorem complexPolyToContinuousMapIccAlgHom_map_ofReal (q : ℝ[X]) :
    complexPolyToContinuousMapIccAlgHom a b (q.map Complex.ofRealHom) =
      (⟨Complex.ofReal, Complex.continuous_ofReal⟩ : C(ℝ, ℂ)).comp
        (q.toContinuousMapOn (Icc a b)) := by
  ext x
  rw [complexPolyToContinuousMapIccAlgHom_apply, ContinuousMap.comp_apply, toContinuousMapOn_apply,
    toContinuousMap_apply]
  simpa only [ContinuousMap.coe_mk, Complex.ofRealHom_eq_coe] using
    eval_map_apply Complex.ofRealHom (x : ℝ)

end TauCeti
