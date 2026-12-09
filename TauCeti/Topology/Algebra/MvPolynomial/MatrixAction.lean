/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Homogeneous.Action
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.Algebra
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Continuity of the two-sided action on rectangular matrix forms

The matrix coefficients `g ↦ f (g • P)` of the action `P(Z) ↦ P(gᵀ * Z * h)` of
`GL ι ℂ × GL κ ℂ` on forms of degree `d` in the entries of an `ι × κ` matrix
(`TauCeti.rectangularHomogeneousMatrixRep`) are continuous. Restricting along continuous
homomorphisms, for instance the inclusions of the unitary groups, gives continuous
representations of compact groups, to which Haar averaging applies.

## Main results

* `TauCeti.continuous_dual_apply_rectangularHomogeneousMatrixRep`: the matrix coefficients of
  the rectangular action are continuous.
-/

public section

open Matrix MvPolynomial

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **The matrix coefficients of the rectangular action are continuous.** Evaluations at
matrices separate forms (`MvPolynomial.funext`), so they span the dual of the finite-dimensional
space of forms; along an evaluation the coefficient is a polynomial in the entries of
`gᵀ * Z * h`. -/
theorem continuous_dual_apply_rectangularHomogeneousMatrixRep (d : ℕ)
    (f : Module.Dual ℂ (homogeneousSubmodule (ι × κ) ℂ d))
    (P : homogeneousSubmodule (ι × κ) ℂ d) :
    Continuous fun g : GL ι ℂ × GL κ ℂ ↦ f (rectangularHomogeneousMatrixRep d g P) := by
  let V := homogeneousSubmodule (ι × κ) ℂ d
  let ev (Z : Matrix ι κ ℂ) : Module.Dual ℂ V :=
    (aeval (Function.uncurry Z)).toLinearMap ∘ₗ V.subtype
  have hspan : Submodule.span ℂ (Set.range ev) = ⊤ := by
    refine Submodule.span_eq_top_of_ne_zero fun Q hQ ↦ ?_
    by_contra! h
    refine hQ (Subtype.ext (MvPolynomial.funext fun z ↦ ?_))
    simpa [ev, aeval_eq_eval] using h _ ⟨Function.curry z, rfl⟩
  -- The functionals with continuous coefficients form a submodule containing every evaluation.
  let coeff : Module.Dual ℂ V →ₗ[ℂ] (GL ι ℂ × GL κ ℂ → ℂ) :=
    LinearMap.pi fun g ↦ LinearMap.applyₗ (rectangularHomogeneousMatrixRep d g P)
  have hle : Submodule.span ℂ (Set.range ev) ≤
      (continuousSubmodule (GL ι ℂ × GL κ ℂ) ℂ ℂ).comap coeff := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨Z, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    -- Mathlib has no membership lemma for `continuousSubmodule`, whose carrier is by definition
    -- the set of continuous maps; `change` unfolds only that carrier.
    change Continuous (coeff (ev Z))
    have hcoeff : coeff (ev Z) = fun g : GL ι ℂ × GL κ ℂ ↦
        aeval (Function.uncurry Z) (rectangularHomogeneousMatrixRep d g P : MvPolynomial _ ℂ) := by
      funext g
      simp only [coeff, ev, LinearMap.pi_apply, LinearMap.applyₗ_apply_apply, LinearMap.coe_comp,
        Function.comp_apply, Submodule.coe_subtype, AlgHom.toLinearMap_apply]
    rw [hcoeff]
    simp only [aeval_eq_eval, eval_rectangularHomogeneousMatrixRep]
    have hM : Continuous fun g : GL ι ℂ × GL κ ℂ ↦
        (g.1 : Matrix ι ι ℂ)ᵀ * Z * (g.2 : Matrix κ κ ℂ) :=
      ((Units.continuous_val.comp continuous_fst).matrix_transpose.matrix_mul
        continuous_const).matrix_mul (Units.continuous_val.comp continuous_snd)
    have hc : Continuous (Function.uncurry : Matrix ι κ ℂ → ι × κ → ℂ) :=
      continuous_pi fun ij ↦ continuous_apply_apply ij.1 ij.2
    exact (MvPolynomial.continuous_eval (P : MvPolynomial (ι × κ) ℂ)).comp (hc.comp hM)
  exact hle (hspan ▸ Submodule.mem_top : f ∈ Submodule.span ℂ (Set.range ev))

end TauCeti
