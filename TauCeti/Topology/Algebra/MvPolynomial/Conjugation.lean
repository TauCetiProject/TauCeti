/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ContinuousAut.ContractingSubgroup
public import TauCeti.Topology.Algebra.Group.MatrixCoordinates
import TauCeti.Dynamics.OrbitLimits
import TauCeti.Topology.Algebra.MvPolynomial.Convergence
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Polynomial tests on conjugation orbits

Given a function `f` on a group, consider the points `x` where the values
of `f` on `s⁻ⁿ x sⁿ` converge. If `f` is polynomial in matrix coordinates,
these points form an algebraic set. If forward conjugation contracts `x`
and `f` is continuous at the identity, then `f x = f 1` on this set.

This applies the finite-dimensional orbit criterion
`Function.LeftInverse.eq_of_tendsto_iterate_of_finiteDimensional` to the
polynomial tests in Margulis and Tomanov, *Invariant measures for actions of
unipotent groups over local fields on homogeneous spaces*, Invent. Math. 116
(1994), §10.5, Step 2.
-/

public section

open Filter Topology Matrix
open ContinuousMulEquiv (contractingSubgroup mem_contractingSubgroup)
open TauCeti.ContinuousAut (conj)

namespace TauCeti

variable {G K ι : Type*} [Group G] [TopologicalSpace K] {s x : G} {f : G → K}

/-- The points where `f` converges along the backward conjugation orbit of `s`. -/
def backwardLimits (s : G) (f : G → K) : Set G :=
  {x | ∃ a, Tendsto (fun n : ℕ ↦ f ((s ^ n)⁻¹ * x * s ^ n)) atTop (𝓝 a)}

theorem backwardLimits_def (s : G) (f : G → K) :
    backwardLimits s f =
      {x | ∃ a, Tendsto (fun n : ℕ ↦ f ((s ^ n)⁻¹ * x * s ^ n)) atTop (𝓝 a)} := (rfl)

theorem mem_backwardLimits_iff :
    x ∈ backwardLimits s f ↔
      ∃ a, Tendsto (fun n : ℕ ↦ f ((s ^ n)⁻¹ * x * s ^ n)) atTop (𝓝 a) := Iff.rfl

@[simp] theorem one_mem_backwardLimits (s : G) (f : G → K) : 1 ∈ backwardLimits s f := by
  refine mem_backwardLimits_iff.mpr ⟨f 1, ?_⟩
  simp only [mul_one, inv_mul_cancel]
  exact tendsto_const_nhds

variable [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- Convergence of the matrix entries along the backward orbit implies
convergence of every polynomial test. The proof does not need an inverse of the limit. -/
theorem mem_backwardLimits_of_tendsto [CommSemiring K] [IsTopologicalSemiring K]
    {ρ : G →* GeneralLinearGroup ι K} (hf : f ∈ polynomialsDegLEVia (matrixCoordinates ρ) d)
    {z : Matrix ι ι K} (hz : Tendsto (fun n : ℕ ↦ (ρ ((s ^ n)⁻¹ * x * s ^ n)).val) atTop (𝓝 z)) :
    x ∈ backwardLimits s f := by
  let u (n : ℕ) := (s ^ n)⁻¹ * x * s ^ n
  have ht : Tendsto (matrixCoordinates ρ ∘ u) atTop (𝓝 (Function.uncurry z)) := by
    rw [tendsto_pi_nhds]
    rintro ⟨i, j⟩
    simp only [Function.comp_apply, matrixCoordinates_apply]
    exact (continuous_id.matrix_elem i j).continuousAt.tendsto.comp hz
  obtain ⟨p, _, hp⟩ := mem_polynomialsDegLEVia_iff.mp hf
  exact mem_backwardLimits_iff.mpr ⟨_, ((MvPolynomial.continuous_eval p).continuousAt.tendsto.comp
    ht).congr' (Eventually.of_forall fun n ↦ hp (u n))⟩

variable [Field K] {ρ : G →* GeneralLinearGroup ι K}

/-- The convergence set of a polynomial test is algebraic in the same coordinates. -/
theorem isAlgebraicSet_backwardLimits [ContinuousAdd K] [ContinuousConstSMul K K]
    (hf : f ∈ polynomialsDegLEVia (matrixCoordinates ρ) d) (s : G) :
    IsAlgebraicSet (matrixCoordinates ρ) (backwardLimits s f) := by
  apply isAlgebraicSet_iff.mpr
  intro x hx
  apply mem_backwardLimits_iff.mpr
  apply (Filter.tendsto_iff_forall_eval_eq_zero_of_mem_polynomialsDegLEVia atTop
    (fun n : ℕ ↦ translate_mem_polynomialsDegLEVia hf (s ^ n)⁻¹ (s ^ n)) x).mpr
  exact fun p _ hp ↦ hx p hp

/-- A polynomial test that converges on the backward orbit of a contracting
element takes the same value there as at the identity. -/
theorem eq_apply_one_of_mem_backwardLimits [IsTopologicalRing K] [T2Space K]
    [TopologicalSpace G] [IsTopologicalGroup G]
    (hf : f ∈ polynomialsDegLEVia (matrixCoordinates ρ) d) (hc : ContinuousAt f 1)
    (hx : x ∈ contractingSubgroup (conj s)) (hl : x ∈ backwardLimits s f) : f x = f 1 := by
  have hi : Function.LeftInverse (conj s⁻¹) (conj s) := by
    intro g
    simp [ContinuousAut.conj_apply, mul_assoc]
  have he (n : ℕ) (y : G) : (conj s⁻¹)^[n] y = (s ^ n)⁻¹ * y * s ^ n := by
    rw [ContinuousAut.iterate_conj, inv_pow, inv_inv]
  obtain ⟨a, ha⟩ := mem_backwardLimits_iff.mp hl
  refine hi.eq_of_tendsto_iterate_of_finiteDimensional
    (polynomialsDegLEVia (matrixCoordinates ρ) d) ?_
    (hc.tendsto.comp (mem_contractingSubgroup.mp hx)) (b := a) ?_
  · intro n
    simpa only [Function.comp_def, he] using
      translate_mem_polynomialsDegLEVia hf (s ^ n)⁻¹ (s ^ n)
  · simpa only [he] using ha

end TauCeti
