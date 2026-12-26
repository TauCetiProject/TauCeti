/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import TauCeti.RingTheory.Etale.FiniteEtaleSplit.Basic
public import TauCeti.RingTheory.Huber.PowerBounded
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.Finite
import TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries

/-!
# Power-bounded roots over complete rings without nonsplit finite étale covers

Let `R` be a complete Hausdorff nonarchimedean ring without nonsplit finite étale covers, and
`P` a monic polynomial of positive degree over its ring `R°` of power-bounded elements. Give
`B = R[X] ⧸ (P)` the module topology. If `P'` is a unit of `R` times `1 - τ` in `B`, with `τ`
topologically nilpotent, then `P` has a root in `R°`: since `B` is complete, `P'` is a unit of
`B`, so `B` is finite étale over `R` and has a section, and the root is integral over `R°`.

The pattern "finite étale, hence a solution" is the one of the proof of Lemma 15.3 of
P. Scholze, *Étale cohomology of diamonds*.

## Main results

* `TauCeti.Huber.exists_isRoot_of_mk_derivative_eq`: the root in `R`.
* `TauCeti.Huber.exists_isRoot_powerBoundedSubring_of_mk_derivative_eq`: the root in `R°`.
-/

open Polynomial

public section

namespace TauCeti.Huber

variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
  [NonarchimedeanRing R] [CompleteSpace R] [T2Space R] [IsFiniteEtaleSplit R]

/-- Let `R` be a complete Hausdorff nonarchimedean ring without nonsplit finite étale covers
and `Q` a monic polynomial of positive degree over `R`. If, in `R[X] ⧸ (Q)` with a uniform
structure whose topology is the module topology, the derivative of `Q` is `u * (1 - τ)` with `u`
a unit of `R` and `τ` topologically nilpotent, then `Q` has a root in `R`. -/
theorem exists_isRoot_of_mk_derivative_eq {Q : R[X]} (hQ : Q.Monic) (hd : 0 < Q.natDegree)
    [UniformSpace (AdjoinRoot Q)] [IsUniformAddGroup (AdjoinRoot Q)]
    [IsModuleTopology R (AdjoinRoot Q)] (u : Rˣ) {τ : AdjoinRoot Q}
    (hτ : IsTopologicallyNilpotent τ)
    (h : AdjoinRoot.mk Q (derivative Q) = algebraMap R _ u * (1 - τ)) :
    ∃ r : R, Q.IsRoot r := by
  have : Module.Finite R (AdjoinRoot Q) := (AdjoinRoot.powerBasis' hQ).finite
  have : Module.Free R (AdjoinRoot Q) := .of_basis (AdjoinRoot.powerBasis' hQ).basis
  have : IsTopologicalRing (AdjoinRoot Q) := IsModuleTopology.isTopologicalRing R _
  have : CompleteSpace (AdjoinRoot Q) := Module.Finite.completeSpace_of_isModuleTopology R _
  have : T2Space (AdjoinRoot Q) := by
    rw [eq_moduleTopology R (AdjoinRoot Q)]
    exact t2Space_moduleTopology_of_projective
  have : NonarchimedeanAddGroup (AdjoinRoot Q) := by
    have h' := nonarchimedeanAddGroup_moduleTopology (A := R) (M := AdjoinRoot Q)
    rw [← eq_moduleTopology R (AdjoinRoot Q)] at h'
    exact h'
  have : NonarchimedeanRing (AdjoinRoot Q) :=
    { is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }
  have hu : IsUnit (AdjoinRoot.mk Q (derivative Q)) :=
    h ▸ (u.isUnit.map _).mul hτ.isUnit_one_sub
  exact IsFiniteEtaleSplit.exists_root hQ hd hu

/-- The root of `exists_isRoot_of_mk_derivative_eq` lies in `R°` when the polynomial is defined
over `R°`: if `P` is monic of positive degree over `R°` and, in `R[X] ⧸ (P)`, the derivative of
`P` is a unit of `R` times `1 - τ` with `τ` topologically nilpotent, then `P` has a root in `R°`.
-/
theorem exists_isRoot_powerBoundedSubring_of_mk_derivative_eq
    {P : (powerBoundedSubring R)[X]} (hP : P.Monic) (hd : 0 < P.natDegree)
    [UniformSpace (AdjoinRoot (P.map (powerBoundedSubring R).subtype))]
    [IsUniformAddGroup (AdjoinRoot (P.map (powerBoundedSubring R).subtype))]
    [IsModuleTopology R (AdjoinRoot (P.map (powerBoundedSubring R).subtype))]
    (u : Rˣ) {τ : AdjoinRoot (P.map (powerBoundedSubring R).subtype)}
    (hτ : IsTopologicallyNilpotent τ)
    (h : AdjoinRoot.mk (P.map (powerBoundedSubring R).subtype)
        (derivative (P.map (powerBoundedSubring R).subtype)) =
      algebraMap R _ u * (1 - τ)) :
    ∃ r : powerBoundedSubring R, P.IsRoot r := by
  cases subsingleton_or_nontrivial R
  · exact ⟨0, Subtype.ext (Subsingleton.elim _ _)⟩
  obtain ⟨r, hr⟩ := exists_isRoot_of_mk_derivative_eq (hP.map _)
    (by rwa [hP.natDegree_map]) u hτ h
  rw [IsRoot.def, eval_map] at hr
  have hr' : IsPowerBounded r := isPowerBounded_of_isIntegral ⟨P, hP, hr⟩
  replace hr' := mem_powerBoundedSubring.mpr hr'
  refine ⟨⟨r, hr'⟩, Subtype.ext ?_⟩
  rw [ZeroMemClass.coe_zero, ← hr]
  exact (eval₂_at_apply (powerBoundedSubring R).subtype ⟨r, hr'⟩).symm

end TauCeti.Huber
