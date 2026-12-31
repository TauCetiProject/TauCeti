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
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.RingTheory.Huber.ModuleTopology.FiniteAlgebra
import TauCeti.Topology.Algebra.Module.Finite
import TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries

/-!
# Power-bounded roots over complete rings without nonsplit finite étale covers

Let `R` be a nonarchimedean ring, `R°` its ring of power-bounded elements and `P` a monic polynomial
over `R°`. Give `B = R[X] ⧸ (P)` the module topology. The class of `X` is power-bounded in `B`: it
is integral over `R°`, and `R → B` preserves power-boundedness.

Now let `R` be complete and Hausdorff, without nonsplit finite étale covers, and let `P` have
positive degree. If `P'` is a unit of `R` times `1 - τ` in `B`, with `τ` topologically nilpotent,
then `P` has a root in `R°`: since `B` is complete, `P'` is a unit of `B`, so `B` is finite étale
over `R` and has a section, and the root is integral over `R°`.

The pattern "finite étale, hence a solution" is the one of the proof of Lemma 15.3 of
P. Scholze, *Étale cohomology of diamonds*.

## Main results

* `TauCeti.Huber.isPowerBounded_adjoinRoot_root`: the class of `X` is power-bounded in
  `R[X] ⧸ (P)`.
* `TauCeti.Huber.exists_isRoot_of_mk_derivative_eq`: the root in `R`.
* `TauCeti.Huber.exists_isRoot_powerBoundedSubring_of_mk_derivative_eq`: the root in `R°`.
-/

open Polynomial

public section

namespace TauCeti.Huber

/-- For a monic polynomial `P` over the power-bounded elements `R°` of a nonarchimedean ring `R`,
the class of `X` is power-bounded in `R[X] ⧸ (P)` with the module topology. -/
theorem isPowerBounded_adjoinRoot_root {R : Type*} [CommRing R] [TopologicalSpace R]
    [NonarchimedeanRing R] {P : (powerBoundedSubring R)[X]} (hP : P.Monic)
    [TopologicalSpace (AdjoinRoot (P.map (powerBoundedSubring R).subtype))]
    [IsModuleTopology R (AdjoinRoot (P.map (powerBoundedSubring R).subtype))] :
    IsPowerBounded (AdjoinRoot.root (P.map (powerBoundedSubring R).subtype)) := by
  have := (hP.map (powerBoundedSubring R).subtype).finite_adjoinRoot
  refine isPowerBounded_of_isIntegral_of_isModuleTopology (A := R) ⟨P, hP, ?_⟩
  rw [IsScalarTower.algebraMap_eq (powerBoundedSubring R) R, AdjoinRoot.algebraMap_eq,
    Algebra.algebraMap_ofSubring, ← eval₂_map]
  exact AdjoinRoot.eval₂_root _

variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
  [NonarchimedeanRing R] [CompleteSpace R] [T2Space R] [IsFiniteEtaleSplit R]

/-- Let `R` be a complete Hausdorff nonarchimedean ring without nonsplit finite étale covers
and `Q` a monic polynomial of positive degree over `R`. If, in `R[X] ⧸ (Q)` with the module
topology, the derivative of `Q` is `u * (1 - τ)` with `u` a unit of `R` and `τ` topologically
nilpotent, then `Q` has a root in `R`. -/
theorem exists_isRoot_of_mk_derivative_eq {Q : R[X]} (hQ : Q.Monic) (hd : 0 < Q.natDegree)
    [TopologicalSpace (AdjoinRoot Q)] [IsModuleTopology R (AdjoinRoot Q)]
    (u : Rˣ) {τ : AdjoinRoot Q} (hτ : IsTopologicallyNilpotent τ)
    (h : AdjoinRoot.mk Q (derivative Q) = algebraMap R _ u * (1 - τ)) :
    ∃ r : R, Q.IsRoot r := by
  have : Module.Finite R (AdjoinRoot Q) := hQ.finite_adjoinRoot
  have : Module.Free R (AdjoinRoot Q) := hQ.free_adjoinRoot
  have : NonarchimedeanRing (AdjoinRoot Q) := nonarchimedeanRing_of_isModuleTopology R _
  let : UniformSpace (AdjoinRoot Q) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (AdjoinRoot Q) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (AdjoinRoot Q) := Module.Finite.completeSpace_of_isModuleTopology R _
  have : T2Space (AdjoinRoot Q) := by
    rw [eq_moduleTopology R (AdjoinRoot Q)]
    exact t2Space_moduleTopology_of_projective
  have hu : IsUnit (AdjoinRoot.mk Q (derivative Q)) :=
    h ▸ (u.isUnit.map _).mul hτ.isUnit_one_sub
  exact IsFiniteEtaleSplit.exists_root hQ hd hu

/-- The root of `exists_isRoot_of_mk_derivative_eq` lies in `R°` when the polynomial is defined
over `R°`: if `P` is monic of positive degree over `R°` and, in `R[X] ⧸ (P)`, the derivative of
`P` is a unit of `R` times `1 - τ` with `τ` topologically nilpotent, then `P` has a root in `R°`.
-/
theorem exists_isRoot_powerBoundedSubring_of_mk_derivative_eq
    {P : (powerBoundedSubring R)[X]} (hP : P.Monic) (hd : 0 < P.natDegree)
    [TopologicalSpace (AdjoinRoot (P.map (powerBoundedSubring R).subtype))]
    [IsModuleTopology R (AdjoinRoot (P.map (powerBoundedSubring R).subtype))]
    (u : Rˣ) {τ : AdjoinRoot (P.map (powerBoundedSubring R).subtype)}
    (hτ : IsTopologicallyNilpotent τ)
    (h : AdjoinRoot.mk (P.map (powerBoundedSubring R).subtype)
        (derivative (P.map (powerBoundedSubring R).subtype)) =
      algebraMap R _ u * (1 - τ)) :
    ∃ r : powerBoundedSubring R, P.IsRoot r := by
  obtain ⟨r, hr⟩ := exists_isRoot_of_mk_derivative_eq (hP.map _)
    (by rwa [natDegree_map_eq_of_injective (powerBoundedSubring R).subtype_injective]) u hτ h
  have hr' : IsPowerBounded r :=
    isPowerBounded_of_isIntegral ⟨P, hP, by
      rwa [IsRoot.def, eval_map, ← Algebra.algebraMap_ofSubring] at hr⟩
  exact ⟨⟨r, mem_powerBoundedSubring.mpr hr'⟩,
    IsRoot.of_map (f := (powerBoundedSubring R).subtype) hr Subtype.val_injective⟩

/-- In a complete Hausdorff nonarchimedean ring without nonsplit finite étale covers,
let `a` be power-bounded and a unit in the ring. If an integer exponent `n > 1` equals `a y` for a
topologically nilpotent `y`, then `x^n - a x = f` has a power-bounded solution for
each power-bounded `f`. -/
theorem exists_pow_sub_mul_eq {n : ℕ} (hn : 1 < n)
    (a f : powerBoundedSubring R) (ha : IsUnit (a : R))
    {y : R} (hy : IsTopologicallyNilpotent y) (h : (n : R) = (a : R) * y) :
    ∃ x : powerBoundedSubring R, x ^ n - a * x = f := by
  cases subsingleton_or_nontrivial R with
  | inl hs => exact ⟨0, Subsingleton.elim _ _⟩
  | inr hR =>
    let P := X ^ n - C a * X - C f
    have hP : P.IsMonicOfDegree n := by
      simpa only [P, sub_sub] using (isMonicOfDegree_X_pow (powerBoundedSubring R) n).sub
        ((natDegree_linear_le (a := a) (b := f)).trans_lt hn)
    have hd : 0 < P.natDegree := by rw [hP.natDegree_eq]; exact Nat.zero_lt_of_lt hn
    let Q := P.map (powerBoundedSubring R).subtype
    let B := AdjoinRoot Q
    let : TopologicalSpace B := moduleTopology R B
    have : Module.Finite R B := (hP.monic.map _).finite_adjoinRoot
    have : NonarchimedeanRing B := nonarchimedeanRing_of_isModuleTopology R B
    let z := AdjoinRoot.root Q
    have hz : IsPowerBounded z := isPowerBounded_adjoinRoot_root hP.monic
    have ht : IsTopologicallyNilpotent (z ^ (n - 1) * algebraMap R B y) :=
      (hz.pow _).isTopologicallyNilpotent_mul (hy.map (continuous_algebraMap R B))
    obtain ⟨u, hu⟩ := ha
    obtain ⟨x, hx⟩ := exists_isRoot_powerBoundedSubring_of_mk_derivative_eq hP.monic hd (-u) ht (by
      simp only [P, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_mul, map_C,
        derivative_X_pow, derivative_C_mul_X, derivative_C, sub_zero,
        _root_.map_sub, _root_.map_mul, _root_.map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
        Units.val_neg,
        hu, map_neg, h, Subring.coe_subtype, z, Q, ← AdjoinRoot.algebraMap_eq]
      rw [neg_mul, mul_sub, mul_one, neg_sub]
      rw [mul_comm (AdjoinRoot.root Q ^ (n - 1)), ← mul_assoc])
    exact ⟨x, sub_eq_zero.mp (by simpa [IsRoot.def, P] using hx)⟩

end TauCeti.Huber
