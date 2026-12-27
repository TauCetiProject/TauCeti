/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Topology.Sheaves.Cohomology.Instances
public import TauCeti.Topology.Sheaves.LocallyConstant.ConstantSheaf
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Topology.Compactness.Compact

/-!
# Degree-zero cohomology on a discrete space

On a discrete space the degree-zero cohomology of the constant sheaf is the product
of the coefficient groups indexed by the points. With a finite field as coefficients,
an infinite discrete space gives an infinite-dimensional product. This is the ordinary
sheaf calculation for the disjoint union of points in the Tau Ceti roadmap,
DiamondSixOperations, S6.2.
-/

public section

namespace TauCeti.Topology

open CategoryTheory Opposite TopologicalSpace

universe u

variable (X : TopCat.{u}) [DiscreteTopology X]

/-- The degree-zero cohomology of the constant sheaf with value `R` on a discrete
space is the additive group of all functions from the points to `R`. -/
noncomputable def discreteConstantSheafHZeroEquiv (R : Type u) [Ring R] :
    Sheaf.H.{u} ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of R)) 0 ≃+ (X → R) := by
  let e := (TopCat.constantSheafIsoLocallyConstant X R).hom.hom.app (op ⊤)
  let a := AddEquiv.ofBijective e.hom (ConcreteCategory.bijective_of_isIso e)
  refine (Sheaf.H.equiv₀ _ Limits.isTerminalTop).trans (a.trans ?_)
  -- Evaluation at the top open gives locally constant functions on its subtype.
  change LocallyConstant (⊤ : Opens X) R ≃+ (X → R)
  exact {
    toFun := fun f x ↦ f ⟨x, trivial⟩
    invFun := fun g ↦ ⟨fun x ↦ g x.val, IsLocallyConstant.of_discrete _⟩
    left_inv := fun f ↦ LocallyConstant.ext fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl }

/-- An infinite discrete union of points is noncompact. Its constant sheaf with
coefficients in a finite field `K` has infinite-dimensional degree-zero cohomology
under the product identification `discreteConstantSheafHZeroEquiv`. -/
theorem infiniteDiscreteConstantSheafHZero [Infinite X] (K : Type u) [Field K] [Finite K] :
    ¬IsCompact (Set.univ : Set X) ∧ ¬FiniteDimensional K (X → K) := by
  refine ⟨fun h ↦ Set.infinite_univ h.finite_of_discrete, ?_⟩
  intro h
  have := Module.finite_of_finite (R := K) (M := X → K)
  exact not_finite (X → K)

end TauCeti.Topology

