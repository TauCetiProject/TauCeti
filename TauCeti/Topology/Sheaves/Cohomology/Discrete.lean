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
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.Topology.LocallyConstant.Algebra

/-!
# Degree-zero cohomology on a discrete space

On a discrete space the degree-zero cohomology of the constant sheaf is the product
of the coefficient groups indexed by the points. Over a division ring, an infinite
discrete space gives an infinite-dimensional group with the scalar action transported
from this product. This illustrates why quasicompactness matters for cohomological
finiteness.
-/

public section

namespace TopCat

open CategoryTheory Opposite TopologicalSpace

universe u

variable (X : TopCat.{u}) [DiscreteTopology X]

/-- The degree-zero cohomology of the constant sheaf with value `R` on a discrete
space is the additive group of all functions from the points to `R`. -/
noncomputable def discreteConstantSheafHZeroEquiv (R : Type u) [Ring R] :
    Sheaf.H.{u} ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of R)) 0 ≃+ (X → R) :=
  (Sheaf.H.equiv₀ _ Limits.isTerminalTop).trans
    ((asIso ((constantSheafIsoLocallyConstant X R).hom.hom.app
      (op ⊤))).addCommGroupIsoToAddEquiv.trans
      ((LocallyConstant.congrLeftₗ R (Homeomorph.Set.univ X)).trans
        (LocallyConstant.linearEquivFnOfDiscrete R)).toAddEquiv)

/-- A coordinate of the comparison is the value of the corresponding global section. -/
@[simp]
theorem discreteConstantSheafHZeroEquiv_apply (R : Type u) [Ring R]
    (z : Sheaf.H.{u} ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of R)) 0) (x : X) :
    let sectionValue : LocallyConstant (⊤ : Opens X) R :=
      (constantSheafIsoLocallyConstant X R).hom.hom.app (op ⊤)
        (Sheaf.H.equiv₀ _ Limits.isTerminalTop z)
    X.discreteConstantSheafHZeroEquiv R z x = sectionValue ⟨x, Set.mem_univ x⟩ := by
  intro sectionValue
  unfold discreteConstantSheafHZeroEquiv
  rw [AddEquiv.trans_apply]
  -- The inner AddEquiv.trans applies the hom of the isomorphism through
  -- addCommGroupIsoToAddEquiv, then the linear composite through toAddEquiv.
  -- In LinearEquiv.trans, congrLeftₗ pulls back along (Homeomorph.Set.univ X).symm,
  -- which sends x to ⟨x, Set.mem_univ x⟩. linearEquivFnOfDiscrete takes the
  -- underlying function, so evaluating at x gives the stated value.
  exact congrFun (congrFun (LocallyConstant.coe_linearEquivFnOfDiscrete (X := X) (M := R) R)
    (LocallyConstant.congrLeftₗ R (Homeomorph.Set.univ X) sectionValue)) x

/-- With the scalar action transported from functions on the points, degree-zero
cohomology of the constant sheaf on an infinite discrete space is infinite-dimensional. -/
theorem not_finiteDimensional_discreteConstantSheafHZero [Infinite X]
    (K : Type u) [DivisionRing K] :
    letI := (X.discreteConstantSheafHZeroEquiv K).module K
    ¬FiniteDimensional K (Sheaf.H.{u}
      ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of K)) 0) := by
  classical
  let e := X.discreteConstantSheafHZeroEquiv K
  let _ := e.module K
  intro h
  have : FiniteDimensional K (X → K) := (e.linearEquiv K).finiteDimensional
  exact Module.Finite.not_linearIndependent_of_infinite _
    (Pi.linearIndependent_single_one X K)

end TopCat
