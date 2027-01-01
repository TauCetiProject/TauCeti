/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Projective
public import TauCeti.RingTheory.Flat.Balanced.Basic

import Mathlib.Algebra.Module.Shrink
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Factorization
import TauCeti.RingTheory.Flat.Balanced.Closure
import TauCeti.RingTheory.Flat.Balanced.SingleObj

/-!
# Projective and flat modules over a ring

Over an arbitrary ring `A`, every projective left module is flat
(`TauCeti.Module.BalancedFlat.of_projective`), and a finitely presented left module is flat
exactly when it is projective (`TauCeti.Module.BalancedFlat.projective_of_finitePresentation`,
`TauCeti.Module.balancedFlat_iff_projective_of_finitePresentation`).

The second statement is deduced from the corresponding statement for modules over the one-object
category `SingleObj Aᵐᵒᵖ`, `TauCeti.ModCat.Flat.projective_of_isFinitelyPresentedFunctor`, through
the equivalence `TauCeti.moduleCatEquivModCat A`. It identifies flatness
(`TauCeti.Module.balancedFlat_iff_flat_singleObj`), projectivity
(`TauCeti.Module.projective_iff_projective_singleObj`) and finite presentation
(`ModuleCat.isFinitelyPresentedFunctor_moduleCatEquivModCat_iff`). That comparison concerns modules
in the universe of `A`, so a finitely presented module, being small, is first replaced by its
`Shrink`. A projective module in an arbitrary universe is a retract of a free module, and is flat
by the closure of flat modules under direct sums (`TauCeti.Module.BalancedFlat.directSum`), deduced
from the same property over `SingleObj Aᵐᵒᵖ`, and under retracts
(`TauCeti.Module.BalancedFlat.of_retract`), which follows from the equational criterion.

## Main results

* `TauCeti.Module.BalancedFlat.of_projective`: a projective module is flat.
* `TauCeti.Module.BalancedFlat.projective_of_finitePresentation`: a finitely presented flat module
  is projective.
* `TauCeti.Module.balancedFlat_iff_projective_of_finitePresentation`: a finitely presented
  module is flat if and only if it is projective.

## References

* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  Proposition (4.3), p. 123, and Theorem (4.30), p. 133, for right modules over any ring.
-/

public section

universe v u

open CategoryTheory
open scoped DirectSum

namespace TauCeti.Module

variable {A : Type u} [Ring A] {M : Type v} [AddCommGroup M] [Module A M]

namespace BalancedFlat

/-- A projective module is flat. -/
instance of_projective [Module.Projective A M] : BalancedFlat A M := by
  classical
  -- `M` is a retract of the free module `M →₀ A`, a direct sum of copies of `A`.
  obtain ⟨s, hs⟩ := Module.projective_def'.1 ‹Module.Projective A M›
  have : BalancedFlat A (M →₀ A) :=
    of_linearEquiv (M := ⨁ _ : M, A) (finsuppLequivDFinsupp A)
  exact of_retract s (Finsupp.linearCombination A id) hs

/-- A finitely presented flat module is projective. -/
theorem projective_of_finitePresentation [BalancedFlat A M] [Module.FinitePresentation A M] :
    Module.Projective A M := by
  -- Replace `M` by a linearly equivalent module in the universe of `A`.
  have : Small.{u} M := Module.Finite.small A M
  let e : Shrink.{u} M ≃ₗ[A] M := Shrink.linearEquiv A M
  have : Module.FinitePresentation A (Shrink.{u} M) := .of_equiv e.symm
  have : BalancedFlat A (Shrink.{u} M) := of_linearEquiv e
  let F := (moduleCatEquivModCat A).functor.obj (ModuleCat.of A (Shrink.{u} M))
  have : F.Flat := balancedFlat_iff_flat_singleObj.1 inferInstance
  have hF : IsFinitelyPresentedFunctor F.obj :=
    (ModuleCat.isFinitelyPresentedFunctor_moduleCatEquivModCat_iff _).2 inferInstance
  have : Module.Projective A (Shrink.{u} M) :=
    projective_iff_projective_singleObj.2 (ModCat.Flat.projective_of_isFinitelyPresentedFunctor hF)
  exact .of_equiv' e

end BalancedFlat

/-- A finitely presented module is flat if and only if it is projective. -/
theorem balancedFlat_iff_projective_of_finitePresentation [Module.FinitePresentation A M] :
    BalancedFlat A M ↔ Module.Projective A M :=
  ⟨fun _ ↦ BalancedFlat.projective_of_finitePresentation, fun _ ↦ inferInstance⟩

end TauCeti.Module
