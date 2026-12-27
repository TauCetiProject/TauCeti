/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Induction.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Induction.Projective
public import TauCeti.RingTheory.Morita.Corner.Induction.Exact

/-!
# Exactness of cyclotomic induction

For finitely many colours, induction from `R^Λ(β)` to `R^Λ(β + ν)` is exact over any commutative
coefficient ring. Its defining bimodule `R^Λ(β + ν)e(β,ν)` is projective as a right
`R^Λ(β)`-module by the fixed-content form of Kang–Kashiwara's Theorem 4.5, so importing this
module gives finite-limit and finite-colimit preservation for `inductionFunctor` by the
instances for corner induction.

For homogeneous parameters, the same conclusion holds for `gradedInductionFunctor`: forgetting
the grading gives the ungraded induction functor, and exactness of graded modules is detected on
underlying modules. Taking `ν = Finsupp.single i 1` gives exactness of cyclotomic `Fᵢ`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Theorem 4.5 and Corollary 4.6.
-/

public section

open CategoryTheory Limits

open TauCeti.GradedModuleCat

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

universe u₁ u₂ v

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (β ν : I →₀ ℕ)
  [Fact P.IsHomogeneous]

/-- Graded cyclotomic induction is exact because its underlying functor is exact. -/
private theorem preservesFiniteLimitsAndColimits_gradedInductionFunctor :
    PreservesFiniteLimits (gradedInductionFunctor.{u₁, u₂, v} P Λ β ν) ∧
      PreservesFiniteColimits (gradedInductionFunctor.{u₁, u₂, v} P Λ β ν) :=
  preservesFiniteLimitsAndColimits_of_compToModuleCatIso
    (IsIdempotentElem.gradedInductionFunctorCompToModuleCatIso
        (isIdempotentElem_contentConcatIdempotent P Λ β.degree ν.degree β ν)
        (contentConcatIdempotent_mem_contentGradedPiece P Λ β ν)
        (contentInductionMap P Λ β.degree ν.degree β ν)
        (fun _ _ hx ↦ contentInductionMap_mem_grading P Λ β ν hx))

/-- Graded cyclotomic induction preserves finite limits, including kernels. -/
instance : PreservesFiniteLimits (gradedInductionFunctor.{u₁, u₂, v} P Λ β ν) :=
  (preservesFiniteLimitsAndColimits_gradedInductionFunctor P Λ β ν).1

/-- Graded cyclotomic induction preserves finite colimits, including cokernels. -/
instance : PreservesFiniteColimits (gradedInductionFunctor.{u₁, u₂, v} P Λ β ν) :=
  (preservesFiniteLimitsAndColimits_gradedInductionFunctor P Λ β ν).2

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
