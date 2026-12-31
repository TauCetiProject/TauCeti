/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Filtration.FinitePresentation
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Basic
import TauCeti.Algebra.Module.FinitePresentation

/-!
# Finite presentation of standard-filtered modules

In a prestandard stratification, the higher standard flag of each trace kernel
gives a finite set of relations for the corresponding standard quotient.
Finite presentation passes to finite flags, so the kernels themselves are
finitely presented as well.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras.IsPrestandardlyStratified

universe u v w

variable {A : Type u} [Ring A] {I : Type w} [Preorder I] {D : LabelledCovers.{u, v} A I}

/-- Each standard of a prestandard stratification is finitely presented. -/
theorem finitePresentation_standardQuotient (h : IsPrestandardlyStratified D) (i : I) :
    Module.FinitePresentation A (standardQuotient D.P i) := by
  have := Module.finitePresentation_of_projective A (D.P i)
  have := h.finite_standardKernel i
  exact Module.FinitePresentation.quotient (N := standardKernel D.P i) .of_finite

/-- In a prestandard stratification, a module with a finite standard flag is finitely
presented for any set of labels and any exact structure on the module category. -/
theorem finitePresentation_of_hasFiniteFlag_standardObjects (h : IsPrestandardlyStratified D)
    {E : ExactStructure (ModuleCat.{v} A)} {s : Set I} {M : ModuleCat.{v} A}
    (hM : E.hasFiniteFlag (standardObjects D.P s) M) :
    Module.FinitePresentation A M := by
  refine hM.finitePresentation fun X hX ↦ ?_
  obtain ⟨i, -, ⟨e⟩⟩ := (standardObjects_iff D.P).mp hX
  have := h.finitePresentation_standardQuotient i
  exact Module.FinitePresentation.of_equiv e.symm.toLinearEquiv

end TauCeti.StratifiedAlgebras.IsPrestandardlyStratified
