/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Basic
import TauCeti.Algebra.Module.FinitePresentation

/-!
# Finite presentation of standard-filtered modules

The higher standard flag of each trace kernel gives a finite set of relations for
the corresponding standard quotient. Finite presentation passes to extensions, so
the kernels themselves are finitely presented as well.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras.IsPrestandardlyStratified

universe u v w

variable {A : Type u} [Ring A] {I : Type w} [Preorder I] {D : LabelledCovers.{u, v} A I}

/-- Each standard is the quotient of a finite projective by a finitely generated kernel. -/
theorem finitePresentation_standardQuotient (h : IsPrestandardlyStratified D) (i : I) :
    Module.FinitePresentation A (standardQuotient D.P i) := by
  have := Module.finitePresentation_of_projective A (D.P i)
  have := h.finite_standardKernel i
  exact Module.FinitePresentation.quotient (N := standardKernel D.P i) .of_finite

/-- A module with a finite standard flag is finitely presented for any set of labels. -/
theorem finitePresentation_of_hasFiniteFlag_standardObjects (h : IsPrestandardlyStratified D)
    {s : Set I} {M : ModuleCat.{v} A}
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P s) M) :
    Module.FinitePresentation A M := by
  refine hM.induction_on (motive := fun X : ModuleCat.{v} A ↦ Module.FinitePresentation A X) ?_ ?_
  · intro Z hZ
    have := ModuleCat.isZero_iff_subsingleton.mp hZ
    infer_instance
  · intro S hS h₁ h₃
    obtain ⟨i, -, ⟨e⟩⟩ := (standardObjects_iff D.P).mp h₃
    have := h.finitePresentation_standardQuotient i
    have := Module.FinitePresentation.of_equiv e.symm.toLinearEquiv
    rw [ExactStructure.abelian_conflation] at hS
    exact Module.FinitePresentation.of_exact hS.moduleCat_injective_f
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact)
      hS.moduleCat_surjective_g

end TauCeti.StratifiedAlgebras.IsPrestandardlyStratified
