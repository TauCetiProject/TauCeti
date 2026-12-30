/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Ext
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Kernel

/-!
# Relative projectivity of a standard quotient

The quotient of a projective by the trace of the excluded generators is projective
relative to every target admitting no maps from those generators.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} [LE I] {i : I}
  [HasExt.{t} (ModuleCat.{v} R)] {N : ModuleCat.{v} R}

/-- First extensions from the standard quotient of a projective vanish into any
target orthogonal to the excluded generators. -/
theorem ext_standardQuotient_eq_zero_of_hom_eq_zero {P : I → ModuleCat.{v} R}
    [Projective (P i)] (hN : ∀ k, ¬ k ≤ i → ∀ f : P k ⟶ N, f = 0)
    (x : Ext.{t} (standardQuotient P i) N 1) : x = 0 :=
  (standardKernel P i).shortExact_quotientShortComplex.ext_eq_zero_of_exists_f_comp_eq
    (fun f ↦ ⟨0, comp_zero.trans (standardKernel_hom_eq_zero hN f).symm⟩) x

/-- First extensions from the standard at `i` vanish into any module supported on
the lower set of `i`. -/
theorem ext_standardQuotient_eq_zero_of_supportedOn {D : LabelledCovers.{u, v} R I}
    (hN : D.supportedOn {k | k ≤ i} N)
    (x : Ext.{t} (standardQuotient D.P i) N 1) : x = 0 :=
  ext_standardQuotient_eq_zero_of_hom_eq_zero ((D.supportedOn_iff _ _).mp hN) x

end TauCeti.StratifiedAlgebras
