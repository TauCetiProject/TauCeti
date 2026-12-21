/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Ext
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Support

/-!
# Relative projectivity of a standard quotient

The trace argument of `not_le_of_standardKernel_hom_ne_zero` applies to every
target supported on the allowed labels, not just simples. Consequently the
standard quotient is projective relative to these targets. Only the relation
selecting the allowed labels is needed.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} [LE I] {D : LabelledCovers.{u, v} R I}
  [HasExt.{t} (ModuleCat.{v} R)] {i : I}

/-- The projective presentation has a trace kernel, so a standard is projective
relative to modules supported on its own lower set. -/
theorem ext_standardQuotient_eq_zero_of_supportedOn {N : ModuleCat.{v} R}
    (hN : D.supportedOn {k | k ≤ i} N)
    (x : Ext.{t} (standardQuotient D.P i) N 1) : x = 0 := by
  have hS := (standardKernel D.P i).shortExact_quotientShortComplex
  refine hS.ext_eq_zero_of_exists_f_comp_eq (fun f ↦ ⟨0, ?_⟩) x
  rw [comp_zero]
  let P := fun k : {k // ¬ k ≤ i} ↦ D.P k
  have h := Module.traceFamily_le_ker_of_hom_eq_zero P _ N
    (fun k ↦ (D.supportedOn_iff _ _).mp hN k k.property) f
  symm
  apply ModuleCat.hom_ext
  exact LinearMap.ker_eq_top.mp (top_unique
    ((Module.traceFamily_traceFamily R (fun k ↦ ↥(P k)) (D.P i)).ge.trans h))

end TauCeti.StratifiedAlgebras
