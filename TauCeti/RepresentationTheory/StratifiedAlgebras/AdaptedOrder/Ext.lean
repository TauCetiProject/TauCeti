/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Criterion
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Ext

/-!
# First extensions between standards for an adapted preorder

Nonzero first extensions strictly increase the label, even without filtrations
of the projective covers.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} [r : Preorder I]
  {D : LabelledCovers.{u, v} R I} {i j : I}

/-- For an adapted preorder the kernel at a label has no maps to a standard
unless its label is strictly higher. -/
theorem IsAdapted.hom_standardKernel_standardQuotient_eq_zero (h : IsAdapted D) (hij : ¬ i < j)
    (f : ModuleCat.of R (standardKernel D.P i) ⟶ standardQuotient D.P j) : f = 0 := by
  have hk := (isIso_pseudostandardComparison_iff D.P i).mp
    (h.isIso_pseudostandardComparison i)
  revert f
  rw [← hk]
  refine @standardKernel_hom_eq_zero R _ I (LE.ofLT I) D.P i (standardQuotient D.P j) ?_
  intro k hk
  rw [LE.ofLT_le_iff, not_not] at hk
  exact hom_standardQuotient_eq_zero D.P j k (fun hkj ↦ hij (lt_of_lt_of_le hk hkj))

/-- Nonzero first extensions between standards strictly increase the label
for any adapted preorder, even without projective flags. -/
theorem IsAdapted.ext_standardQuotient_eq_zero [HasExt.{t} (ModuleCat.{v} R)]
    (h : IsAdapted D) (hij : ¬ i < j)
    (x : Ext.{t} (standardQuotient D.P i) (standardQuotient D.P j) 1) : x = 0 :=
  (ext_standardQuotient_eq_zero_iff D.P hij).mpr
    (h.hom_standardKernel_standardQuotient_eq_zero hij) x

end TauCeti.StratifiedAlgebras
