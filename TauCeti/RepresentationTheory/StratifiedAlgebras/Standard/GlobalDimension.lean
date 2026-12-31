/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.GlobalDimension
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.SimpleDimension

/-!
# Global dimension and standard modules

Over a hereditary ring with nilpotent Jacobson radical, standards for any reflexive
relation have division endomorphism rings. A nonzero endomorphism lifts to a nonzero
endomorphism of the projective cover, so it acts nontrivially on the simple head.

When the standards have division endomorphism rings, their common projective
dimension bound gives a global dimension bound after adding the Krull dimension
of the label order.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R]

/-- Over a hereditary ring with nilpotent Jacobson radical, trace standards have
division endomorphism rings for every reflexive relation on the labels. -/
theorem hasDivisionStandardEnds_of_globalDimension_le_one
    {I : Type w} [r : LE I] [Std.Refl r.le] (D : LabelledCovers.{u, v} R I)
    (hd : globalDimension.{v} R ≤ 1) (hJ : IsNilpotent (Ring.jacobson R)) :
    HasDivisionStandardEnds D := by
  apply (hasDivisionStandardEnds_def D).mpr
  intro i
  have hi : i ≤ i := Std.Refl.refl i
  refine ⟨fun hz ↦ (isZero_standardQuotient_iff D i).mp hz hi, fun f hf ↦ ?_⟩
  let q := standardQuotientπ D.P i
  obtain ⟨g, hg⟩ := Projective.factors (q ≫ f) q
  have hg₀ : g ≠ 0 := fun h ↦ hf (zero_of_epi_comp q (by rw [← hg, h, zero_comp]))
  apply (isIso_iff_comp_standardHead_ne_zero D i hi f).mpr
  intro h
  have hproj : g ≫ D.projection i = 0 := by
    rw [← standardQuotientπ_standardHead D i hi, reassoc_of% hg, h, comp_zero]
  exact (D.cover i).comp_ne_zero_of_globalDimension_le_one hd hJ hg₀ hproj

namespace HasDivisionStandardEnds

variable {I : Type w} [PartialOrder I] {D : LabelledCovers.{u, v} R I}
  [IsSemiprimaryRing R] [EnoughInjectives (ModuleCat.{v} R)] {d : WithBot ℕ∞}

/-- A uniform bound for standards gives a global bound after adding the maximal
number of strict steps in the order. -/
theorem globalDimension_le_krullDim_add (h : HasDivisionStandardEnds D)
    (hd : ∀ i, projectiveDimension (standardQuotient D.P i) ≤ d) :
    globalDimension.{v} R ≤ Order.krullDim I + d := by
  rw [D.globalDimension_eq_iSup_simple]
  exact iSup_le fun i ↦ (h.projectiveDimension_simple_le i (fun j _ ↦ hd j)).trans
    (add_le_add (Order.height_le_krullDim i) le_rfl)

end HasDivisionStandardEnds

end TauCeti.StratifiedAlgebras
