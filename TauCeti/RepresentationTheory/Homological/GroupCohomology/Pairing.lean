/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.UniversalCoefficient
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree

/-!
# Pairing characters with group homology

For trivial coefficients, evaluation of a degree-one class on a bar generator agrees with
evaluation of the corresponding additive character. This lets us read the sign of a comparison
on cohomology from its value on loop classes in homology.
-/

public section

open CategoryTheory Finsupp

universe u

namespace groupCohomology

variable {k G N : Type u} [CommRing k] [Group G] [AddCommGroup N] [Module k N]

/-- The pairing of a degree-one class with the bar cycle `r [g]` is `r` times the value
of its character at `g`. -/
@[simp]
theorem cohomologyEvaluation_H1π_single (x : groupCohomology (Rep.trivial k G N) 1)
    (g : G) (r : k) :
    cohomologyEvaluation k G N 1 x
        (groupHomology.H1π (Rep.trivial k G k)
          ((groupHomology.cycles₁IsoOfIsTrivial (Rep.trivial k G k)).inv (single g r))) =
      r • ((H1IsoOfIsTrivial (Rep.trivial k G N)).hom x (Additive.ofMul g) : N) := by
  induction x using H1_induction_on with
  | h f =>
    rw [H1IsoOfIsTrivial_H1π_apply_apply, H1π, groupHomology.H1π]
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, cohomologyEvaluation_π_π]
    rw [groupHomology.isoCycles₁_inv_comp_iCycles_apply, isoCocycles₁_inv_comp_iCocycles_apply]
    -- The inclusions of the concrete cycles and cocycles are subtype projections.
    simp only [groupHomology.chainsIso₁, LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom,
      domLCongr_symm, LinearEquiv.coe_toLinearMap]
    erw [domLCongr_single (i := g) (m := (r : Rep.trivial k G k)), sum_single_index (by simp)]
    -- The inverse of cochainsIso₁ reads a one-entry tuple at its unique entry.
    rfl

end groupCohomology
