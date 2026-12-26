/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.GroupDifferential
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Comparison from group cohomology in degrees one and two

Evaluation on commuting elements gives maps from the ordinary group
cohomology groups to the Koszul cohomology of their differences. These
are defined for any group and do not require the elements to generate it.
-/

public section

noncomputable section

open Function groupCohomology

universe u

namespace TauCeti

variable {R G : Type u} [CommRing R] [Group G] {ι : Type*} [LinearOrder ι]
  (V : Rep R G) (g : ι → G) (hg : Pairwise (Commute on g))

local notation "D" => koszulGroupDifference V g
local notation "Z" => koszulCocycles D
local notation "B" => koszulCoboundaries D

private lemma surjective_H1π : Function.Surjective (H1π V).hom :=
  fun a ↦ H1_induction_on a fun b ↦ ⟨b, rfl⟩

private def evalOneCycles : cocycles₁ V →ₗ[R] Z 1 :=
  ((koszulEvalOne R g).comp (cocycles₁ V).subtype).codRestrict _
    (koszulEvalOne_cocycle V g hg)

/-- Evaluation of crossed homomorphisms on commuting group elements. -/
def koszulComparisonH1 : H1 V →ₗ[R] Z 1 ⧸ (B 1).comap (Z 1).subtype :=
  LinearMap.liftOfSurjective (surjective_H1π V)
    ⟨((B 1).comap (Z 1).subtype).mkQ ∘ₗ evalOneCycles V g hg, by
      intro a ha
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact koszulEvalOne_boundary V g ((H1π_eq_zero_iff a).mp ha)⟩

theorem koszulComparisonH1_π (a : cocycles₁ V) :
    koszulComparisonH1 V g hg (H1π V a) =
      Submodule.Quotient.mk (⟨koszulEvalOne R g a.val, koszulEvalOne_cocycle V g hg a⟩ :
        Z 1) := by
  change koszulComparisonH1 V g hg ((H1π V).hom a) = _
  rw [koszulComparisonH1, LinearMap.equivOfSurjective_apply]
  rfl

private lemma surjective_H2π : Function.Surjective (H2π V).hom :=
  fun a ↦ H2_induction_on a fun b ↦ ⟨b, rfl⟩

private def evalTwoCycles : cocycles₂ V →ₗ[R] Z 2 :=
  ((koszulEvalTwo R g).comp (cocycles₂ V).subtype).codRestrict _
    (koszulEvalTwo_cocycle V g hg)

/-- Alternating evaluation of two-cocycles on commuting group elements. -/
def koszulComparisonH2 : H2 V →ₗ[R] Z 2 ⧸ (B 2).comap (Z 2).subtype :=
  LinearMap.liftOfSurjective (surjective_H2π V)
    ⟨((B 2).comap (Z 2).subtype).mkQ ∘ₗ evalTwoCycles V g hg, by
      intro a ha
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact koszulEvalTwo_boundary V g hg ((H2π_eq_zero_iff a).mp ha)⟩

theorem koszulComparisonH2_π (a : cocycles₂ V) :
    koszulComparisonH2 V g hg (H2π V a) =
      Submodule.Quotient.mk (⟨koszulEvalTwo R g a.val, koszulEvalTwo_cocycle V g hg a⟩ :
        Z 2) := by
  change koszulComparisonH2 V g hg ((H2π V).hom a) = _
  rw [koszulComparisonH2, LinearMap.equivOfSurjective_apply]
  rfl

end TauCeti
