/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Comparison
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Hom
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Maps from standards to costandards

For a family of injective envelopes, all maps vanish between distinct strata
of a preorder. If the order is partial and the standards have division endomorphism
rings, the diagonal Hom group is additively equivalent to the endomorphisms of the simple.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {E : I → ModuleCat.{v} R}

variable {D : LabelledCovers.{u, v} R I} {ι : ∀ i, D.L i ⟶ E i} {i j : I}

/-- A standard has no nonzero maps to a costandard in another stratum.
If the source label is allowed in the costandard, an essential embedding at the
target suffices. Otherwise only the source needs an injective containing its simple. -/
theorem hom_standardQuotient_costandard_eq_zero [LE I] (D : LabelledCovers.{u, v} R I)
    (hι : i ≤ j → ∃ t : D.L j ⟶ E j, IsEssentialMono t)
    (hu : ¬ i ≤ j → ∃ u : D.L i ⟶ E i, Mono u)
    (hE : ¬ i ≤ j → Injective (E i)) (hne : ¬ (i ≤ j ∧ j ≤ i))
    (f : standardQuotient D.P i ⟶ costandard E j) : f = 0 := by
  by_cases hij : i ≤ j
  · obtain ⟨t, ht⟩ := hι hij
    exact Limits.zero_of_comp_mono (costandardι E j)
      (D.hom_eq_zero_of_supportedOn ht (supportedOn_standardQuotient D i)
        (fun hji ↦ hne ⟨hij, hji⟩) _)
  · obtain ⟨u, hu⟩ := hu hij
    have := hE hij
    apply (Limits.comp_eq_zero_iff_of_epi (standardQuotientπ D.P i)).mp
    exact hom_costandard_eq_zero_of_mono D u hij _

namespace HasDivisionStandardEnds

variable [PartialOrder I] [∀ i, Injective (E i)]

/-- The diagonal Hom group is additively equivalent to the endomorphisms
of the simple. -/
noncomputable def standardCostandardHomEquiv (hd : HasDivisionStandardEnds D)
    (hι : ∀ k, IsEssentialMono (ι k)) (i : I) :
    (standardQuotient D.P i ⟶ costandard E i) ≃+ (D.L i ⟶ D.L i) :=
  have := (hι i).mono
  (Linear.homCongr ℤ (Iso.refl _) (hd.properCostandardIsoCostandard hι i).symm).toAddEquiv.trans
    (standardProperCostandardHomEquiv ι i)

/-- The inverse is composition with the head projection and the socle inclusion. -/
@[simp]
theorem standardCostandardHomEquiv_symm_apply (hd : HasDivisionStandardEnds D)
    (hι : ∀ k, IsEssentialMono (ι k)) (a : D.L i ⟶ D.L i) :
    (hd.standardCostandardHomEquiv hι i).symm a =
      standardHead D i le_rfl ≫ a ≫
        costandardLift E i (ι i) (socle_comp_eq_zero_of_not_le hι i) := by
  simp [standardCostandardHomEquiv, Linear.homCongr_symm_apply]

/-- The head and socle recover the map corresponding to its simple endomorphism. -/
@[reassoc (attr := simp)]
theorem standardHead_comp_standardCostandardHomEquiv_comp (hd : HasDivisionStandardEnds D)
    (hι : ∀ k, IsEssentialMono (ι k)) (f : standardQuotient D.P i ⟶ costandard E i) :
    standardHead D i le_rfl ≫ hd.standardCostandardHomEquiv hι i f ≫
      costandardLift E i (ι i) (socle_comp_eq_zero_of_not_le hι i) = f := by
  rw [← hd.standardCostandardHomEquiv_symm_apply hι, AddEquiv.symm_apply_apply]

end HasDivisionStandardEnds

end TauCeti.StratifiedAlgebras
