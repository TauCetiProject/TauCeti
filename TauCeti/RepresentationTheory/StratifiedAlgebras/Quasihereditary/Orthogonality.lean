/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Quasihereditary.Comparison
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.FilteredOrthogonality
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Orthogonality for a quasihereditary order

The division condition on standard endomorphisms suffices for the Hom
calculation and for replacing proper costandards by ordinary costandards
in flags. The standard kernel flags then give the positive Ext vanishing.
The diagonal Hom group is expressed using the simple endomorphisms, so no
splitness assumption is needed.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} {E : I → ModuleCat.{v} R}

/-- Costandards with labels in a given set, up to isomorphism. -/
abbrev costandardObjects [LE I] (E : I → ModuleCat.{v} R) (s : Set I) :
    ObjectProperty (ModuleCat.{v} R) :=
  (ObjectProperty.ofObj fun j : s ↦ costandard E j).isoClosure

variable [PartialOrder I] {D : LabelledCovers.{u, v} R I}
  {ι : ∀ i, D.L i ⟶ E i} [∀ i, Injective (E i)] {i j : I}

namespace HasDivisionStandardEnds

/-- The canonical identification inside the chosen envelope. -/
noncomputable def properCostandardIsoCostandard (hd : HasDivisionStandardEnds D)
    (hι : ∀ k, IsEssentialMono (ι k)) (i : I) :
    properCostandard ι i ≅ costandard E i := by
  let := hd.isIso_properCostandardToCostandard hι i
  exact asIso (properCostandardToCostandard (socle_comp_eq_zero_of_not_le hι i))

/-- The identification is the comparison inclusion. -/
@[simp]
theorem properCostandardIsoCostandard_hom (hd : HasDivisionStandardEnds D)
    (hι : ∀ k, IsEssentialMono (ι k)) (i : I) :
    (hd.properCostandardIsoCostandard hι i).hom =
      properCostandardToCostandard (socle_comp_eq_zero_of_not_le hι i) :=
  by rfl

/-- The ordinary and proper costandard factor classes agree on every set of labels. -/
theorem properCostandardObjects_eq_costandardObjects (hd : HasDivisionStandardEnds D)
    (hι : ∀ k, IsEssentialMono (ι k)) (s : Set I) :
    properCostandardObjects ι s = costandardObjects E s := by
  apply le_antisymm
  · rw [properCostandardObjects, ObjectProperty.isoClosure_le_iff, ObjectProperty.ofObj_le_iff]
    intro j
    exact (costandardObjects E s).prop_of_iso (hd.properCostandardIsoCostandard hι j).symm
      ((ObjectProperty.ofObj fun k : s ↦ costandard E k).le_isoClosure _ ⟨j⟩)
  · rw [costandardObjects, ObjectProperty.isoClosure_le_iff, ObjectProperty.ofObj_le_iff]
    intro j
    exact (properCostandardObjects ι s).prop_of_iso (hd.properCostandardIsoCostandard hι j)
      ((ObjectProperty.ofObj fun k : s ↦ properCostandard ι k).le_isoClosure _ ⟨j⟩)

/-- Off-diagonal Hom vanishing for the ordinary costandards. -/
theorem hom_standardQuotient_costandard_eq_zero (hd : HasDivisionStandardEnds D)
    (hι : ∀ k, IsEssentialMono (ι k)) (hne : i ≠ j)
    (f : standardQuotient D.P i ⟶ costandard E j) : f = 0 :=
  Limits.zero_of_comp_mono (hd.properCostandardIsoCostandard hι j).inv
    (hom_standardQuotient_properCostandard_eq_zero hι hne _)

/-- The diagonal Hom group is additively equivalent to the endomorphisms
of the simple. -/
noncomputable def standardCostandardHomEquiv (hd : HasDivisionStandardEnds D)
    (hι : ∀ k, IsEssentialMono (ι k)) (i : I) :
    (standardQuotient D.P i ⟶ costandard E i) ≃+ (D.L i ⟶ D.L i) :=
  (Linear.homCongr ℤ (Iso.refl _) (hd.properCostandardIsoCostandard hι i).symm).toAddEquiv.trans
    (standardProperCostandardHomEquiv (hι i))

/-- The inverse is composition with the head projection and the socle inclusion. -/
@[simp]
theorem standardCostandardHomEquiv_symm_apply (hd : HasDivisionStandardEnds D)
    (hι : ∀ k, IsEssentialMono (ι k)) (a : D.L i ⟶ D.L i) :
    (hd.standardCostandardHomEquiv hι i).symm a =
      standardHead D i le_rfl ≫ a ≫
        costandardLift E i (ι i) (socle_comp_eq_zero_of_not_le hι i) := by
  simp [standardCostandardHomEquiv, Linear.homCongr_symm_apply]

end HasDivisionStandardEnds

namespace IsQuasihereditary

variable [HasExt.{t} (ModuleCat.{v} R)]

/-- Standards and costandards for a quasihereditary order are orthogonal
in every positive degree. -/
theorem ext_standardQuotient_costandard_eq_zero (h : IsQuasihereditary D)
    (hι : ∀ k, IsEssentialMono (ι k)) {n : ℕ}
    (x : Ext.{t} (standardQuotient D.P i) (costandard E j) (n + 1)) : x = 0 := by
  obtain ⟨hs, hd⟩ := (isQuasihereditary_def D).mp h
  let e := (hd.properCostandardIsoCostandard hι j).symm
  exact (extAddEquivOfIso (Iso.refl _) e _).map_eq_zero_iff.mp
    (hs.ext_standardQuotient_properCostandard_eq_zero hι _)

/-- Positive Ext vanishing between standard and costandard flags for
a quasihereditary order, with arbitrary restrictions on the labels. -/
theorem ext_standardFlags_costandardFlags_eq_zero (h : IsQuasihereditary D)
    (hι : ∀ k, IsEssentialMono (ι k)) {M N : ModuleCat.{v} R} {s r : Set I}
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P s) M)
    (hN : (ExactStructure.abelian _).hasFiniteFlag (costandardObjects E r) N)
    {n : ℕ} (x : Ext.{t} M N (n + 1)) : x = 0 := by
  obtain ⟨hs, hd⟩ := (isQuasihereditary_def D).mp h
  rw [← hd.properCostandardObjects_eq_costandardObjects hι] at hN
  exact hs.ext_standardFlags_properCostandardFlags_eq_zero hι hM hN x

end IsQuasihereditary

end TauCeti.StratifiedAlgebras
