/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Support
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Comparison
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperStandard.Comparison
import TauCeti.CategoryTheory.Abelian.Injective.SimpleSocle
import TauCeti.CategoryTheory.Abelian.SimpleDetection

/-!
# Proper costandards from proper standards

If every standard in one stratum is proper, so is every costandard in that stratum.
Indeed, maps from a standard to an envelope in its stratum then factor through
the head and socle. The envelopes and projective covers detect the same simple
subquotients, so these maps detect any obstruction to properness on the costandard side.

For a partial order, division endomorphisms of the standards therefore suffice.
Neither finite length nor a flag condition is needed.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {D : LabelledCovers.{u, v} R I}
  {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i} (hι : ∀ i, IsEssentialMono (ι i))

section Preorder

variable [Preorder I] {i j : I}

/-- If the standard at a label is proper, every map from it to an essential extension
of a simple outside its strict lower set factors through the head and the simple socle. -/
theorem exists_standardHead_comp_socle_of_isIso_properStandardπ
    (hi : IsEssentialMono (ι i)) (hj : IsIso (properStandardπ D j)) (hij : ¬ i < j)
    (g : standardQuotient D.P j ⟶ E i) :
    ∃ a : D.L j ⟶ D.L i, g = standardHead D j le_rfl ≫ a ≫ ι i := by
  have hs := (isIso_properStandardπ_iff_supportedOn_jacobson D j).mp hj
  rw [← ker_standardHead D j le_rfl] at hs
  have hk : kernel.ι (standardHead D j le_rfl) ≫ g = 0 := by
    rw [← ModuleCat.kernelIsoKer_hom_ker_subtype, Category.assoc]
    rw [D.hom_eq_zero_of_supportedOn hi hs hij
      (ModuleCat.ofHom (LinearMap.ker (standardHead D j le_rfl).hom).subtype ≫ g), comp_zero]
  let b := Abelian.epiDesc (standardHead D j le_rfl) g hk
  refine ⟨hi.simpleSocleHom (𝟙 _) b, ?_⟩
  rw [hi.simpleSocleHom_comp, Category.id_comp]
  exact (Abelian.comp_epiDesc _ _ hk).symm

variable [∀ i, Injective (E i)]

include hι in
/-- Properness of all standards in one stratum implies properness of the costandard
at each of its labels, including for a preorder with ties. -/
theorem isIso_properCostandardToCostandard_of_isIso_properStandardπ
    (h : ∀ j, j ≤ i → i ≤ j → IsIso (properStandardπ D j)) :
    IsIso (properCostandardToCostandard (socle_comp_eq_zero_of_not_le hι i)) := by
  apply isIso_properCostandardToCostandard_of_forall_costandardι_comp_eq_zero
  intro j hj f hf
  by_cases hji : j ≤ i
  · have hij := not_lt_iff_le_imp_ge.mp hj hji
    by_contra hn
    obtain ⟨b, hb⟩ := (hι j).exists_ne_zero_of_epi (D.projection j)
      (image_ne_zero_of_ne_zero hn)
    obtain ⟨t, ht⟩ := Projective.factors b (factorThruImage (costandardι E i ≫ f))
    apply hb
    apply zero_of_comp_mono (image.ι (costandardι E i ≫ f))
    rw [← ht, Category.assoc, image.fac]
    have hs := (D.supportedOn_le_supportedOn_iff {k | k ≤ i} {k | k ≤ j}).2
      (fun _ hk ↦ le_trans hk hij) _ (supportedOn_costandard hι i)
    let g := standardQuotientLift D.P j _ ((D.supportedOn_iff _ _).1 hs) t
    have hg : standardQuotientπ D.P j ≫ g = t := standardQuotientπ_lift _ _ _ _ _
    obtain ⟨a, ha⟩ := exists_standardHead_comp_socle_of_isIso_properStandardπ
      (hι i) (h j hji hij) (not_lt_of_ge hji) (g ≫ costandardι E i)
    rw [← hg, Category.assoc, ← Category.assoc g, ha]
    simp only [Category.assoc, hf, comp_zero]
  · exact costandardι_comp_eq_zero E i hji f

end Preorder

/-- In a partial order, division endomorphisms of standards identify the proper
costandards with the ordinary costandards, without assuming quasiheredity. -/
theorem HasDivisionStandardEnds.isIso_properCostandardToCostandard
    [PartialOrder I] [∀ i, Injective (E i)] (hd : HasDivisionStandardEnds D)
    (hι : ∀ i, IsEssentialMono (ι i)) (i : I) :
    IsIso (properCostandardToCostandard (socle_comp_eq_zero_of_not_le hι i)) :=
  isIso_properCostandardToCostandard_of_isIso_properStandardπ hι fun j _ _ ↦
    (hasDivisionStandardEnds_iff_isIso_properStandardπ D).mp hd j

variable [PartialOrder I] [∀ i, Injective (E i)]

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

end HasDivisionStandardEnds

end TauCeti.StratifiedAlgebras
