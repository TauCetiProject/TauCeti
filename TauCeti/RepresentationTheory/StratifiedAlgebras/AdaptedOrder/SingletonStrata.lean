/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Essential
public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Orthogonality
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Comparison
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Essential
import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Standard.Hom

/-!
# The essential order for singleton strata

For an adapted partial order, maps from a standard-filtered module detect
the same labels for proper and ordinary costandards. The comparison
on projective covers for a standard stratification is in `Prestandard.StratumMinimality`.

Division endomorphism rings identify the costandards themselves
even without standard stratification. This gives the essential relation on
individual labels.

## References

* V. Mazorchuk and E. Persson Westin,
  *Essential orders on stratified algebras with duality and S-subcategories in 𝒪*,
  [preprint](https://arxiv.org/abs/2011.11492), J. Pure Appl. Algebra 226 (2022),
  §2.2, for the two support conditions.
* T. Conde and J. Külshammer, *Exact Borel subalgebras, idempotent quotients
  and idempotent subalgebras*, [Definition 2.5](https://doi.org/10.1007/s00209-026-04005-8),
  for the essential order on individual labels.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Relation

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {I : Type w}
variable {R : Type u} [Ring R] {D : LabelledCovers.{u, v} R I}
  {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i}

/-- If proper and ordinary costandards have the same support at every label,
the essential relation on singleton strata agrees with the ordinary one. -/
theorem stratumEssentialLE_id_of_same_support [LE I] [LT I]
    (h : ∀ i j, (∃ f : D.P i ⟶ properCostandard ι j, f ≠ 0) ↔
      ∃ f : D.P i ⟶ costandard E j, f ≠ 0) :
    stratumEssentialLE D ι id = essentialLE D E := by
  funext a b
  rw [stratumEssentialLE_def, essentialLE_def, map_id_id]
  apply congrArg (fun r ↦ ReflTransGen r a b)
  funext i j
  exact propext (or_congr Iff.rfl (h i j))

variable [PartialOrder I] [∀ i, Injective (E i)]

/-- Division endomorphisms of standards identify the relation on singleton
strata with the one defined using ordinary costandards. -/
theorem HasDivisionStandardEnds.stratumEssentialLE_id (hd : HasDivisionStandardEnds D)
    (hι : ∀ i, IsEssentialMono (ι i)) : stratumEssentialLE D ι id = essentialLE D E := by
  refine stratumEssentialLE_id_of_same_support fun i j ↦ ?_
  rw [← nontrivial_iff_exists_ne, ← nontrivial_iff_exists_ne]
  exact ((Iso.refl (D.P i)).homCongr (hd.properCostandardIsoCostandard hι j)).nontrivial_congr

/-- On a standard flag for any exact structure, a nonzero map to a costandard
exists precisely when there is one to its proper costandard. -/
theorem IsAdapted.exists_hom_properCostandard_ne_zero_iff (h : IsAdapted D)
    (hι : ∀ i, IsEssentialMono (ι i)) {B : ExactStructure (ModuleCat.{v} R)}
    {s : Set I} {M : ModuleCat.{v} R} (hM : B.hasFiniteFlag (standardObjects D.P s) M)
    (j : I) : (∃ f : M ⟶ properCostandard ι j, f ≠ 0) ↔ ∃ f : M ⟶ costandard E j, f ≠ 0 := by
  constructor
  · rintro ⟨f, hf⟩
    let m := properCostandardToCostandard (socle_comp_eq_zero_of_not_le hι j)
    exact ⟨f ≫ m, fun hz ↦ hf (zero_of_comp_mono m hz)⟩
  contrapose!
  let := HasExt.standard (ModuleCat.{v} R)
  refine hM.induction_on (motive := fun X ↦
    (∀ f : X ⟶ properCostandard ι j, f = 0) → ∀ g : X ⟶ costandard E j, g = 0)
    (fun hX _ g ↦ hX.eq_of_src g 0) ?_
  intro S hS ih h₃ hz g
  obtain ⟨k, _, ⟨e⟩⟩ := (standardObjects_iff D.P).mp h₃
  have hs := B.shortExact_of_conflation hS
  -- The last factor cannot have label j, by the map through its simple head.
  have hkj : k ≠ j := by
    rintro rfl
    have := hs.epi_g
    have := (hι k).mono
    exact Simple.not_isZero _ (IsZero.of_mono_eq_zero (properCostandardSocle ι k)
      (zero_of_epi_comp (S.g ≫ e.hom ≫ standardHead D k le_rfl) (hz _)))
  -- Maps to the proper costandard extend from the preceding stage.
  have hf : S.f ≫ g = 0 := by
    refine ih ?_ _
    intro f
    obtain ⟨u, hu⟩ := hs.exists_f_comp_eq_of_ext_eq_zero
      (ext_eq_zero_of_iso e (h.ext_standardQuotient_properCostandard_eq_zero hι)) f
    rw [← hu, hz u, comp_zero]
  have pair := B.isKernelCokernelPair S hS
  have hd : pair.desc g hf = 0 := zero_of_epi_comp e.inv
    (hom_standardQuotient_costandard_eq_zero hι hkj _)
  rw [← pair.g_desc g hf, hd, comp_zero]

end TauCeti.StratifiedAlgebras
