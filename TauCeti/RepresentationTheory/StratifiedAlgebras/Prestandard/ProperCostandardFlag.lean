/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.FilteredOrthogonality
import TauCeti.Algebra.Module.ProjectiveCover.Socle
import TauCeti.CategoryTheory.Exact.ExtOrthogonal
import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Extension
import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Adapted

/-!
# Recognizing proper costandard flags by first extensions

For a prestandard stratification, a finite-length module has a proper costandard
flag exactly when its first extensions from all standards vanish. This detects
the finite-length part of the right perpendicular to the standards, including
when several simple labels belong to one stratum.

A minimal label in the socle gives a proper costandard submodule. The quotient
by it satisfies the extension test by positive-degree orthogonality. Only the
module being tested needs to have finite length.

## References

* I. Ágoston, D. Happel, E. Lukács and L. Unger, [Standardly Stratified Algebras
  and Tilting](https://agostoni.web.elte.hu/papers/tilting.pdf), Theorem 1.6(iv),
  for the totally ordered finite-dimensional case.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} [Preorder I] {D : LabelledCovers.{u, v} R I}
  {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i} [∀ i, Injective (E i)]
  [HasExt.{t} (ModuleCat.{v} R)] {M : ModuleCat.{v} R}

/-- **Proper costandard filtration criterion.** A finite-length module for a
prestandard stratification has a finite flag by proper costandards if and only
if all first extensions from the standards vanish. -/
theorem IsPrestandardlyStratified.hasFiniteFlag_properCostandardObjects_iff_ext_eq_zero
    (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i)) (hM : IsFiniteLength R M) :
    (ExactStructure.abelian _).hasFiniteFlag (properCostandardObjects ι Set.univ) M ↔
      ∀ i, ∀ x : Ext.{t} (standardQuotient D.P i) M 1, x = 0 := by
  constructor
  · intro hF i x
    exact h.ext_eq_zero_of_hasFiniteFlag_standardObjects_properCostandardObjects hι
      ((ExactStructure.abelian _).le_hasFiniteFlag _ _
        (standardObjects_standardQuotient D.P (Set.mem_univ i))) hF x
  · intro he
    induction hn : Module.length R M using WellFoundedLT.induction generalizing M with
    | ind n ih =>
      by_cases hz : IsZero M
      · exact ObjectProperty.prop_of_isZero _ hz
      obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hM
      -- Extend a minimal simple submodule across the socle of its proper costandard.
      obtain ⟨j, a, ha, hl⟩ := D.exists_hom_ne_zero_and_rightOrthogonal_Iio hz
      have hu := isEssentialMono_properCostandardSocle ι j (hι j)
      have := hu.mono
      obtain ⟨f, hf⟩ := h.isAdapted.exists_comp_of_supportedOn_cokernel (IsLowerSet.Iio j) hl
        (fun i _ ↦ he i) (properCostandardSocle ι j)
        ((D.supportedOn_iff _ _).mpr fun i hi ↦
          have := (hι i).mono
          hom_cokernel_properCostandardSocle_eq_zero_of_mono D (ι i) hi) a
      have : Mono f := hu.mono_of_mono_comp f (hf.symm ▸ mono_of_ne_zero_from_simple ha)
      have hne : f ≠ 0 := fun e ↦ ha (by rw [← hf, e, comp_zero])
      have hlt : Module.length R (cokernel f : ModuleCat.{v} R) < n := by
        rw [← hn, (ModuleCat.cokernelIsoRangeQuotient f).toLinearEquiv.length_eq]
        exact Submodule.length_quotient_lt _ (fun h0 ↦ hne (ModuleCat.hom_ext
          (LinearMap.range_eq_bot.mp h0)))
      have hs := cokernelSequence_shortExact f
      refine ObjectProperty.prop_X₂_of_shortExact _ hs
        ((ExactStructure.abelian _).le_hasFiniteFlag _ _
          (ObjectProperty.ofObjOn_apply (properCostandard ι) (Set.mem_univ j)))
        (ih _ hlt (M := cokernel f) (hM.of_surjective
          ((ModuleCat.epi_iff_surjective (cokernel.π f)).mp inferInstance)) ?_ rfl)
      -- Degree two vanishing for the submodule passes degree one vanishing to the quotient.
      intro i
      have hi : ObjectProperty.ofObj (standardQuotient D.P) (standardQuotient D.P i) := ⟨i⟩
      refine ObjectProperty.extRightOrthogonal_iff.mp
        (ObjectProperty.extRightOrthogonal_prop_X₃_of_shortExact
          (P := ObjectProperty.ofObj (standardQuotient D.P)) (n := 1) hs ?_ ?_) hi
      · apply ObjectProperty.extRightOrthogonal_iff.mpr
        rintro _ ⟨k⟩
        exact h.ext_standardQuotient_properCostandard_eq_zero hι
      · apply ObjectProperty.extRightOrthogonal_iff.mpr
        rintro _ ⟨k⟩
        exact he k

end TauCeti.StratifiedAlgebras
