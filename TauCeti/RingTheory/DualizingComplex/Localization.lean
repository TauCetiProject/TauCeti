/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DualizingComplex
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.RingTheory.LocalProperties.Injective
import TauCeti.Algebra.Homology.ModuleCat.Localization
import TauCeti.Algebra.Homology.ModuleCat.PseudoCoherent.Localization

/-!
# Localization of dualizing complexes

Let `A` be a Noetherian ring, `B` a localization of `A` at a submonoid `U` and `ω` a dualizing
complex for `A` (`TauCeti.DualizingComplex`). Then the localization `ω_U = ω ⊗_A B`, the image of
`ω` under the exact extension of scalars `D(A) ⥤ D(B)`, is a dualizing complex for `B`
(`TauCeti.DualizingComplex.localization`). This is Stacks, Lemma 47.15.6 (0A7G); taking for `B`
the localization at a prime `p` it shows that `ω_p` is a dualizing complex for the local ring
`A_p`.

Represent `ω` by a bounded complex `J` of injective modules. The three conditions are checked on the
bounded complex `J_U = B ⊗_A J`:

1. its terms are injective over `B`, because localization preserves injective modules over a
   Noetherian ring (`Module.injective_of_isLocalizedModule`);
2. its cohomology modules are the localizations of those of `ω`, hence finite;
3. by the adjunction between extension and restriction of scalars, morphisms `J_U ⟶ J_U⟦n⟧` in
   `D(B)` are morphisms `J ⟶ J_U⟦n⟧` in `D(A)`. Since `ω` is pseudo-coherent, these are the
   localization of the morphisms `J ⟶ J⟦n⟧`, that is of `A` in degree `0` and of zero in the other
   degrees (`TauCeti.DerivedDeRham.IsPseudoCoherent.subsingleton_hom_shift_localization`,
   `TauCeti.DerivedDeRham.IsPseudoCoherent.bijective_smul_id_localization`).

## References

* [Stacks Project, Lemma 47.15.6 (0A7G)](https://stacks.math.columbia.edu/tag/0A7G).
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory TauCeti.DerivedDeRham

universe v v' u

namespace TauCeti

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (U : Submonoid A)
  [IsLocalization U B] [HasDerivedCategory.{v} (ModuleCat.{u} A)]
  [HasDerivedCategory.{v'} (ModuleCat.{u} B)]

include U in
/-- **Localization of a dualizing complex** (Stacks, Lemma 47.15.6 (0A7G)). Let `B` be a
localization of a Noetherian ring `A` at `U`. If `ω` is a dualizing complex for `A`, then its
localization `ω ⊗_A B`, the image of `ω` under the exact extension of scalars `D(A) ⥤ D(B)`, is a
dualizing complex for `B`. The flatness of `B` over `A`, which makes extension of scalars exact, is
automatic (`IsLocalization.flat`); it is an argument only so that the derived functor is defined
in the statement. -/
theorem DualizingComplex.localization [IsNoetherianRing A] [Module.Flat A B]
    {ω : DerivedCategory (ModuleCat.{u} A)} (h : DualizingComplex A ω) :
    DualizingComplex B
      ((ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).mapDerivedCategory.obj ω) := by
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap A B)
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)
  -- Represent `ω` by a bounded complex `J` of injectives, and its localization by `J_U`.
  obtain ⟨J, a, b, ha, hb, hJ, ⟨e⟩⟩ :=
    (hasFiniteInjectiveDimension_def ω).1 h.hasFiniteInjectiveDimension
  have h' : DualizingComplex A (Q.obj J) := h.of_iso e.symm
  let JU : CochainComplex (ModuleCat.{u} B) ℤ := (F.mapHomologicalComplex (.up ℤ)).obj J
  let eU : F.mapDerivedCategory.obj (Q.obj J) ≅ Q.obj JU := F.mapDerivedCategoryFactors.app J
  refine DualizingComplex.of_iso ?_ (eU.symm ≪≫ F.mapDerivedCategory.mapIso e)
  have : JU.IsStrictlyGE a := HomologicalComplex.map_isStrictlySupported J F _
  have : JU.IsStrictlyLE b := HomologicalComplex.map_isStrictlySupported J F _
  have hK : IsPseudoCoherent A (Q.obj J) :=
    (isPseudoCoherent_iff_boundedAbove_finite_homology _).2
      ⟨⟨b, inferInstance⟩, h'.cohomology_finite⟩
  obtain ⟨-, -, -, hA⟩ := (dualizingComplex_iff _).1 h'
  -- The terms of `J_U` are the localizations of those of `J`, hence injective over `B`.
  have hinj (n : ℤ) : Injective (JU.X n) := by
    -- The unit lands in the restriction of scalars of `J_U`, whose `A`-module structure is the
    -- one induced by `algebraMap A B`.
    let : Module A (JU.X n) := Module.compHom _ (algebraMap A B)
    have : IsScalarTower A B (JU.X n) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    let f : J.X n →ₗ[A] JU.X n := (((adj.mapHomologicalComplex (.up ℤ)).unit.app J).f n).hom
    have : IsLocalizedModule U f :=
      HomologicalComplex.isLocalizedModule_extendRestrictScalarsAdj_unit_app_f (B := B) U J n
    have : Module.Injective A (J.X n) := (Module.injective_iff_injective_object A (J.X n)).2 (hJ n)
    rw [← Module.injective_iff_injective_object]
    exact Module.injective_of_isLocalizedModule U f
  rw [dualizingComplex_iff]
  refine ⟨(hasFiniteInjectiveDimension_def _).2 ⟨JU, a, b, inferInstance, inferInstance, hinj,
    ⟨Iso.refl _⟩⟩, fun n ↦ ?_,
    fun n hn ↦ IsPseudoCoherent.subsingleton_hom_shift_localization U J a hK
      (h'.subsingleton_hom_shift hn),
    IsPseudoCoherent.bijective_smul_id_localization U J a hK hA⟩
  -- The cohomology of `J_U` is the localization of that of `ω`.
  have := h'.cohomology_finite n
  have := ModuleCat.finite_extendScalars_obj (algebraMap A B)
    ((homologyFunctor _ n).obj (Q.obj J))
  let e' : F.obj ((homologyFunctor _ n).obj (Q.obj J)) ≅ (homologyFunctor _ n).obj (Q.obj JU) :=
    ((F.mapDerivedCategoryCompHomologyFunctorIso n).app _).symm ≪≫ (homologyFunctor _ n).mapIso eU
  exact Module.Finite.equiv e'.toLinearEquiv

end TauCeti
