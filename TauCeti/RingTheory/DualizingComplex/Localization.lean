/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DualizingComplex
public import TauCeti.Algebra.Category.ModuleCat.Localization
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.RingTheory.LocalProperties.InjectiveDimension
import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Localization
import TauCeti.Algebra.Homology.DerivedCategory.Adjunction
import TauCeti.Algebra.Homology.ModuleCat.PseudoCoherent.Localization

/-!
# Localization of dualizing complexes

Let `A` be a Noetherian ring, `U` a submonoid of `A` and `ω` a dualizing complex for `A`
(`TauCeti.DualizingComplex`). Then the localization `ω_U = ω ⊗_A U⁻¹A`, the image of `ω` under the
exact extension of scalars `D(A) ⥤ D(U⁻¹A)`, is a dualizing complex for `U⁻¹A`
(`TauCeti.DualizingComplex.localization`). This is Stacks, Lemma 47.15.6 (0A7E); taking for `U`
the complement of a prime `p` it shows that `ω_p` is a dualizing complex for the local ring `A_p`.

Represent `ω` by a bounded complex `J` of injective modules. The three conditions are checked on the
bounded complex `J_U = U⁻¹A ⊗_A J`:

1. its terms are injective over `U⁻¹A`, because localization preserves injective modules over a
   Noetherian ring (`Module.injective_of_isLocalizedModule`);
2. its cohomology modules are the localizations of those of `ω`, hence finite;
3. by the adjunction between extension and restriction of scalars, morphisms `J_U ⟶ J_U⟦n⟧` in
   `D(U⁻¹A)` are morphisms `J ⟶ J_U⟦n⟧` in `D(A)`. Since `ω` is pseudo-coherent, these are the
   localization of the morphisms `J ⟶ J⟦n⟧`
   (`TauCeti.DerivedDeRham.IsPseudoCoherent.isLocalizedModule_rightComp_Q_map`), that is of
   `A` in degree `0` and of zero in the other degrees.

## References

* [Stacks Project, Lemma 47.15.6 (0A7E)](https://stacks.math.columbia.edu/tag/0A7E).
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory TauCeti.DerivedDeRham

universe v v' u

namespace TauCeti

variable {A : Type u} [CommRing A] (U : Submonoid A)

/-- The unit `J ⟶ J_U` of extension and restriction of scalars on complexes is the localization at
`U` in every degree. -/
private lemma isLocalizedModule_unit_app_f (J : CochainComplex (ModuleCat.{u} A) ℤ) (q : ℤ) :
    IsLocalizedModule U ((((ModuleCat.extendRestrictScalarsAdj.{u, u, u}
      (algebraMap A (Localization U))).mapHomologicalComplex (.up ℤ)).unit.app J).f q).hom := by
  rw [Adjunction.mapHomologicalComplex_unit_app_f]
  exact ModuleCat.isLocalizedModule_extendRestrictScalarsAdj_unit_app.{u, u, u} U (J.X q)

variable [HasDerivedCategory.{v} (ModuleCat.{u} A)]
  [HasDerivedCategory.{v'} (ModuleCat.{u} (Localization U))]

/-- On a complex, derived restriction of scalars sends multiplication by the image of `a : A` in
`U⁻¹A` to multiplication by `a`. -/
private lemma restrictScalars_mapDerivedCategory_map_algebraMap_smul_id
    (K : CochainComplex (ModuleCat.{u} (Localization U)) ℤ) (a : A) :
    (ModuleCat.restrictScalars.{u} (algebraMap A (Localization U))).mapDerivedCategory.map
        (algebraMap A (Localization U) a • 𝟙 (Q.obj K)) = a • 𝟙 _ := by
  let G := ModuleCat.restrictScalars.{u} (algebraMap A (Localization U))
  have hG : (G.mapHomologicalComplex (.up ℤ)).map (algebraMap A (Localization U) a • 𝟙 K) =
      a • 𝟙 _ := by
    ext n x
    rfl
  rw [← cancel_mono (G.mapDerivedCategoryFactors.hom.app K), ← Q.map_id, ← Q.map_smul,
    G.mapDerivedCategoryFactors_hom_naturality, hG, Q.map_smul, Q.map_id]
  simp

/-- Let `J` be a bounded below complex which is pseudo-coherent in `D(A)`. If `J` has no nonzero
morphisms to `J⟦n⟧` in `D(A)`, then neither has its localization `J_U` to `J_U⟦n⟧` in `D(U⁻¹A)`. -/
private lemma subsingleton_hom_shift_localization (J : CochainComplex (ModuleCat.{u} A) ℤ) (a : ℤ)
    [J.IsStrictlyGE a] (hK : IsPseudoCoherent A (Q.obj J)) {n : ℤ}
    (hsub : Subsingleton (Q.obj J ⟶ (Q.obj J)⟦n⟧)) :
    Subsingleton (Q.obj (((ModuleCat.extendScalars.{u, u, u}
        (algebraMap A (Localization U))).mapHomologicalComplex (.up ℤ)).obj J) ⟶
      (Q.obj (((ModuleCat.extendScalars.{u, u, u}
        (algebraMap A (Localization U))).mapHomologicalComplex (.up ℤ)).obj J))⟦n⟧) := by
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap A (Localization U))
  let G := ModuleCat.restrictScalars.{u} (algebraMap A (Localization U))
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A (Localization U))
  let JU : CochainComplex (ModuleCat.{u} (Localization U)) ℤ :=
    (F.mapHomologicalComplex (.up ℤ)).obj J
  let JU' : CochainComplex (ModuleCat.{u} A) ℤ := (G.mapHomologicalComplex (.up ℤ)).obj JU
  let u : J ⟶ JU' := (adj.mapHomologicalComplex (.up ℤ)).unit.app J
  -- Morphisms `J ⟶ J_U⟦n⟧` in `D(A)` are the localization of the morphisms `J ⟶ J⟦n⟧`.
  have : J⟦n⟧.IsStrictlyGE (a - n) := J.isStrictlyGE_shift a n (a - n) (by lia)
  have : Subsingleton (Q.obj J ⟶ Q.obj (J⟦n⟧)) :=
    (Iso.homCongr (Iso.refl _) ((Q.commShiftIso n).app J)).subsingleton_congr.2 hsub
  have := hK.isLocalizedModule_rightComp_Q_map U (u⟦n⟧')
    (fun q ↦ by rw [CochainComplex.shiftFunctor_map_f']; exact isLocalizedModule_unit_app_f U J _)
    (a - n)
  have := IsLocalizedModule.subsingleton_of_subsingleton U
    (Linear.rightComp A (Q.obj J) (Q.map (u⟦n⟧')))
  -- By the adjunction, these are the morphisms `J_U ⟶ J_U⟦n⟧` in `D(U⁻¹A)`.
  let ι : G.mapDerivedCategory.obj ((Q.obj JU)⟦n⟧) ≅ Q.obj (JU'⟦n⟧) :=
    (G.mapDerivedCategory.commShiftIso n).app _ ≪≫
      (shiftFunctor _ n).mapIso (G.mapDerivedCategoryFactors.app JU) ≪≫
      ((Q.commShiftIso n).app JU').symm
  exact ((Iso.homCongr (F.mapDerivedCategoryFactors.app J).symm (Iso.refl _)).trans
    ((adj.mapDerivedCategory.homEquiv _ _).trans (Iso.homCongr (Iso.refl _) ι))).subsingleton

/-- Let `J` be a bounded below complex which is pseudo-coherent in `D(A)`. If the homothety
`A ⟶ End_{D(A)}(J)` is bijective, then so is the homothety `U⁻¹A ⟶ End_{D(U⁻¹A)}(J_U)` of its
localization `J_U`. -/
private lemma bijective_smul_id_localization (J : CochainComplex (ModuleCat.{u} A) ℤ) (a : ℤ)
    [J.IsStrictlyGE a] (hK : IsPseudoCoherent A (Q.obj J))
    (hA : Function.Bijective fun x : A ↦ x • 𝟙 (Q.obj J)) :
    Function.Bijective fun c : Localization U ↦ c • 𝟙 (Q.obj (((ModuleCat.extendScalars.{u, u, u}
      (algebraMap A (Localization U))).mapHomologicalComplex (.up ℤ)).obj J)) := by
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap A (Localization U))
  let G := ModuleCat.restrictScalars.{u} (algebraMap A (Localization U))
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap A (Localization U))
  let JU : CochainComplex (ModuleCat.{u} (Localization U)) ℤ :=
    (F.mapHomologicalComplex (.up ℤ)).obj J
  let JU' : CochainComplex (ModuleCat.{u} A) ℤ := (G.mapHomologicalComplex (.up ℤ)).obj JU
  let u : J ⟶ JU' := (adj.mapHomologicalComplex (.up ℤ)).unit.app J
  let γ : Q.obj JU' ≅ G.mapDerivedCategory.obj (Q.obj JU) :=
    (G.mapDerivedCategoryFactors.app JU).symm
  let θ : Q.obj J ⟶ Q.obj JU' := Q.map u
  have hθ := hK.isLocalizedModule_rightComp_Q_map U u (isLocalizedModule_unit_app_f U J) a
  -- Under the adjunction, endomorphisms of `J_U` are morphisms `J ⟶ J_U` in `D(A)`.
  let Ψ : (Q.obj JU ⟶ Q.obj JU) → (Q.obj J ⟶ Q.obj JU') :=
    fun g ↦ θ ≫ γ.hom ≫ G.mapDerivedCategory.map g ≫ γ.inv
  let eU : F.mapDerivedCategory.obj (Q.obj J) ≅ Q.obj JU := F.mapDerivedCategoryFactors.app J
  have hΨ : Function.Bijective Ψ := by
    convert ((Iso.homCongr eU.symm (Iso.refl _)).trans
      ((adj.mapDerivedCategory.homEquiv _ _).trans
        (Iso.homCongr (Iso.refl _) γ.symm))).bijective using 1
    funext g
    simp only [Ψ, θ, γ, eU, Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_inv,
      Iso.refl_hom, Iso.symm_hom, Category.id_comp, Category.comp_id,
      Adjunction.homEquiv_unit, Adjunction.mapDerivedCategory_unit_app_Q_obj, Iso.app_inv,
      Iso.app_hom, Functor.map_comp, Category.assoc, u, Functor.comp_obj]
    simp only [F, G, JU, ← Functor.map_comp_assoc, Iso.inv_hom_id_app_assoc]
  have hS (x : A) : G.mapDerivedCategory.map (algebraMap A (Localization U) x • 𝟙 (Q.obj JU)) =
      x • 𝟙 _ :=
    restrictScalars_mapDerivedCategory_map_algebraMap_smul_id U JU x
  -- The map `c ↦ Ψ (c • 𝟙)` is `A`-linear, and on `A` it is the localization `θ ∘ -` composed
  -- with the homothety of `J`; so it is the unique isomorphism of localizations.
  let Φ : Localization U →ₗ[A] (Q.obj J ⟶ Q.obj JU') :=
    { toFun c := Ψ (c • 𝟙 _)
      map_add' c c' := by
        simp only [Ψ, add_smul, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
      map_smul' x c := by
        have : (x • c) • 𝟙 (Q.obj JU) =
            (c • 𝟙 _) ≫ (algebraMap A (Localization U) x • 𝟙 _) := by
          rw [Algebra.smul_def, Linear.comp_smul, Category.comp_id, smul_smul, mul_comm]
        change θ ≫ γ.hom ≫ G.mapDerivedCategory.map _ ≫ γ.inv = x • (θ ≫ γ.hom ≫ _ ≫ γ.inv)
        rw [this, Functor.map_comp, hS]
        simp only [Linear.smul_comp, Linear.comp_smul, Category.comp_id] }
  have hΦ : Φ ∘ₗ Algebra.linearMap A (Localization U) =
      Linear.rightComp A (Q.obj J) θ ∘ₗ LinearMap.toSpanSingleton A _ (𝟙 _) :=
    LinearMap.ext fun x ↦ by simp [Φ, Ψ, hS]
  have : IsLocalizedModule U (Φ ∘ₗ Algebra.linearMap A (Localization U)) :=
    hΦ ▸ (IsLocalizedModule.comp_iff_of_bijective_right U _ hA).2 hθ
  rw [← hΨ.of_comp_iff']
  exact (IsLocalizedModule.linearEquiv_of_isLocalizedModule_comp U
    (Algebra.linearMap A (Localization U)) Φ ▸ LinearEquiv.bijective _ : Function.Bijective Φ)

/-- **Localization of a dualizing complex** (Stacks, Lemma 47.15.6 (0A7E)). If `ω` is a dualizing
complex for a Noetherian ring `A`, then its localization `ω ⊗_A U⁻¹A`, the image of `ω` under the
exact extension of scalars `D(A) ⥤ D(U⁻¹A)`, is a dualizing complex for `U⁻¹A`. -/
theorem DualizingComplex.localization [IsNoetherianRing A] {ω : DerivedCategory (ModuleCat.{u} A)}
    (h : DualizingComplex A ω) :
    DualizingComplex (Localization U)
      ((ModuleCat.extendScalars.{u, u, u} (algebraMap A (Localization U))).mapDerivedCategory.obj
        ω) := by
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap A (Localization U))
  -- Represent `ω` by a bounded complex `J` of injectives, and its localization by `J_U`.
  obtain ⟨J, a, b, ha, hb, hJ, ⟨e⟩⟩ :=
    (hasFiniteInjectiveDimension_def ω).1 h.hasFiniteInjectiveDimension
  have h' : DualizingComplex A (Q.obj J) := h.of_iso e.symm
  let JU : CochainComplex (ModuleCat.{u} (Localization U)) ℤ :=
    (F.mapHomologicalComplex (.up ℤ)).obj J
  let eU : F.mapDerivedCategory.obj (Q.obj J) ≅ Q.obj JU := F.mapDerivedCategoryFactors.app J
  refine DualizingComplex.of_iso ?_ (eU.symm ≪≫ F.mapDerivedCategory.mapIso e)
  have : JU.IsStrictlyGE a := HomologicalComplex.map_isStrictlySupported J F _
  have : JU.IsStrictlyLE b := HomologicalComplex.map_isStrictlySupported J F _
  have hK : IsPseudoCoherent A (Q.obj J) :=
    (isPseudoCoherent_iff_boundedAbove_finite_homology _).2
      ⟨⟨b, inferInstance⟩, h'.cohomology_finite⟩
  obtain ⟨-, -, -, hA⟩ := (dualizingComplex_iff _).1 h'
  rw [dualizingComplex_iff]
  refine ⟨(hasFiniteInjectiveDimension_def _).2 ⟨JU, a, b, inferInstance, inferInstance,
    fun n ↦ Injective.of_iso ((ModuleCat.localizedModuleFunctorIsoExtendScalars.{u, u} U).app
      (J.X n)) inferInstance, ⟨Iso.refl _⟩⟩, fun n ↦ ?_,
    fun n hn ↦ subsingleton_hom_shift_localization U J a hK (h'.subsingleton_hom_shift hn),
    bijective_smul_id_localization U J a hK hA⟩
  -- The cohomology of `J_U` is the localization of that of `ω`.
  have := h'.cohomology_finite n
  have := ModuleCat.finite_extendScalars_obj (algebraMap A (Localization U))
    ((homologyFunctor _ n).obj (Q.obj J))
  let e' : F.obj ((homologyFunctor _ n).obj (Q.obj J)) ≅ (homologyFunctor _ n).obj (Q.obj JU) :=
    ((F.mapDerivedCategoryCompHomologyFunctorIso n).app _).symm ≪≫ (homologyFunctor _ n).mapIso eU
  exact Module.Finite.equiv e'.toLinearEquiv

end TauCeti
