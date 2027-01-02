/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.ScalarChange
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Section.Pullback
import TauCeti.Algebra.Category.ModuleCat.Generator
import TauCeti.CategoryTheory.Functor.MapBijective
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.CategoryTheory.ObjectProperty.Retract
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Complement
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.IdempotentComplete

/-!
# Swan's theorem for real and complex vector bundles

Let `X` be a compact normal space, for instance a compact Hausdorff space, and let `𝕜` be `ℝ` or
`ℂ`. The section functor `TauCeti.FiniteRankAtlas.sectionFunctor` from finite-rank `𝕜`-vector
bundles over `X`, of locally constant rank, to modules over the ring `C(X, 𝕜)` of continuous
functions is fully faithful, and its essential image consists of the finitely generated projective
modules. This is **Swan's theorem**, the topological form of the Serre–Swan theorem:

`FiniteRankAtlas 𝕜 X ≌ (finiteProjectiveModules C(X, 𝕜)).FullSubcategory`.

The proof reduces to trivial bundles. The section functor is bijective on morphisms out of a trivial
bundle over any base (`TauCeti.FiniteRankAtlas.sectionFunctor_map_bijective_trivial`). Over a
compact normal base every bundle is a direct summand of a trivial one, so the section functor is
fully faithful and its values are summands of free modules. Conversely a finitely generated
projective module is a summand of a free module of finite rank, which is the module of sections of a
trivial bundle; the corresponding idempotent endomorphism of the trivial bundle splits, because
bundles over such a base form an idempotent-complete category.

The Hausdorff property is not needed. Compactness is: the sections of the bundle over the discrete
space `ℕ` which has rank `n` at `n` are not finitely generated. So is normality: take the finite
space with two closed points `a`, `b` and two open points `c`, `d`, in which the smallest
neighbourhoods of `a` and `b` are `{a, c, d}` and `{b, c, d}`. The line bundle on it obtained by
gluing trivial bundles on these two sets by `1` over `c` and by `-1` over `d` has no nonzero
section.

## Main definitions

* `TauCeti.FiniteRankAtlas.finiteProjectiveSectionFunctor`: the section functor with values in the
  finitely generated projective modules.
* `TauCeti.FiniteRankAtlas.serreSwanEquivalence`: Swan's theorem, as an equivalence of categories.
* `TauCeti.FiniteRankAtlas.serreSwanEquivalenceInverseSectionEquiv`: the sections of the bundle
  attached to a finitely generated projective module `P` are `P`, naturally in `P`.
* `TauCeti.FiniteRankAtlas.pullbackCompFiniteProjectiveSectionFunctorIso`: naturality in the base.
  Taking sections turns the pullback of bundles along `f : X → Y` into extension of scalars along
  `C(Y, 𝕜) → C(X, 𝕜)`.

## Main results

* `TauCeti.FiniteRankAtlas.sectionFunctor_map_bijective`: every `C(X, 𝕜)`-linear map between
  modules of sections is induced by a unique bundle morphism. Over an arbitrary space this holds for
  maps out of the sections of a bundle pulled back from a compact normal space
  (`TauCeti.FiniteRankAtlas.sectionFunctor_map_bijective_pullback`).
* `TauCeti.FiniteRankAtlas.essImage_sectionFunctor`: the modules of sections are, up to isomorphism,
  exactly the finitely generated projective modules.
* `TauCeti.FiniteRankAtlas.nonempty_iso_iff_nonempty_section_linearEquiv`: bundles are
  isomorphic exactly when their modules of sections are.

## References

* R. G. Swan, *Vector bundles and projective modules*, Trans. Amer. Math. Soc. 105 (1962), 264–277,
  Theorem 2.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter I, Exercise 4.9.
-/

public section

open CategoryTheory

namespace TauCeti.FiniteRankAtlas

universe u v

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X] [CompactSpace X] [NormalSpace X]

/-- Over a compact normal base the section functor is bijective on morphisms. -/
theorem sectionFunctor_map_bijective (A D : FiniteRankAtlas 𝕜 X) :
    Function.Bijective ((sectionFunctor 𝕜 X).map : (A ⟶ D) → _) := by
  obtain ⟨N, ⟨r⟩⟩ := A.exists_retract_trivial
  exact (sectionFunctor 𝕜 X).map_bijective_of_retract r (sectionFunctor_map_bijective_trivial N D)

/-- The section functor over any space `Z` is bijective on morphisms out of a bundle pulled back
from a compact normal space. -/
theorem sectionFunctor_map_bijective_pullback {Z : Type*} [TopologicalSpace Z] (f : C(Z, X))
    (A : FiniteRankAtlas 𝕜 X) (D : FiniteRankAtlas 𝕜 Z) :
    Function.Bijective ((sectionFunctor 𝕜 Z).map : (A.pullback f ⟶ D) → _) := by
  obtain ⟨N, ⟨r⟩⟩ := A.exists_retract_trivial
  -- The pullback of the trivial bundle is literally the trivial bundle (`pullback_trivial`).
  exact (sectionFunctor 𝕜 Z).map_bijective_of_retract (r.map (pullbackFunctor 𝕜 f))
    (sectionFunctor_map_bijective_trivial N D)

/-- A linear equivalence between the sections of two bundles over any space `Z`, pulled back from
compact normal spaces, is induced by an isomorphism of bundles. -/
theorem exists_iso_section_map_eq {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    [CompactSpace Y] [NormalSpace Y] {f : C(Z, X)} {g : C(Z, Y)} {A : FiniteRankAtlas 𝕜 X}
    {D : FiniteRankAtlas 𝕜 Y}
    (θ : (A.pullback f).Section ≃ₗ[C(Z, 𝕜)] (D.pullback g).Section) :
    ∃ e : A.pullback f ≅ D.pullback g, Section.map e.hom = θ.toLinearMap := by
  have hA := sectionFunctor_map_bijective_pullback (𝕜 := 𝕜) f A
  have hD := sectionFunctor_map_bijective_pullback (𝕜 := 𝕜) g D
  obtain ⟨φ, hφ⟩ := (hA _).2 (ModuleCat.ofHom θ.toLinearMap)
  obtain ⟨ψ, hψ⟩ := (hD _).2 (ModuleCat.ofHom θ.symm.toLinearMap)
  replace hφ : Section.map φ = θ.toLinearMap := congrArg ModuleCat.Hom.hom hφ
  replace hψ : Section.map ψ = θ.symm.toLinearMap := congrArg ModuleCat.Hom.hom hψ
  have hφψ : Section.map (φ ≫ ψ) = Section.map (𝟙 _) := by
    rw [Section.map_comp, hφ, hψ, Section.map_id, LinearEquiv.symm_comp]
  have hψφ : Section.map (ψ ≫ φ) = Section.map (𝟙 _) := by
    rw [Section.map_comp, hφ, hψ, Section.map_id, LinearEquiv.comp_symm]
  exact ⟨⟨φ, ψ, (hA _).1 (ModuleCat.hom_ext hφψ), (hD _).1 (ModuleCat.hom_ext hψφ)⟩, hφ⟩

instance : (sectionFunctor 𝕜 X).Full := ⟨(sectionFunctor_map_bijective _ _).2⟩

instance : (sectionFunctor 𝕜 X).Faithful := ⟨fun h ↦ (sectionFunctor_map_bijective _ _).1 h⟩

/-- Over a compact normal base the continuous sections of a variable-rank bundle form a finitely
generated projective module over the continuous functions. -/
theorem finiteProjectiveModules_sectionFunctor_obj (A : FiniteRankAtlas 𝕜 X) :
    finiteProjectiveModules C(X, 𝕜) ((sectionFunctor 𝕜 X).obj A) := by
  obtain ⟨N, ⟨r⟩⟩ := A.exists_retract_trivial
  exact (finiteProjectiveModules _).prop_of_retract (r.map (sectionFunctor 𝕜 X))
    (finiteProjectiveModules_iff.2 ⟨inferInstanceAs (Module.Finite _ (Section _)),
      inferInstanceAs (Module.Projective _ (Section _))⟩)

instance (A : FiniteRankAtlas 𝕜 X) : Module.Finite C(X, 𝕜) A.Section :=
  (finiteProjectiveModules_iff.1 A.finiteProjectiveModules_sectionFunctor_obj).1

instance (A : FiniteRankAtlas 𝕜 X) : Module.Projective C(X, 𝕜) A.Section :=
  (finiteProjectiveModules_iff.1 A.finiteProjectiveModules_sectionFunctor_obj).2

/-- Over a compact normal base the modules of continuous sections of variable-rank bundles are, up
to isomorphism, exactly the finitely generated projective modules. -/
theorem essImage_sectionFunctor :
    (sectionFunctor 𝕜 X).essImage = finiteProjectiveModules C(X, 𝕜) := by
  refine le_antisymm (fun P ⟨A, ⟨e⟩⟩ ↦ (finiteProjectiveModules _).prop_of_iso e
    A.finiteProjectiveModules_sectionFunctor_obj) fun P hP ↦ ?_
  obtain ⟨_, _⟩ := finiteProjectiveModules_iff.1 hP
  obtain ⟨n, ⟨r⟩⟩ := ModuleCat.exists_retract_pi_of_projective P
  exact (sectionFunctor 𝕜 X).essImage.prop_of_retract
    (r.trans (trivialConstSectionEquiv n).toModuleIso.symm.retract)
    ((sectionFunctor 𝕜 X).obj_mem_essImage _)

variable (𝕜 X) in
/-- The section functor over a compact normal base, with values in the finitely generated
projective modules. -/
@[expose, simps! obj_obj map_hom]
noncomputable def finiteProjectiveSectionFunctor :
    FiniteRankAtlas 𝕜 X ⥤ (finiteProjectiveModules C(X, 𝕜)).FullSubcategory :=
  (finiteProjectiveModules C(X, 𝕜)).lift (sectionFunctor 𝕜 X)
    finiteProjectiveModules_sectionFunctor_obj

instance : (finiteProjectiveSectionFunctor 𝕜 X).Full :=
  inferInstanceAs (ObjectProperty.lift _ _ _).Full

instance : (finiteProjectiveSectionFunctor 𝕜 X).Faithful :=
  inferInstanceAs (ObjectProperty.lift _ _ _).Faithful

instance : (finiteProjectiveSectionFunctor 𝕜 X).Additive :=
  inferInstanceAs (ObjectProperty.lift _ _ _).Additive

/-- **Swan's theorem**, as a property of the section functor: over a compact normal base it is an
equivalence from variable-rank real or complex bundles to finitely generated projective modules over
the continuous functions. -/
instance : (finiteProjectiveSectionFunctor 𝕜 X).IsEquivalence :=
  have : (finiteProjectiveSectionFunctor 𝕜 X).EssSurj :=
    (ObjectProperty.essSurj_lift_iff _ _ _).2 essImage_sectionFunctor.ge
  { }

variable (𝕜 X) in
/-- **Swan's theorem.** Over a compact normal base `X`, for instance a compact Hausdorff space,
taking continuous sections is an equivalence from the category of real or complex vector bundles of
locally constant finite rank to the category of finitely generated projective `C(X, 𝕜)`-modules. -/
noncomputable def serreSwanEquivalence :
    FiniteRankAtlas 𝕜 X ≌ (finiteProjectiveModules C(X, 𝕜)).FullSubcategory :=
  (finiteProjectiveSectionFunctor 𝕜 X).asEquivalence

/-- The functor of Swan's equivalence is the section functor. -/
@[simp]
theorem serreSwanEquivalence_functor :
    (serreSwanEquivalence 𝕜 X).functor = finiteProjectiveSectionFunctor 𝕜 X :=
  (rfl)

/-- The bundle attached by Swan's theorem to a finitely generated projective module `P` has `P` as
its module of continuous sections, by the counit of the equivalence. -/
noncomputable def serreSwanEquivalenceInverseSectionEquiv
    (P : (finiteProjectiveModules C(X, 𝕜)).FullSubcategory) :
    ((serreSwanEquivalence 𝕜 X).inverse.obj P).Section ≃ₗ[C(X, 𝕜)] P.obj :=
  ((finiteProjectiveModules C(X, 𝕜)).ι.mapIso
    ((serreSwanEquivalence 𝕜 X).counitIso.app P)).toLinearEquiv

/-- The identification of the sections of the bundle attached to `P` with `P` is natural in `P`. -/
@[simp]
theorem serreSwanEquivalenceInverseSectionEquiv_map
    {P Q : (finiteProjectiveModules C(X, 𝕜)).FullSubcategory} (φ : P ⟶ Q)
    (s : ((serreSwanEquivalence 𝕜 X).inverse.obj P).Section) :
    serreSwanEquivalenceInverseSectionEquiv Q
        (Section.map ((serreSwanEquivalence 𝕜 X).inverse.map φ) s) =
      φ.hom (serreSwanEquivalenceInverseSectionEquiv P s) :=
  -- This is naturality of the counit, evaluated at `s`.
  congr($((serreSwanEquivalence 𝕜 X).counitIso.hom.naturality φ).hom s)

section Pullback

variable {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] [NormalSpace Y] (f : C(X, Y))

variable (𝕜) in
/-- **Swan's theorem is natural in the base.** For a continuous map `f : X → Y` of compact normal
spaces, taking sections of pullbacks along `f` is naturally isomorphic to extending scalars of
modules of sections along `C(Y, 𝕜) → C(X, 𝕜)`. The inverse is `c ⊗ s ↦ c • (s ∘ f)`, the comparison
map `TauCeti.FiniteRankAtlas.Section.baseChange`. -/
noncomputable def pullbackCompFiniteProjectiveSectionFunctorIso :
    pullbackFunctor 𝕜 f ⋙ finiteProjectiveSectionFunctor 𝕜 X ≅
      finiteProjectiveSectionFunctor 𝕜 Y ⋙ RingHom.finiteProjectiveModulesExtendScalars
        (ContinuousMap.compRightAlgHom 𝕜 𝕜 f : C(Y, 𝕜) →+* C(X, 𝕜)) :=
  Iso.symm <| NatIso.ofComponents
    (F := finiteProjectiveSectionFunctor 𝕜 Y ⋙ RingHom.finiteProjectiveModulesExtendScalars
        (ContinuousMap.compRightAlgHom 𝕜 𝕜 f : C(Y, 𝕜) →+* C(X, 𝕜)))
    (G := pullbackFunctor 𝕜 f ⋙ finiteProjectiveSectionFunctor 𝕜 X)
    (fun A ↦ ObjectProperty.isoMk _ (Section.baseChangeEquiv A f).toModuleIso)
    fun {A D} g ↦ ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun z ↦
      -- On underlying linear maps this is naturality of the comparison map.
      (Section.baseChangeEquiv_apply D f _).trans <| (Section.baseChange_map f g z).trans <|
        congrArg (Section.map (pullbackMap f g)) (Section.baseChangeEquiv_apply A f z).symm

/-- On underlying linear maps, the components of
`TauCeti.FiniteRankAtlas.pullbackCompFiniteProjectiveSectionFunctorIso` are the inverses of the
comparison isomorphisms. -/
@[simp]
theorem pullbackCompFiniteProjectiveSectionFunctorIso_hom_app_hom_hom (A : FiniteRankAtlas 𝕜 Y) :
    ((pullbackCompFiniteProjectiveSectionFunctorIso 𝕜 f).hom.app A).hom.hom =
      (Section.baseChangeEquiv A f).symm.toLinearMap :=
  (rfl)

/-- On underlying linear maps, the inverse components of
`TauCeti.FiniteRankAtlas.pullbackCompFiniteProjectiveSectionFunctorIso` are the comparison maps
`c ⊗ s ↦ c • (s ∘ f)`. -/
@[simp]
theorem pullbackCompFiniteProjectiveSectionFunctorIso_inv_app_hom_hom (A : FiniteRankAtlas 𝕜 Y) :
    ((pullbackCompFiniteProjectiveSectionFunctorIso 𝕜 f).inv.app A).hom.hom =
      Section.baseChange A f :=
  -- The inverse component is `baseChangeEquiv A f` by definition.
  Section.coe_baseChangeEquiv A f

end Pullback

/-- Over a compact normal base two bundles are isomorphic exactly when their modules of continuous
sections are isomorphic over the continuous functions. -/
theorem nonempty_iso_iff_nonempty_section_linearEquiv {A D : FiniteRankAtlas 𝕜 X} :
    Nonempty (A ≅ D) ↔ Nonempty (A.Section ≃ₗ[C(X, 𝕜)] D.Section) :=
  ⟨fun ⟨e⟩ ↦ ⟨((sectionFunctor 𝕜 X).mapIso e).toLinearEquiv⟩,
    fun ⟨e⟩ ↦ ⟨(sectionFunctor 𝕜 X).preimageIso e.toModuleIso⟩⟩

end TauCeti.FiniteRankAtlas
