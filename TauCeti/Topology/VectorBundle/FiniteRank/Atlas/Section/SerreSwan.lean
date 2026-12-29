/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Section.Basic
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

## Main results

* `TauCeti.FiniteRankAtlas.sectionFunctor_map_bijective`: every `C(X, 𝕜)`-linear map between
  modules of sections is induced by a unique bundle morphism.
* `TauCeti.FiniteRankAtlas.essImage_sectionFunctor`: the modules of sections are, up to isomorphism,
  exactly the finitely generated projective modules.
* `TauCeti.FiniteRankAtlas.nonempty_iso_iff_nonempty_section_linearEquiv`: bundles are
  isomorphic exactly when their modules of sections are.

## References

* R. G. Swan, *Vector bundles and projective modules*, Trans. Amer. Math. Soc. 105 (1962), 264–277,
  Theorem 2.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter I, Theorem 4.10.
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

instance : (finiteProjectiveSectionFunctor 𝕜 X).Additive where
  map_add := ObjectProperty.hom_ext _ (sectionFunctor 𝕜 X).map_add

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

/-- Over a compact normal base two bundles are isomorphic exactly when their modules of continuous
sections are isomorphic over the continuous functions. -/
theorem nonempty_iso_iff_nonempty_section_linearEquiv {A D : FiniteRankAtlas 𝕜 X} :
    Nonempty (A ≅ D) ↔ Nonempty (A.Section ≃ₗ[C(X, 𝕜)] D.Section) :=
  ⟨fun ⟨e⟩ ↦ ⟨((sectionFunctor 𝕜 X).mapIso e).toLinearEquiv⟩,
    fun ⟨e⟩ ↦ ⟨(sectionFunctor 𝕜 X).preimageIso e.toModuleIso⟩⟩

end TauCeti.FiniteRankAtlas
