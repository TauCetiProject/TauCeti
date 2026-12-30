/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.ClosedExtension
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Clutching.Existence

/-!
# Clutching along homotopic isomorphisms

Let `X` be the pushout of a closed embedding `m : S ⟶ A` and a map `g : S ⟶ B`, for instance a
sphere covered by two discs, and let `E` and `F` be real or complex bundles over `A` and `B`. A
bundle over `X` is clutched from `E` and `F` along an isomorphism `φ : m* E ≅ g* F`
(`TauCeti.FiniteRankAtlas.clutchingEquivalence`). Up to isomorphism, the clutched bundle depends
only on the homotopy class of `φ` through isomorphisms
(`CategoryTheory.Iso.FiniteRankAtlasHomotopic`), when `A` is paracompact and R₁.

Indeed, if `φ₀` and `φ₁` are homotopic, then `φ₁ = φ₀ ∘ m* γ` for an automorphism `γ` of `E`
(`TauCeti.FiniteRankAtlas.exists_mapIso_trans_eq_of_finiteRankAtlasHomotopic`), so `γ` and the
identity of `F` form an isomorphism between the clutching data `(E, F, φ₀)` and `(E, F, φ₁)`.
Bundles over `X` are determined by their clutching data
(`TauCeti.FiniteRankAtlas.fullyFaithfulPatchingFunctorOfIsPushout`).

This is how a clutching function may be replaced by a homotopic one, such as a nearby Laurent
polynomial clutching function over a product with the circle, without changing the bundle.

## Main results

* `TauCeti.FiniteRankAtlas.nonempty_categoricalPullbackMk_iso_of_finiteRankAtlasHomotopic`:
  clutching data with homotopic clutching isomorphisms are isomorphic.
* `TauCeti.FiniteRankAtlas.nonempty_iso_of_finiteRankAtlasHomotopic`: two bundles over the pushout
  whose clutching data differ only by a homotopy of the clutching isomorphism are isomorphic.
* `nonempty_clutchingEquivalence_inverse_obj_iso_of_finiteRankAtlasHomotopic`: the bundles
  clutched along homotopic isomorphisms are isomorphic.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter I, §1.4, for clutching along homotopic
  isomorphisms over a cover by two closed sets.
* A. Hatcher, *Vector Bundles and K-Theory*, §1.2 (Clutching Functions), for clutching over a
  sphere along homotopic clutching functions.
-/

public section

open CategoryTheory CategoryTheory.Limits Topology
open scoped CategoryTheory.Limits.CategoricalPullback

namespace TauCeti.FiniteRankAtlas

universe u v

variable {𝕜 : Type v} [RCLike 𝕜] {S A B X : TopCat.{u}} {m : S ⟶ A} {g : S ⟶ B}
  {i : A ⟶ X} {j : B ⟶ X} [ParacompactSpace A] [R1Space A] {E : FiniteRankAtlas 𝕜 A}
  {F : FiniteRankAtlas 𝕜 B}
  {φ₀ φ₁ : (pullbackFunctor 𝕜 m.hom).obj E ≅ (pullbackFunctor 𝕜 g.hom).obj F}

/-- **Homotopic clutching data are isomorphic.** Let `m : S ⟶ A` be a closed embedding into a
paracompact R₁ space. If two isomorphisms `φ₀, φ₁ : m* E ≅ g* F` are homotopic through
isomorphisms, then the clutching data `(E, F, φ₀)` and `(E, F, φ₁)` are isomorphic. -/
theorem nonempty_categoricalPullbackMk_iso_of_finiteRankAtlasHomotopic (hm : IsClosedEmbedding m)
    (h : φ₀.FiniteRankAtlasHomotopic φ₁) :
    Nonempty ((⟨E, F, φ₀⟩ : (pullbackFunctor 𝕜 m.hom) ⊡ (pullbackFunctor 𝕜 g.hom)) ≅
      ⟨E, F, φ₁⟩) := by
  obtain ⟨γ, rfl⟩ := exists_mapIso_trans_eq_of_finiteRankAtlasHomotopic (i := m.hom) hm h
  exact ⟨CategoricalPullback.mkIso γ.symm (Iso.refl F)
    (by rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id]
        exact ((pullbackFunctor 𝕜 m.hom).mapIso γ).inv_hom_id_assoc φ₀.hom)⟩

/-- **Clutching depends only on the homotopy class of the clutching isomorphism.** Let `X` be the
pushout of a closed embedding `m : S ⟶ A` into a paracompact R₁ space and a map `g : S ⟶ B`. Let
`D` and `D'` be bundles over `X` whose clutching data are `(E, F, φ₀)` and `(E, F, φ₁)`, for
isomorphisms `φ₀, φ₁ : m* E ≅ g* F` that are homotopic through isomorphisms. Then `D` and `D'` are
isomorphic. -/
theorem nonempty_iso_of_finiteRankAtlasHomotopic (sq : IsPushout m g i j)
    (hm : IsClosedEmbedding m) (h : φ₀.FiniteRankAtlasHomotopic φ₁) {D D' : FiniteRankAtlas 𝕜 X}
    (e : (CategoricalPullback.patchingFunctor
      (pullbackFunctorCompIsoOfCommSq 𝕜 sq.toCommSq.hom_comp_eq)).obj D ≅ ⟨E, F, φ₀⟩)
    (e' : (CategoricalPullback.patchingFunctor
      (pullbackFunctorCompIsoOfCommSq 𝕜 sq.toCommSq.hom_comp_eq)).obj D' ≅ ⟨E, F, φ₁⟩) :
    Nonempty (D ≅ D') :=
  (nonempty_categoricalPullbackMk_iso_of_finiteRankAtlasHomotopic hm h).map fun c ↦
    (fullyFaithfulPatchingFunctorOfIsPushout 𝕜 sq).preimageIso (e ≪≫ c ≪≫ e'.symm)

/-- **Bundles clutched along homotopic isomorphisms are isomorphic.** Let `X` be the pushout of a
closed embedding `m : S ⟶ A` into a paracompact R₁ space and a map `g : S ⟶ B` into a regular space.
If two isomorphisms `φ₀, φ₁ : m* E ≅ g* F` are homotopic through isomorphisms, then the bundles
clutched from `E` and `F` along `φ₀` and along `φ₁` are isomorphic. -/
theorem nonempty_clutchingEquivalence_inverse_obj_iso_of_finiteRankAtlasHomotopic [RegularSpace B]
    (sq : IsPushout m g i j) (hm : IsClosedEmbedding m) (h : φ₀.FiniteRankAtlasHomotopic φ₁) :
    Nonempty ((clutchingEquivalence 𝕜 sq hm).inverse.obj ⟨E, F, φ₀⟩ ≅
      (clutchingEquivalence 𝕜 sq hm).inverse.obj ⟨E, F, φ₁⟩) :=
  (nonempty_categoricalPullbackMk_iso_of_finiteRankAtlasHomotopic hm h).map
    (clutchingEquivalence 𝕜 sq hm).inverse.mapIso

end TauCeti.FiniteRankAtlas
