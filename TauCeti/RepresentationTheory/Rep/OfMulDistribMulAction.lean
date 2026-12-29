/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.RepresentationTheory.Rep.Res
public import TauCeti.RepresentationTheory.Intertwining

/-!
# Morphisms between representations of multiplicative actions

Mathlib's `Rep.ofMulDistribMulAction G M` is the `ℤ`-linear representation of `G` on `Additive M`
for a commutative group `M` on which `G` acts by automorphisms. This file provides morphisms
between such representations.

Let `f : G' →* G` be a homomorphism of monoids and let `M` be a commutative group carrying
multiplicative distributive actions of `G` and `G'` with `g' • m = f g' • m`. Then the restriction
along `f` of the `G`-representation `Rep.ofMulDistribMulAction G M` and the
`G'`-representation `Rep.ofMulDistribMulAction G' M` have the same underlying module and action,
and the identity of `M` is a morphism between them.

The construction is also functorial in `M`: an equivariant homomorphism `f : M →*[G] N` is a
morphism `Rep.ofMulDistribMulAction G M ⟶ Rep.ofMulDistribMulAction G N`, acting by `f` on the
elements of `M` read additively. It is the intertwining map
`MulDistribMulActionHom.toIntertwiningMap` as a morphism in the category of representations.

Both are special cases of a homomorphism `φ : M →* N` from a `G`-module to a `G'`-module that is
equivariant along `f : G' →* G`. Such a pair `(f, φ)` is what the change-of-group maps of group
cohomology take.

## Main definitions

* `TauCeti.Rep.mapOfMulDistribMulAction f φ hφ`: a homomorphism `φ : M →* N` equivariant along `f`,
  as a morphism `Rep.res f (Rep.ofMulDistribMulAction G M) ⟶ Rep.ofMulDistribMulAction G' N`.
* `TauCeti.Rep.resOfMulDistribMulActionHom f hf`: the identity of `M` as a morphism
  `Rep.res f (Rep.ofMulDistribMulAction G M) ⟶ Rep.ofMulDistribMulAction G' M` of
  `G'`-representations.
* `MulDistribMulActionHom.toRepHom f`: the morphism of representations given by an equivariant
  homomorphism `f : M →*[G] N`.

## Main results

* `TauCeti.Rep.mapOfMulDistribMulAction_id`, `TauCeti.Rep.mapOfMulDistribMulAction_comp`: the
  morphisms given by the identity and by a composite.
* `TauCeti.Rep.mapOfMulDistribMulAction_eq_comp`: `mapOfMulDistribMulAction` as the composite of
  the other two constructions.
* `groupCohomology.map_mapOfMulDistribMulAction_eq_id`,
  `groupCohomology.map_mapOfMulDistribMulAction_comp`: the maps that these morphisms induce
  on group cohomology preserve identities and composition.
* `MulDistribMulActionHom.toRepHom_id`, `MulDistribMulActionHom.toRepHom_comp`: the construction
  preserves identities and composition.
* `MulDistribMulActionHom.toRepHom_hom`: the intertwining map underlying `toRepHom f` is
  `toIntertwiningMap f`.
-/

public section

open CategoryTheory

namespace TauCeti.Rep

section Map

universe u

variable {G G' : Type*} {M N : Type u} [Monoid G] [Monoid G'] [CommGroup M] [CommGroup N]
  [MulDistribMulAction G M] [MulDistribMulAction G' N] (f : G' →* G) (φ : M →* N)
  (hφ : ∀ (g : G') (m : M), φ (f g • m) = g • φ m)

/-- A homomorphism `φ : M →* N` from a `G`-module to a `G'`-module that is equivariant along
`f : G' →* G`, as a morphism from the restriction of `M` along `f` to `N`. -/
noncomputable def mapOfMulDistribMulAction :
    Rep.res f (Rep.ofMulDistribMulAction G M) ⟶ Rep.ofMulDistribMulAction G' N :=
  Rep.ofHom (σ := (Rep.ofMulDistribMulAction G' N).ρ)
    ⟨φ.toAdditive.toIntLinearMap, fun g ↦ LinearMap.ext fun x ↦
      congrArg Additive.ofMul (hφ g x.toMul)⟩

@[simp]
theorem mapOfMulDistribMulAction_hom_apply (x : Additive M) :
    (mapOfMulDistribMulAction f φ hφ).hom x = Additive.ofMul (φ x.toMul) :=
  (rfl)

/-- The identity of `M`, equivariant along the identity of `G`, gives the identity morphism. -/
@[simp]
theorem mapOfMulDistribMulAction_id :
    mapOfMulDistribMulAction (MonoidHom.id G) (MonoidHom.id M) (fun _ _ ↦ rfl) =
      𝟙 (Rep.ofMulDistribMulAction G M) :=
  Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext
    fun x : Additive M ↦ mapOfMulDistribMulAction_hom_apply (MonoidHom.id G) (MonoidHom.id M) _ x

/-- The morphism given by a composite `ψ ∘ φ`, equivariant along `f ∘ f'`, is the composite of the
morphism of `φ`, restricted along `f'`, and the morphism of `ψ`. -/
@[simp]
theorem mapOfMulDistribMulAction_comp {G'' : Type*} {P : Type u} [Monoid G''] [CommGroup P]
    [MulDistribMulAction G'' P] (f' : G'' →* G') (ψ : N →* P)
    (hψ : ∀ (g : G'') (n : N), ψ (f' g • n) = g • ψ n) :
    mapOfMulDistribMulAction (f.comp f') (ψ.comp φ) (fun g m ↦ by simp [hφ, hψ]) =
      (Rep.resFunctor f').map (mapOfMulDistribMulAction f φ hφ) ≫
        mapOfMulDistribMulAction f' ψ hψ :=
  -- The carrier of a restricted representation is `Additive M` only by definition, so the lemmas
  -- that evaluate a composite do not rewrite here, and the composite is evaluated by unfolding.
  Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun x : Additive M ↦
    (mapOfMulDistribMulAction_hom_apply (f.comp f') (ψ.comp φ) _ x).trans
      ((congrArg (mapOfMulDistribMulAction f' ψ hψ).hom
        (mapOfMulDistribMulAction_hom_apply f φ hφ x)).trans
          (mapOfMulDistribMulAction_hom_apply f' ψ hψ _)).symm

end Map

variable {G G' M : Type*} [Monoid G] [Monoid G'] [CommGroup M] [MulDistribMulAction G M]
  [MulDistribMulAction G' M] (f : G' →* G) (hf : ∀ (g : G') (m : M), g • m = f g • m)

/-- The identity of `M`, as a morphism from the restriction along `f` of the `G`-module `M` to the
`G'`-module `M`. -/
noncomputable def resOfMulDistribMulActionHom :
    Rep.res f (Rep.ofMulDistribMulAction G M) ⟶ Rep.ofMulDistribMulAction G' M :=
  mapOfMulDistribMulAction f (MonoidHom.id M) fun g m ↦ (hf g m).symm

@[simp]
theorem resOfMulDistribMulActionHom_hom_apply (x : Additive M) :
    (resOfMulDistribMulActionHom f hf).hom x = x :=
  (rfl)

end TauCeti.Rep

namespace MulDistribMulActionHom

universe u

variable {G : Type*} {M N : Type u} [Monoid G] [CommGroup M] [CommGroup N] [MulDistribMulAction G M]
  [MulDistribMulAction G N] (f : M →*[G] N)

/-- An equivariant homomorphism `M →*[G] N` of `G`-modules, as a morphism of the representations
`Rep.ofMulDistribMulAction G M ⟶ Rep.ofMulDistribMulAction G N`. -/
noncomputable def toRepHom : Rep.ofMulDistribMulAction G M ⟶ Rep.ofMulDistribMulAction G N :=
  Rep.ofHom (σ := (Rep.ofMulDistribMulAction G N).ρ) f.toIntertwiningMap

/-- The intertwining map underlying `f.toRepHom` is `f.toIntertwiningMap`. This is not a `simp`
lemma: it would keep `simp` from evaluating `f.toRepHom.hom x` by
`MulDistribMulActionHom.toRepHom_hom_apply`. -/
theorem toRepHom_hom : f.toRepHom.hom = f.toIntertwiningMap :=
  (rfl)

@[simp]
theorem toRepHom_hom_apply (x : Additive M) :
    (toRepHom f).hom x = Additive.ofMul (f x.toMul) := by
  rw [toRepHom_hom]
  exact f.toIntertwiningMap_apply x

@[simp]
theorem toRepHom_id : (MulDistribMulActionHom.id G : M →*[G] M).toRepHom = 𝟙 _ :=
  Rep.hom_ext <| (toRepHom_hom _).trans toIntertwiningMap_id

@[simp]
theorem toRepHom_comp {P : Type u} [CommGroup P] [MulDistribMulAction G P] (g : N →*[G] P) :
    (g.comp f).toRepHom = f.toRepHom ≫ g.toRepHom :=
  Rep.hom_ext <| by
    rw [toRepHom_hom, Rep.hom_comp, toRepHom_hom, toRepHom_hom]
    exact f.toIntertwiningMap_comp g

end MulDistribMulActionHom

namespace TauCeti.Rep

universe u

/-- If `G'` acts on `M` through `f : G' →* G`, the morphism given by a `G'`-equivariant homomorphism
`φ : M →*[G'] N` along `f` is the identity of `M`, from the `G`-module to the `G'`-module, followed
by the morphism of `G'`-representations given by `φ`. -/
theorem mapOfMulDistribMulAction_eq_comp {G G' : Type*} {M N : Type u} [Monoid G]
    [Monoid G'] [CommGroup M] [CommGroup N] [MulDistribMulAction G M] [MulDistribMulAction G' M]
    [MulDistribMulAction G' N] (f : G' →* G) (hf : ∀ (g : G') (m : M), g • m = f g • m)
    (φ : M →*[G'] N) :
    mapOfMulDistribMulAction f (φ : M →* N) (fun g m ↦ by simp [← hf]) =
      resOfMulDistribMulActionHom f hf ≫ φ.toRepHom :=
  -- The carrier of a restricted representation is `Additive M` only by definition, so the lemmas
  -- that evaluate a composite do not rewrite here, and the composite is evaluated by unfolding.
  Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun x : Additive M ↦
    (mapOfMulDistribMulAction_hom_apply f (φ : M →* N) _ x).trans
      ((congrArg φ.toRepHom.hom (resOfMulDistribMulActionHom_hom_apply f hf x)).trans
        (φ.toRepHom_hom_apply x)).symm

end TauCeti.Rep

namespace groupCohomology

open TauCeti

/-- The change-of-group map of the identity of a `G`-module is the identity. The homomorphisms are
given with proofs that they are identities, for use where this does not hold by definition. -/
theorem map_mapOfMulDistribMulAction_eq_id {G M : Type} [Group G] [CommGroup M]
    [MulDistribMulAction G M] {f : G →* G} {φ : M →* M}
    (hφ : ∀ (g : G) (m : M), φ (f g • m) = g • φ m) (hf : f = .id G) (h : φ = .id M) (n : ℕ) :
    groupCohomology.map f (Rep.mapOfMulDistribMulAction f φ hφ) n = 𝟙 _ := by
  subst hf h
  rw [Rep.mapOfMulDistribMulAction_id, groupCohomology.map_id]

/-- Change-of-group maps compose: if `g = f ∘ f'` and `χ = ψ ∘ φ`, then the map of `(g, χ)` on group
cohomology is the map of `(f, φ)` followed by the map of `(f', ψ)`. -/
theorem map_mapOfMulDistribMulAction_comp {G G' G'' M N P : Type} [Group G] [Group G'] [Group G'']
    [CommGroup M] [CommGroup N] [CommGroup P] [MulDistribMulAction G M] [MulDistribMulAction G' N]
    [MulDistribMulAction G'' P] {f : G' →* G} {f' : G'' →* G'} {g : G'' →* G} {φ : M →* N}
    {ψ : N →* P} {χ : M →* P} (hφ : ∀ (g : G') (m : M), φ (f g • m) = g • φ m)
    (hψ : ∀ (g : G'') (m : N), ψ (f' g • m) = g • ψ m)
    (hχ : ∀ (h : G'') (m : M), χ (g h • m) = h • χ m) (hf : f.comp f' = g) (h : ψ.comp φ = χ)
    (n : ℕ) :
    groupCohomology.map f (Rep.mapOfMulDistribMulAction f φ hφ) n ≫
        groupCohomology.map f' (Rep.mapOfMulDistribMulAction f' ψ hψ) n =
      groupCohomology.map g (Rep.mapOfMulDistribMulAction g χ hχ) n := by
  subst hf h
  rw [Rep.mapOfMulDistribMulAction_comp f φ hφ f' ψ hψ, groupCohomology.map_comp]

end groupCohomology
