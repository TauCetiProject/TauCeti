/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.TopRep
public import TauCeti.Algebra.Category.ModuleCat.Topology.RestrictScalars
public import TauCeti.RepresentationTheory.Continuous.RestrictScalars

/-!
# Forgetting the scalars of a topological representation

A continuous representation of a monoid `G` on a topological `R`-module `V` is in particular a
continuous representation on the underlying topological abelian group, that is on `V` as a
topological `ℤ`-module for the canonical action of `ℤ`, because every operator is additive and
continuous. At the unbundled level of `ContRepresentation` and `ContIntertwiningMap`, scalar
restriction is in `TauCeti.RepresentationTheory.Continuous.RestrictScalars`. This file packages
the `ℤ`-specialization at the category level as the functor
`TopRep.restrictScalarsInt : TopRep k G ⥤ TopRep ℤ G` on topological representations, and records
that the two functors from which Mathlib builds continuous cohomology, the coinduction
`TopRep.coind₁Functor` and the invariants `TopRep.invariantsFunctor`, commute with forgetting the
scalars: the coinduced representation of the underlying additive representation is the underlying
additive representation of the coinduced one, on the nose on the function space `C(G, V)`, and
the invariants of the underlying additive representation are the underlying topological abelian
group of the invariants.

The reason for stopping at `ℤ` for the category-level functor is explained in
`TauCeti.Algebra.Category.ModuleCat.Topology.RestrictScalars`: only the canonical `ℤ`-module
structure exists on every topological module without a choice.

## Main definitions

* `TopRep.restrictScalarsInt`: the functor `TopRep k G ⥤ TopRep ℤ G` forgetting the scalars.
* `TopRep.coind₁RestrictScalarsIntIso`: coinduction commutes with forgetting the scalars.
* `TopRep.invariantsRestrictScalarsIntIso`: taking invariants commutes with forgetting the
  scalars.

## Main results

* `TopRep.coind₁ι_comp_coind₁RestrictScalarsIntIso_hom` and
  `TopRep.coind₁Functor_map_comp_coind₁RestrictScalarsIntIso_hom`: the identification of the
  coinduced representations is compatible with the unit `TopRep.coind₁ι` and with the maps
  induced by `TopRep.coind₁Functor`.
* `TopRep.invariantsRestrictScalarsIntIso_hom_comp_map`: the identification of the invariants is
  compatible with the maps induced by `TopRep.invariantsFunctor`.
-/

public section

open CategoryTheory ContRepresentation

namespace TopRep

/-! ### The functor on topological representations -/

section Monoid

variable {k : Type*} [Ring k] [TopologicalSpace k] {G : Type*} [Monoid G]

/-- Forgetting the scalars of a topological representation: the functor `TopRep k G ⥤ TopRep ℤ G`
sending a representation on a topological `k`-module to the same representation on the underlying
topological abelian group. The body is exposed because a consumer must see that the underlying
type of `restrictScalarsInt.obj X` is that of `X` before it can name its elements. -/
@[expose] def restrictScalarsInt : TopRep k G ⥤ TopRep ℤ G where
  obj X := of (X.ρ.restrictScalars ℤ)
  map f := ofHom (f.hom.restrictScalars ℤ)
  map_id X := by
    ext x
    simp [ContIntertwiningMap.toContinuousLinearMap_apply]
    rfl
  map_comp f g := by
    ext x
    simp [ContIntertwiningMap.toContinuousLinearMap_apply]
    rfl

/-- The underlying type of a representation is unchanged by forgetting the scalars. -/
@[simp]
theorem restrictScalarsInt_obj_V (X : TopRep k G) : (restrictScalarsInt.obj X).V = X.V :=
  (rfl)

/-- The operators of a representation are unchanged by forgetting the scalars. -/
@[simp]
theorem restrictScalarsInt_obj_ρ_apply (X : TopRep k G) (g : G) (x : X.V) :
    (restrictScalarsInt.obj X).ρ g x = X.ρ g x :=
  ContRepresentation.restrictScalars_apply X.ρ g x

/-- The underlying function of a morphism is unchanged by forgetting the scalars. -/
-- The argument is typed by the domain of `restrictScalarsInt.map f`, so that `simp` can use the
-- lemma: `(restrictScalarsInt.obj X).V` is `X.V` only after unfolding `restrictScalarsInt`.
@[simp]
theorem restrictScalarsInt_map_hom_apply {X Y : TopRep k G} (f : X ⟶ Y)
    (x : (restrictScalarsInt.obj X).V) :
    (restrictScalarsInt.map f).hom x = f.hom x :=
  ContIntertwiningMap.restrictScalars_apply f.hom x

instance : (restrictScalarsInt (k := k) (G := G)).Additive where
  map_add := by
    intros
    ext x
    simp [TopRep.hom_add, ContIntertwiningMap.toContinuousLinearMap_apply]
    rfl

/-- Forgetting the scalars preserves discreteness of the underlying type. This is
`TopRep.restrictScalarsInt_obj_V` read as an instance: the equality holds by definition but not
at reducible transparency, so instance search cannot see through the functor on its own. -/
instance (X : TopRep k G) [DiscreteTopology X.V] : DiscreteTopology (restrictScalarsInt.obj X).V :=
  ‹DiscreteTopology X.V›

end Monoid

section Restriction

universe u v

variable {k : Type v} [Ring k] [TopologicalSpace k]
  {G H : Type u} [Group G] [Group H]

/-- The scalar-restricted coefficient map used when the acting group changes. -/
noncomputable def resRestrictScalarsIntMap (phi : H →* G) {X : TopRep.{u} k G}
    {Y : TopRep.{u} k H} (f : res phi X ⟶ Y) :
    res phi (restrictScalarsInt.obj X) ⟶ restrictScalarsInt.obj Y :=
  ConcreteCategory.ofHom
    { toContinuousLinearMap := f.hom.toContinuousLinearMap.restrictScalars ℤ
      isIntertwining' h := by
        ext x
        have hX : (restrictScalarsInt.obj X).ρ (phi h) x = X.ρ (phi h) x :=
          restrictScalarsInt_obj_ρ_apply X (phi h) x
        have hY : (restrictScalarsInt.obj Y).ρ h (f.hom x) = Y.ρ h (f.hom x) :=
          restrictScalarsInt_obj_ρ_apply Y h (f.hom x)
        exact (congrArg f.hom hX).trans <|
          (DFunLike.congr_fun (f.hom.isIntertwining' h) x).trans hY.symm }

/-- `resRestrictScalarsIntMap` has the same underlying function as the original coefficient map. -/
@[simp]
theorem resRestrictScalarsIntMap_hom_apply (phi : H →* G) {X : TopRep.{u} k G}
    {Y : TopRep.{u} k H} (f : res phi X ⟶ Y)
    (x : (res phi (restrictScalarsInt.obj X)).V) :
    (resRestrictScalarsIntMap phi f).hom x = f.hom x := by
  rfl

end Restriction

/-! ### Compatibility with coinduction and invariants -/

section Coinduction

variable {k : Type*} [Ring k] [TopologicalSpace k] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- Coinduction commutes with forgetting the scalars: both sides are the representation of `G` on
`C(G, X.V)` by `g • f = x ↦ ρ(g) (f (g⁻¹ x))`, read over `ℤ`. -/
-- Both structure maps are the identity of `C(G, X.V)`, and they intertwine by definition:
-- `ContRepresentation.coind₁` builds the same operators from `X.ρ.restrictScalars ℤ` as from
-- `X.ρ`, because forgetting the scalars keeps the underlying functions
-- (`ContRepresentation.restrictScalars_apply`).
def coind₁RestrictScalarsIntIso (X : TopRep k G) :
    (restrictScalarsInt.obj X).coind₁ ≅ restrictScalarsInt.obj X.coind₁ where
  hom := ofHom
    { toFun := id
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      cont := continuous_id
      isIntertwining' g := ContinuousLinearMap.ext fun f ↦ ContinuousMap.ext fun x ↦
        (ContRepresentation.coind₁_apply_apply (restrictScalarsInt.obj X).ρ g f x).trans <|
          (restrictScalarsInt_obj_ρ_apply X g (f (g⁻¹ * x))).trans <|
            (ContRepresentation.coind₁_apply_apply X.ρ g f x).symm.trans
              (congrArg (fun (φ : C(G, X.V)) ↦ φ x)
                (restrictScalarsInt_obj_ρ_apply X.coind₁ g f)).symm }
  inv := ofHom
    { toFun := id
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      cont := continuous_id
      isIntertwining' g := ContinuousLinearMap.ext fun f ↦ ContinuousMap.ext fun x ↦
        (congrArg (fun (φ : C(G, X.V)) ↦ φ x)
          (restrictScalarsInt_obj_ρ_apply X.coind₁ g f)).trans <|
          (ContRepresentation.coind₁_apply_apply X.ρ g f x).trans <|
            (restrictScalarsInt_obj_ρ_apply X g (f (g⁻¹ * x))).symm.trans
              (ContRepresentation.coind₁_apply_apply (restrictScalarsInt.obj X).ρ g f x).symm }

/-- `coind₁RestrictScalarsIntIso` is the identity on the function space `C(G, X.V)`. -/
-- The argument is typed by the domain of the map, as in `restrictScalarsInt_map_hom_apply`.
@[simp]
theorem coind₁RestrictScalarsIntIso_hom_apply (X : TopRep k G)
    (f : C(G, (restrictScalarsInt.obj X).V)) :
    (coind₁RestrictScalarsIntIso X).hom.hom f = f :=
  (rfl)

/-- The inverse of `coind₁RestrictScalarsIntIso` is the identity on the function space
`C(G, X.V)`. -/
@[simp]
theorem coind₁RestrictScalarsIntIso_inv_apply (X : TopRep k G) (f : C(G, X.V)) :
    (coind₁RestrictScalarsIntIso X).inv.hom f = f :=
  (rfl)

/-- The identification of the coinduced representations is compatible with the unit
`TopRep.coind₁ι`, the inclusion of a representation as the constant functions. -/
-- Not a simp lemma: the unit lives in `TopRep.{max v w}`, so the carrier universe of `X` occurs
-- in every constant of the left-hand side only as `max v w`, which `simp` cannot instantiate.
-- The equality is definitional: both sides are `ofHom` of the intertwining map
-- `v ↦ ContinuousMap.const G v`, since the isomorphism is the identity of `C(G, X.V)` and
-- `restrictScalarsInt.map` keeps the underlying function (`restrictScalarsInt_map_hom_apply`).
@[reassoc]
theorem coind₁ι_comp_coind₁RestrictScalarsIntIso_hom (X : TopRep k G) :
    ofHom (restrictScalarsInt.obj X).ρ.coind₁ι ≫ (coind₁RestrictScalarsIntIso X).hom =
      restrictScalarsInt.map (ofHom X.ρ.coind₁ι) := by
  ext v
  apply ContinuousMap.ext
  intro g
  exact (ContIntertwiningMap.restrictScalars_apply (R := ℤ) (ofHom X.ρ.coind₁ι).hom v).symm ▸ rfl

/-- The identification of the coinduced representations is compatible with the maps induced by
`TopRep.coind₁Functor`. -/
-- The equality is definitional: both sides are `ofHom` of `F ↦ f.hom ∘ F`
-- (`ContRepresentation.coind₁Map`), since the isomorphism is the identity of `C(G, X.V)` and
-- `restrictScalarsInt.map` keeps the underlying function (`restrictScalarsInt_map_hom_apply`).
@[reassoc (attr := simp)]
theorem coind₁Functor_map_comp_coind₁RestrictScalarsIntIso_hom {X Y : TopRep k G} (f : X ⟶ Y) :
    (coind₁Functor ℤ G).map (restrictScalarsInt.map f) ≫ (coind₁RestrictScalarsIntIso Y).hom =
      (coind₁RestrictScalarsIntIso X).hom ≫ restrictScalarsInt.map ((coind₁Functor k G).map f) := by
  ext F
  apply ContinuousMap.ext
  intro g
  exact (restrictScalarsInt_map_hom_apply f (F g)).trans
    (congrArg (fun (φ : C(G, Y.V)) ↦ φ g)
      (ContIntertwiningMap.restrictScalars_apply (R := ℤ)
        (ContRepresentation.coind₁Map f.hom) F)).symm

end Coinduction

section Invariants

variable {k : Type*} [Ring k] [TopologicalSpace k] {G : Type*} [Group G]

/-- Taking invariants commutes with forgetting the scalars, as topological `ℤ`-modules: the
invariants of the underlying additive representation are the underlying topological abelian group
of the invariants. -/
def invariantsRestrictScalarsIntEquiv (X : TopRep k G) :
    (restrictScalarsInt.obj X).invariants ≃L[ℤ]
      TopModuleCat.restrictScalarsInt.obj X.invariants where
  toFun x := ⟨x.val, fun g ↦
    (ContRepresentation.restrictScalars_apply X.ρ g x.val).symm.trans (x.property g)⟩
  invFun x := ⟨x.val, fun g ↦
    (ContRepresentation.restrictScalars_apply X.ρ g x.val).trans (x.property g)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.2 continuous_subtypeVal
  continuous_invFun := continuous_induced_rng.2 continuous_subtypeVal

/-- `invariantsRestrictScalarsIntEquiv` is the identity on the underlying elements. -/
@[simp]
theorem coe_invariantsRestrictScalarsIntEquiv_apply (X : TopRep k G)
    (x : (restrictScalarsInt.obj X).invariants) :
    (invariantsRestrictScalarsIntEquiv X x).val = x.val :=
  (rfl)

/-- Taking invariants commutes with forgetting the scalars, as an isomorphism in
`TopModuleCat ℤ`. -/
noncomputable def invariantsRestrictScalarsIntIso (X : TopRep k G) :
    (invariantsFunctor ℤ G).obj (restrictScalarsInt.obj X) ≅
      TopModuleCat.restrictScalarsInt.obj ((invariantsFunctor k G).obj X) :=
  TopModuleCat.ofIso (invariantsRestrictScalarsIntEquiv X)

/-- `invariantsRestrictScalarsIntIso` is the identity on the underlying invariant elements. -/
@[simp]
theorem coe_invariantsRestrictScalarsIntIso_hom_apply (X : TopRep k G)
    (x : (restrictScalarsInt.obj X).invariants) :
    ((invariantsRestrictScalarsIntIso X).hom x).val = x.val :=
  (rfl)

/-- The inverse of `invariantsRestrictScalarsIntIso` is the identity on the underlying invariant
elements. -/
@[simp]
theorem coe_invariantsRestrictScalarsIntIso_inv_apply (X : TopRep k G) (x : X.invariants) :
    ((invariantsRestrictScalarsIntIso X).inv x).val = x.val :=
  (rfl)

/-- The identification of the invariants is compatible with the maps induced by
`TopRep.invariantsFunctor`. -/
@[reassoc (attr := simp)]
theorem invariantsRestrictScalarsIntIso_hom_comp_map {X Y : TopRep k G} (f : X ⟶ Y) :
    (invariantsRestrictScalarsIntIso X).hom ≫
        TopModuleCat.restrictScalarsInt.map ((invariantsFunctor k G).map f) =
      (invariantsFunctor ℤ G).map (restrictScalarsInt.map f) ≫
        (invariantsRestrictScalarsIntIso Y).hom := by
  ext x
  apply Subtype.ext
  exact (ContIntertwiningMap.restrictScalars_apply (R := ℤ) f.hom x.val).symm

end Invariants

end TopRep
