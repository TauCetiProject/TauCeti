/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
public import TauCeti.RepresentationTheory.Continuous.Restriction
public import TauCeti.RepresentationTheory.Continuous.Invariants
public import TauCeti.RepresentationTheory.Continuous.TopRep.EqToHom
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Restriction, inflation and coefficient maps in continuous cohomology

Mathlib's `ContinuousCohomology.resMap` is functoriality for a *compatible pair*: a continuous
homomorphism `φ : H →ₜ* G` together with a morphism `f : TopRep.res φ X ⟶ Y` induces
`Hⁿ(G, X) ⟶ Hⁿ(H, Y)`. This file names the three instances of that construction which the rest of
the continuous-cohomology theory uses, each with its composition law:

* **coefficient maps**, at `φ = id`, which package the carrier as a functor
  `continuousCohomologyFunctor`;
* **restriction** along the inclusion of an arbitrary subgroup, carrying the subspace topology;
* **inflation** along a quotient map `G → G ⧸ N` for a normal subgroup `N`, with the invariants
  `Xᴺ` of `TopRep.quotientToInvariants` as coefficients.

Each of the three carries its defining equation — `coeffMap_def`, `res_def` and `infl_def` — which
identifies it with the compatible pair it specialises `ContinuousCohomology.resMap` at.

Restriction and inflation are natural in the coefficients, and this is recorded by the two natural
transformations `resNatTrans` and `inflNatTrans`, matching the shape of Mathlib's discrete
`groupCohomology.resNatTrans` and `groupCohomology.infNatTrans`.

## Main definitions

* `TauCeti.ContinuousCohomology.coeffMap`, `TauCeti.ContinuousCohomology.res`,
  `TauCeti.ContinuousCohomology.infl`: the three named instances of `ContinuousCohomology.resMap`.
* `TauCeti.ContinuousCohomology.resLE`: restriction along the inclusion of a subgroup into a
  larger subgroup.
* `TauCeti.ContinuousCohomology.continuousCohomologyFunctor`: `Hⁿ(G, -)` as a functor.
* `TauCeti.ContinuousCohomology.resNatTrans`, `TauCeti.ContinuousCohomology.inflNatTrans`.
* `TauCeti.ContinuousCohomology.resolutionResMap`: the map `F ↦ f ∘ F ∘ φ` of a compatible pair
  on the coinduced resolutions, with `resolutionResMap_zero`, `resolutionResMap_succ`,
  `resolutionResMap_id_eq`, `resolutionResMap_id`, `resolutionResMap_comp` and
  `cochainsResMap_f_eq`.
* `TauCeti.ContinuousCohomology.shiftedResolutionMap`: the chain map of shifted coinduced
  resolutions induced by a coefficient morphism.
* `TauCeti.ContinuousCohomology.shiftedResolutionResMap`: the chain map from the restricted
  shifted coinduced resolution of `X` to that of `Y` induced by a compatible pair.

## Main results

* `TauCeti.ContinuousCohomology.resolutionMap_d_apply` and
  `TauCeti.ContinuousCohomology.resolutionMap_ρ_apply`: the map of a compatible pair on the
  coinduced resolutions commutes with the differentials and intertwines the group actions, on
  elements.
* `TauCeti.ContinuousCohomology.resolutionMap_injective` and
  `TauCeti.ContinuousCohomology.cochainsMap_f_injective`: a surjective group map paired with an
  injective coefficient map induces injective maps on resolutions and homogeneous cochains.
* `TauCeti.ContinuousCohomology.resolutionMap_id_apply_of_comp_eq` and
  `TauCeti.ContinuousCohomology.cochainsMap_id_apply_of_comp_eq`: elementwise composition of
  coefficient maps on resolutions and homogeneous cochains.
* `TauCeti.ContinuousCohomology.coeffMap_comp`,
  `TauCeti.ContinuousCohomology.res_comp_res`, `TauCeti.ContinuousCohomology.res_comp_resLE`,
  `TauCeti.ContinuousCohomology.resLE_comp_resLE` and
  `TauCeti.ContinuousCohomology.infl_comp_infl`: the composition laws of the named maps;
  `TauCeti.ContinuousCohomology.resLE_refl`: restriction along the identity inclusion is the
  identity.
* `TauCeti.ContinuousCohomology.res_injective_of_index_eq_one`: restriction to a subgroup of index
  one is injective.
* `TauCeti.ContinuousCohomology.coeffMap_comp_res`,
  `TauCeti.ContinuousCohomology.coeffMap_comp_resLE` and
  `TauCeti.ContinuousCohomology.coeffMap_comp_infl`: naturality of restriction and of inflation in
  the coefficients.
* `TauCeti.ContinuousCohomology.map_comp_coeffMap`: the map of a compatible pair is natural in
  the coefficients, under simultaneous change of group and coefficients.
* `TauCeti.ContinuousCohomology.map_congr`: two compatible pairs that agree induce the same map.
* `TauCeti.ContinuousCohomology.range_map_le_range_infl`: restriction along a homomorphism that
  kills a normal subgroup `N` lands in the classes inflated from the quotient by `N`.
* `TauCeti.ContinuousCohomology.homologyMap_shiftedResolutionMap`: coefficient maps are induced
  by `shiftedResolutionMap` on the cohomology of invariants.
* `TauCeti.ContinuousCohomology.iCycles_cocyclesMap_one_apply` and
  `TauCeti.ContinuousCohomology.iCycles_cocyclesMap_two_apply`: evaluation of mapped homogeneous
  cocycles in degrees one and two.
* `TauCeti.ContinuousCohomology.cochainsMap_f_zero_apply` and
  `TauCeti.ContinuousCohomology.cochainsMap_f_one_apply`: evaluation of mapped homogeneous
  cochains in degrees zero and one.
-/

public section

open CategoryTheory

namespace TauCeti

namespace ContinuousCohomology

open _root_.ContinuousCohomology

universe u v w

section ResolutionMapApply

open TopRep

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G H : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →ₜ* G)
  {X : TopRep.{max v w} R G} {Y : TopRep.{max v w} R H}

/-- The map of a compatible pair `(φ, f)` on the `n`-th terms of the coinduced resolutions,
`F ↦ f ∘ F ∘ φ`: restriction `TopRep.resolutionXRes X φ n` along `φ`, followed by the map
`ContinuousCohomology.resolutionMap f n` induced by the coefficient morphism. Mathlib's cochain map
`ContinuousCohomology.cochainsResMap φ f` is built from these maps on invariants. -/
@[expose] noncomputable def resolutionResMap (f : TopRep.res (φ : H →* G) X ⟶ Y) (n : ℕ) :
    TopRep.res (φ : H →* G) (resolutionX X n) ⟶ resolutionX Y n :=
  X.resolutionXRes φ n ≫ _root_.ContinuousCohomology.resolutionMap f n

/-- In degree zero, the map of a compatible pair on the coinduced resolutions is the coefficient
morphism. -/
@[simp]
theorem resolutionResMap_zero (f : TopRep.res (φ : H →* G) X ⟶ Y) :
    resolutionResMap φ f 0 = f := by
  simp [resolutionResMap]

/-- The maps `resolutionResMap φ f` commute with the differentials of the resolutions. -/
theorem resolutionResMap_comp_d (f : TopRep.res (φ : H →* G) X ⟶ Y) (n : ℕ) :
    resolutionResMap φ f n ≫ d Y n =
      (resFunctor (φ : H →* G)).map (d X n) ≫ resolutionResMap φ f (n + 1) := by
  rw [resolutionResMap, resolutionResMap, Category.assoc,
    _root_.ContinuousCohomology.resolutionMap_comp_d, ← Category.assoc,
    resolutionXRes_comp_d, Category.assoc]

/-- In each successor degree, the map of a compatible pair on the coinduced resolutions is the
coinduction along `φ` of the map one degree down. -/
theorem resolutionResMap_succ (f : TopRep.res (φ : H →* G) X ⟶ Y) (n : ℕ) :
    resolutionResMap φ f (n + 1) =
      ofHom (ContRepresentation.coind₁ResMap φ (resolutionResMap φ f n).hom) :=
  -- By `resolutionXRes_succ` and `resolutionMap_succ` both factors are `ofHom`s of `coind₁` maps.
  -- Their composite is the `coind₁ResMap` of the composite `F ↦ f ∘ (F ∘ φ)` by definition:
  -- `coind₁ResMap` and `coind₁Map` both act by postcomposition.
  rfl

/-- At the identity of `G`, the map of a compatible pair on the coinduced resolutions is Mathlib's
coefficient map `ContinuousCohomology.resolutionMap`. -/
@[simp]
theorem resolutionResMap_id_eq {X' Y' : TopRep.{max v w} R G} (a : X' ⟶ Y') (n : ℕ) :
    resolutionResMap (ContinuousMonoidHom.id G) a n =
      _root_.ContinuousCohomology.resolutionMap a n := by
  simp only [resolutionResMap, TopRep.resolutionXRes_id]
  exact Category.id_comp _

/-- At the identity of `G` and of the coefficients, the map of a compatible pair on the coinduced
resolutions is the identity. -/
theorem resolutionResMap_id {X' : TopRep.{max v w} R G} (n : ℕ) :
    resolutionResMap (ContinuousMonoidHom.id G) (𝟙 X') n = 𝟙 (resolutionX X' n) :=
  (resolutionResMap_id_eq (𝟙 X') n).trans (_root_.ContinuousCohomology.resolutionMap_id n)

/-- The maps of compatible pairs on the coinduced resolutions compose. -/
theorem resolutionResMap_comp {K : Type v} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (ψ : K →ₜ* H) {Z : TopRep.{max v w} R K}
    (f : TopRep.res (φ : H →* G) X ⟶ Y) (g : TopRep.res (ψ : K →* H) Y ⟶ Z) (n : ℕ) :
    resolutionResMap (φ.comp ψ) ((TopRep.resFunctor (ψ : K →* H)).map f ≫ g) n =
      (TopRep.resFunctor (ψ : K →* H)).map (resolutionResMap φ f n) ≫
        resolutionResMap ψ g n := by
  -- Mathlib's `resolutionXRes_comp` and `resolutionXRes_naturality` live over `res (φ.comp ψ) X`
  -- and `res ψ (res φ X)`, which agree only definitionally, so `rw` cannot chain them here.
  -- Instead induct, as Mathlib does for `resolutionXRes_comp`.
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [resolutionResMap_succ, resolutionResMap_succ, resolutionResMap_succ, ih]
    -- Both sides are `F ↦ g ∘ (f ∘ F ∘ φ) ∘ ψ` one degree down: `coind₁ResMap` composes by
    -- definition.
    ext
    rfl

/-- Each component of Mathlib's compatible-pair cochain map `ContinuousCohomology.cochainsResMap`
is the map on invariants of `resolutionResMap` on the coinduced resolutions. -/
theorem cochainsResMap_f_eq (f : TopRep.res (φ : H →* G) X ⟶ Y) (n : ℕ) :
    (_root_.ContinuousCohomology.cochainsResMap φ f).f n =
      invariantsResMap (φ : H →* G) (resolutionResMap φ f (n + 1)) := by
  rw [_root_.ContinuousCohomology.cochainsResMap_f, homogeneousCochainsXRes,
    resolutionResMap, invariantsResMap_comp]

/-- The map of a compatible pair on the coinduced resolutions commutes with their differentials,
on elements. -/
theorem resolutionMap_d_apply (f : TopRep.res (φ : H →* G) X ⟶ Y) (n : ℕ)
    (x : (resolutionX X n).V) :
    (d Y n).hom ((resolutionResMap φ f n).hom x) =
      (resolutionResMap φ f (n + 1)).hom ((d X n).hom x) := by
  have h := congrArg (fun g ↦ g.hom.toContinuousLinearMap x)
    (resolutionResMap_comp_d φ f n)
  simpa only [TopRep.hom_comp, hom_ofHom, ContIntertwiningMap.toContinuousLinearMap_comp,
    ContinuousLinearMap.comp_apply, resFunctor_map_hom, TopRep.resMap_hom,
    ContIntertwiningMap.toContinuousLinearMap_apply, ContIntertwiningMap.restrict_apply] using h

/-- The map of a compatible pair on the coinduced resolutions intertwines the action of `φ h`
with that of `h`. -/
theorem resolutionMap_ρ_apply (f : TopRep.res (φ : H →* G) X ⟶ Y) (n : ℕ) (h : H)
    (x : (resolutionX X n).V) :
    (resolutionResMap φ f n).hom ((resolutionX X n).ρ (φ h) x) =
      (resolutionX Y n).ρ h ((resolutionResMap φ f n).hom x) := by
  have h' := hom_comm_apply (resolutionResMap φ f n) h x
  simpa only [res, ContRepresentation.restrict_apply_apply,
    MonoidHom.coe_ofClass] using h'

end ResolutionMapApply

section ResolutionMaps

open TopRep

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y : TopRep.{max v w} R G}

/-- The chain map of shifted coinduced resolutions `TopRep.resolution' X ⟶ TopRep.resolution' Y`
induced by a coefficient morphism, `F ↦ f ∘ F` in every degree. Taking invariants gives the map
`ContinuousCohomology.cochainsResMap` at the identity of `G`
(`TauCeti.ContinuousCohomology.mapHomologicalComplex_map_shiftedResolutionMap`). -/
noncomputable def shiftedResolutionMap (f : X ⟶ Y) : resolution' X ⟶ resolution' Y where
  f n := _root_.ContinuousCohomology.resolutionMap f (n + 1)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    simp only [CochainComplex.of_d, resolution'd_eq]
    exact _root_.ContinuousCohomology.resolutionMap_comp_d f (i + 1)

/-- The degree-`n` component of `shiftedResolutionMap f` is the coefficient map on the
`(n + 1)`-st term of the coinduced resolution. -/
@[simp]
theorem shiftedResolutionMap_f (f : X ⟶ Y) (n : ℕ) :
    (shiftedResolutionMap f).f n = _root_.ContinuousCohomology.resolutionMap f (n + 1) :=
  (rfl)

/-- At the identity of `G`, Mathlib's cochain map of a coefficient morphism is the action of the
functor `ContinuousCohomology.homogeneousCochainsFunctor` on it. -/
theorem cochainsResMap_id_eq {X Y : TopRep.{max v w} R G} (f : X ⟶ Y) :
    cochainsResMap (ContinuousMonoidHom.id G) f = (homogeneousCochainsFunctor R G).map f := by
  simp [cochainsResMap, homogeneousCochainsFunctor_obj]

/-- On invariants, the chain map of shifted coinduced resolutions induced by a coefficient
morphism is the map of homogeneous cochains of Mathlib's `ContinuousCohomology.cochainsResMap`. -/
theorem mapHomologicalComplex_map_shiftedResolutionMap (f : X ⟶ Y) :
    ((invariantsFunctor R G).mapHomologicalComplex _).map (shiftedResolutionMap f) =
      cochainsResMap (ContinuousMonoidHom.id G) f := by
  rw [cochainsResMap_id_eq]
  -- In each degree both sides are the map on invariants induced by
  -- `_root_.ContinuousCohomology.resolutionMap f (n + 1)`: `homogeneousCochainsFunctor` is by
  -- definition `resolution'Functor` followed by taking invariants degreewise.
  rfl

end ResolutionMaps

section ResolutionResMap

open TopRep

variable {k : Type u} [Ring k] [TopologicalSpace k]
  {G H : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →ₜ* G)
  {X : TopRep.{max v w} k G} {Y : TopRep.{max v w} k H}

/-- The chain map from the restriction along `φ` of the shifted coinduced resolution of `X` to the
shifted coinduced resolution of `Y` induced by a compatible pair, `F ↦ f ∘ F ∘ φ` in every degree.
Its components are the maps `resolutionResMap φ f` from which Mathlib builds the
cochain map `ContinuousCohomology.cochainsResMap φ f`. -/
noncomputable def shiftedResolutionResMap (f : TopRep.res (φ : H →* G) X ⟶ Y) :
    ((resFunctor (φ : H →* G)).mapHomologicalComplex _).obj (resolution' X) ⟶
      resolution' Y where
  f n := resolutionResMap φ f (n + 1)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    simp only [Functor.mapHomologicalComplex_obj_d, CochainComplex.of_d, resolution'd_eq]
    exact resolutionResMap_comp_d φ f (i + 1)

/-- The degree-`n` component of `shiftedResolutionResMap φ f` is the map induced by the compatible
pair on the `(n + 1)`-st term of the coinduced resolution. -/
@[simp]
theorem shiftedResolutionResMap_f (f : TopRep.res (φ : H →* G) X ⟶ Y) (n : ℕ) :
    (shiftedResolutionResMap φ f).f n = resolutionResMap φ f (n + 1) :=
  (rfl)

end ResolutionResMap

section InjectiveResolutionMap

variable {k : Type u} [Ring k] [TopologicalSpace k]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (φ : G →ₜ* H) {Y : TopRep.{max v w} k H} {X : TopRep.{max v w} k G}
  (ι : TopRep.res φ Y ⟶ X)

/-- A surjective group map and an injective coefficient pair induce injective maps on every term
of the coinduced resolutions. -/
theorem resolutionMap_injective (hφ : Function.Surjective φ) (hι : Function.Injective ι.hom) :
    ∀ n : ℕ, Function.Injective (resolutionResMap φ ι n).hom
  | 0 => hι
  | n + 1 => fun F F' h ↦ by
    ext q
    obtain ⟨g, rfl⟩ := hφ q
    exact resolutionMap_injective hφ hι n (DFunLike.congr_fun h g)

/-- The map on homogeneous cochains induced by a surjective group map and an injective coefficient
pair is injective in every degree. -/
theorem cochainsMap_f_injective (hφ : Function.Surjective φ)
    (hι : Function.Injective ι.hom) (n : ℕ) :
    Function.Injective ((cochainsResMap φ ι).f n) := fun _ _ h ↦
  Subtype.ext (resolutionMap_injective φ ι hφ hι (n + 1) (congrArg Subtype.val h))

end InjectiveResolutionMap

section Composition

variable {k : Type u} [Ring k] [TopologicalSpace k]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- On the coinduced resolutions, the maps induced by two composable coefficient morphisms compose
to the map induced by their composite `e`, elementwise. This is Mathlib's
`ContinuousCohomology.resolutionMap_comp`, read on elements, with the composite passed as `e`
together with the equation `h`. -/
theorem resolutionMap_id_apply_of_comp_eq {X Y Z : TopRep.{v} k G} (a : X ⟶ Y)
    (b : Y ⟶ Z) {e : X ⟶ Z} (h : a ≫ b = e) (i : ℕ) (x : (TopRep.resolutionX X i).V) :
    (resolutionMap b i).hom ((resolutionMap a i).hom x) = (resolutionMap e i).hom x := by
  subst h
  exact (ConcreteCategory.congr_hom (resolutionMap_comp a b i) x).symm

/-- On homogeneous cochains, the maps induced by two composable coefficient morphisms compose to
the map induced by their composite `e`, elementwise: Mathlib's
`ContinuousCohomology.cochainsResMap_comp` at the identity of `G`, stated as
`resolutionMap_id_apply_of_comp_eq` is. -/
theorem cochainsMap_id_apply_of_comp_eq {X Y Z : TopRep.{v} k G} (a : X ⟶ Y)
    (b : Y ⟶ Z) {e : X ⟶ Z} (h : a ≫ b = e) (n : ℕ)
    (x : (TopRep.homogeneousCochains X).X n) :
    (cochainsResMap (ContinuousMonoidHom.id G) b).f n
        ((cochainsResMap (ContinuousMonoidHom.id G) a).f n x) =
      (cochainsResMap (ContinuousMonoidHom.id G) e).f n x := by
  subst h
  rw [cochainsResMap_id_eq, cochainsResMap_id_eq, cochainsResMap_id_eq, Functor.map_comp,
    HomologicalComplex.comp_f, ConcreteCategory.comp_apply]

end Composition

variable (R : Type u) [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable {R} in
/-- Two compatible pairs with equal homomorphisms and equal coefficient maps induce the same map on
continuous cohomology; the continuous counterpart of `groupCohomology.map_congr`. -/
theorem map_congr {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep R G} {Y : TopRep R H} {φ ψ : H →ₜ* G} (hφ : φ = ψ)
    {f : TopRep.res (φ : H →* G) X ⟶ Y} {g : TopRep.res (ψ : H →* G) X ⟶ Y} (hfg : HEq f g)
    (n : ℕ) :
    _root_.ContinuousCohomology.resMap φ f n = _root_.ContinuousCohomology.resMap ψ g n := by
  subst hφ
  rw [eq_of_heq hfg]

variable {R} in
/-- Two compatible pairs with equal homomorphisms and coefficient maps that agree pointwise induce
the same map on continuous cohomology: the elementwise form of `map_congr`, for coefficient maps
over homomorphisms that are only propositionally equal. -/
theorem map_congr_of_hom_apply {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep R G} {Y : TopRep R H} {φ ψ : H →ₜ* G} (hφ : φ = ψ)
    (f : TopRep.res (φ : H →* G) X ⟶ Y) (g : TopRep.res (ψ : H →* G) X ⟶ Y)
    (hfg : ∀ x : X, f.hom x = g.hom x) (n : ℕ) :
    _root_.ContinuousCohomology.resMap φ f n = _root_.ContinuousCohomology.resMap ψ g n := by
  subst hφ
  rw [TopRep.hom_ext (DFunLike.ext _ _ hfg)]

section CoeffMap

variable {R}

/-- A coefficient map: the map on continuous cohomology induced by a morphism of topological
`G`-representations. It is the instance of `ContinuousCohomology.resMap` at `φ = id`. -/
noncomputable def coeffMap {X Y : TopRep R G} (f : X ⟶ Y) (n : ℕ) :
    continuousCohomology n X ⟶ continuousCohomology n Y :=
  _root_.ContinuousCohomology.resMap (X := X) (ContinuousMonoidHom.id G) f n

-- Not `@[simp]`: `coeffMap` is the intended normal form, and this lemma unfolds it.
/-- The defining equation of `coeffMap`: it is `ContinuousCohomology.resMap` at `φ = id`. -/
theorem coeffMap_def {X Y : TopRep R G} (f : X ⟶ Y) (n : ℕ) :
    coeffMap f n = _root_.ContinuousCohomology.resMap (X := X) (ContinuousMonoidHom.id G) f n :=
  (rfl)

/-- The coefficient map of `f` is induced on the cohomology of invariants by the chain map
`shiftedResolutionMap f` of shifted coinduced resolutions. -/
theorem homologyMap_shiftedResolutionMap {X Y : TopRep.{max v w} R G} (f : X ⟶ Y) (n : ℕ) :
    HomologicalComplex.homologyMap
        (((TopRep.invariantsFunctor R G).mapHomologicalComplex _).map
          (shiftedResolutionMap f)) n = coeffMap f n := by
  rw [mapHomologicalComplex_map_shiftedResolutionMap, coeffMap_def]
  -- `resMap φ f n` is by definition `homologyMap (cochainsResMap φ f) n` (Mathlib's `resMap_eq`,
  -- which `rw` cannot apply here: the source `res (.id G) X` is `X` only definitionally).
  rfl

/-- Coefficient maps preserve identities. -/
@[simp]
theorem coeffMap_id (X : TopRep R G) (n : ℕ) : coeffMap (𝟙 X) n = 𝟙 _ :=
  _root_.ContinuousCohomology.resMap_id X n

/-- Coefficient maps preserve composition. -/
@[reassoc]
theorem coeffMap_comp {X Y Z : TopRep R G} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    coeffMap (f ≫ g) n = coeffMap f n ≫ coeffMap g n :=
  _root_.ContinuousCohomology.resMap_comp (X := X) (ContinuousMonoidHom.id G)
    (ContinuousMonoidHom.id G) f g n

/-- **Naturality of compatible-pair maps in the coefficients**: for compatible pairs `(φ, f)` and
`(φ, f')` and coefficient morphisms `a`, `b` forming a commutative square
`res φ a ≫ f' = f ≫ b`, the induced maps satisfy
`resMap φ f ≫ coeffMap b = coeffMap a ≫ resMap φ f'`. -/
@[reassoc]
theorem map_comp_coeffMap {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X X' : TopRep R G} {Y Y' : TopRep R H} (φ : H →ₜ* G) (f : TopRep.res (φ : H →* G) X ⟶ Y)
    (f' : TopRep.res (φ : H →* G) X' ⟶ Y') (a : X ⟶ X') (b : Y ⟶ Y')
    (h : (TopRep.resFunctor (φ : H →* G)).map a ≫ f' = f ≫ b) (n : ℕ) :
    _root_.ContinuousCohomology.resMap φ f n ≫ coeffMap b n =
      coeffMap a n ≫ _root_.ContinuousCohomology.resMap φ f' n := by
  rw [coeffMap_def, coeffMap_def,
    ← _root_.ContinuousCohomology.resMap_comp φ (ContinuousMonoidHom.id H) f b n,
    ← _root_.ContinuousCohomology.resMap_comp (ContinuousMonoidHom.id G) φ a f' n]
  -- Both composite group homomorphisms are `φ`, and the coefficient square is `h`.
  exact map_congr (ContinuousMonoidHom.ext fun _ ↦ rfl) (heq_of_eq h.symm) n

end CoeffMap

variable (G)

-- Exposed: the generated `@[simps]` field lemmas are `rfl`-proofs about this body.
/-- The `n`-th continuous cohomology of a topological group `G` as a functor in the coefficients.
Its action on morphisms is `coeffMap`; the continuous counterpart of `groupCohomology.functor`. -/
@[expose, simps]
noncomputable def continuousCohomologyFunctor (n : ℕ) : TopRep R G ⥤ TopModuleCat R where
  obj X := continuousCohomology n X
  map f := coeffMap f n
  map_id X := coeffMap_id X n
  map_comp f g := coeffMap_comp f g n

variable {G}

section Res

variable (S : Subgroup G)

variable {R}

/-- Restriction to a subgroup, the first named instance of `ContinuousCohomology.resMap`. -/
noncomputable def res (X : TopRep R G) (n : ℕ) :
    continuousCohomology n X ⟶
      continuousCohomology n (TopRep.res (S.subtype : S →* G) X) :=
  _root_.ContinuousCohomology.resMap (ContinuousMonoidHom.subgroupSubtype S) (𝟙 _) n

-- Not `@[simp]`: `res` is the intended normal form, and this lemma unfolds it.
/-- The defining equation of `res`: it is `ContinuousCohomology.resMap` for the compatible pair
consisting of the inclusion `S ↪ G` and the identity of the coefficients. -/
theorem res_def (X : TopRep R G) (n : ℕ) :
    res S X n = _root_.ContinuousCohomology.resMap (X := X)
      (ContinuousMonoidHom.subgroupSubtype S) (𝟙 (TopRep.res (S.subtype : S →* G) X)) n :=
  (rfl)

/-- Restriction is natural in the coefficients. -/
@[reassoc]
theorem coeffMap_comp_res {X Y : TopRep R G} (f : X ⟶ Y) (n : ℕ) :
    coeffMap f n ≫ res S Y n = res S X n ≫ coeffMap ((TopRep.resFunctor S.subtype).map f) n :=
  (_root_.ContinuousCohomology.resMap_comp (X := X) (ContinuousMonoidHom.id G)
        (ContinuousMonoidHom.subgroupSubtype S) f (𝟙 _) n).symm.trans
    (_root_.ContinuousCohomology.resMap_comp (X := X) (ContinuousMonoidHom.subgroupSubtype S)
      (ContinuousMonoidHom.id S) (𝟙 _) ((TopRep.resFunctor S.subtype).map f) n)

variable (R) in
/-- Restriction to a subgroup, as a natural transformation of functors on `TopRep R G`; the
continuous counterpart of `groupCohomology.resNatTrans`. -/
noncomputable def resNatTrans (n : ℕ) :
    continuousCohomologyFunctor R G n ⟶
      TopRep.resFunctor (S.subtype : S →* G) ⋙ continuousCohomologyFunctor R S n where
  app X := res S X n
  -- `by apply`: the proof is then checked against the field's type once, instead of three times
  -- by the structure-instance elaborator (6.0 s to 2.6 s). The elaborated value is unchanged.
  naturality _ _ f := by apply coeffMap_comp_res S f n

/-- The component at `X` of the restriction natural transformation is restriction `res S X n`. -/
@[simp]
theorem resNatTrans_app (X : TopRep R G) (n : ℕ) : (resNatTrans R S n).app X = res S X n :=
  (rfl)

/-- Restricting to `S` and then to a subgroup `T` of `S` is restriction along the composite
inclusion. -/
@[reassoc]
theorem res_comp_res (T : Subgroup S) (X : TopRep R G) (n : ℕ) :
    res S X n ≫ res T (TopRep.res (S.subtype : S →* G) X) n =
      -- Ascribed: otherwise an open `max v ?w` universe sends `=` into a slow coercion search.
      -- (This follows the ascription idiom of #8346.)
      (_root_.ContinuousCohomology.resMap (X := X)
        ((ContinuousMonoidHom.subgroupSubtype S).comp (ContinuousMonoidHom.subgroupSubtype T))
        (𝟙 (TopRep.res (T.subtype : T →* S) (TopRep.res (S.subtype : S →* G) X))) n :) := by
  refine (_root_.ContinuousCohomology.resMap_comp (X := X) (ContinuousMonoidHom.subgroupSubtype S)
      (ContinuousMonoidHom.subgroupSubtype T) (𝟙 _) (𝟙 _) n).symm.trans
    (map_congr rfl (heq_of_eq ?_) n)
  ext v
  rfl

/-- **Restriction to a subgroup of index one is injective**, in every degree and for all
coefficients. -/
theorem res_injective_of_index_eq_one {S : Subgroup G} (hS : S.index = 1) (X : TopRep R G)
    (n : ℕ) : Function.Injective (res S X n) := by
  let ι : G →ₜ* S :=
    ⟨(MonoidHom.id G).codRestrict S fun g ↦ by simp [Subgroup.index_eq_one.1 hS],
      continuous_id.subtype_mk _⟩
  refine Function.LeftInverse.injective
    (g := _root_.ContinuousCohomology.resMap ι (𝟙 X) n) fun a ↦ ?_
  -- The composite `G → S → G` is the identity of `G`, over the identity of the coefficients.
  have h : _root_.ContinuousCohomology.resMap (X := X)
      ((ContinuousMonoidHom.subgroupSubtype S).comp ι)
      ((TopRep.resFunctor (ι : G →* S)).map (𝟙 (TopRep.res (S.subtype : S →* G) X)) ≫ 𝟙 X) n =
      _root_.ContinuousCohomology.resMap (ContinuousMonoidHom.id G) (𝟙 X) n :=
    map_congr_of_hom_apply (ContinuousMonoidHom.ext fun _ ↦ rfl) _ _ (fun _ ↦ rfl) n
  have ha := ConcreteCategory.congr_hom ((_root_.ContinuousCohomology.resMap_comp (X := X)
    (ContinuousMonoidHom.subgroupSubtype S) ι (𝟙 _) (𝟙 X) n).symm.trans
      (h.trans (_root_.ContinuousCohomology.resMap_id X n))) a
  rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at ha

end Res

section ResLE

variable {R} {H S : Subgroup G}

/-- Restriction along the inclusion of a subgroup `H` into a larger subgroup `S`, from the
cohomology of `S` to that of `H`; the instance of `ContinuousCohomology.resMap` at the inclusion
`H ↪ S` and the identity of the coefficients, both subgroups carrying the subspace topology. -/
noncomputable def resLE (h : H ≤ S) (X : TopRep R G) (n : ℕ) :
    continuousCohomology n (TopRep.res (S.subtype : S →* G) X) ⟶
      continuousCohomology n (TopRep.res (H.subtype : H →* G) X) :=
  _root_.ContinuousCohomology.resMap (ContinuousMonoidHom.subgroupInclusion h)
    (𝟙 (TopRep.res (H.subtype : H →* G) X)) n

-- Not `@[simp]`: `resLE` is the intended normal form, and this lemma unfolds it.
/-- The defining equation of `resLE`: it is `ContinuousCohomology.resMap` for the compatible pair
consisting of the inclusion `H ↪ S` and the identity of the coefficients. -/
theorem resLE_def (h : H ≤ S) (X : TopRep R G) (n : ℕ) :
    resLE h X n = _root_.ContinuousCohomology.resMap (ContinuousMonoidHom.subgroupInclusion h)
      (𝟙 (TopRep.res (H.subtype : H →* G) X)) n :=
  (rfl)

/-- Restriction along the inclusion `H ↪ S` is natural in the coefficients. -/
@[reassoc]
theorem coeffMap_comp_resLE (h : H ≤ S) {X Y : TopRep R G} (f : X ⟶ Y) (n : ℕ) :
    coeffMap ((TopRep.resFunctor (S.subtype : S →* G)).map f) n ≫ resLE h Y n =
      resLE h X n ≫ coeffMap ((TopRep.resFunctor (H.subtype : H →* G)).map f) n :=
  (_root_.ContinuousCohomology.resMap_comp (X := TopRep.res (S.subtype : S →* G) X)
        (ContinuousMonoidHom.id S) (ContinuousMonoidHom.subgroupInclusion h)
        ((TopRep.resFunctor (S.subtype : S →* G)).map f) (𝟙 _) n).symm.trans
    (_root_.ContinuousCohomology.resMap_comp (X := TopRep.res (S.subtype : S →* G) X)
      (ContinuousMonoidHom.subgroupInclusion h) (ContinuousMonoidHom.id H) (𝟙 _)
      ((TopRep.resFunctor (H.subtype : H →* G)).map f) n)

/-- Restricting to `S` and then to a subgroup `H ≤ S` is restriction to `H`. -/
@[reassoc (attr := simp)]
theorem res_comp_resLE (h : H ≤ S) (X : TopRep R G) (n : ℕ) :
    res S X n ≫ resLE h X n = res H X n := by
  refine (_root_.ContinuousCohomology.resMap_comp (X := X) (ContinuousMonoidHom.subgroupSubtype S)
      (ContinuousMonoidHom.subgroupInclusion h) (𝟙 _) (𝟙 _) n).symm.trans
    (map_congr (ContinuousMonoidHom.subgroupSubtype_comp_subgroupInclusion h) (heq_of_eq ?_) n)
  ext v
  rfl

/-- Restriction along the inclusion of a subgroup into itself is the identity. -/
@[simp]
theorem resLE_refl (X : TopRep R G) (n : ℕ) : resLE (le_refl H) X n = 𝟙 _ :=
  (map_congr (ContinuousMonoidHom.subgroupInclusion_refl H) (heq_of_eq rfl) n).trans
    (_root_.ContinuousCohomology.resMap_id _ n)

/-- Restricting from `T` to `S` and then to `H`, for subgroups `H ≤ S ≤ T`, is restricting from
`T` to `H`: the transition maps of the system of the `Hⁿ(S, X)` over the subgroups containing `H`
compose. -/
@[reassoc (attr := simp)]
theorem resLE_comp_resLE {T : Subgroup G} (hHS : H ≤ S) (hST : S ≤ T) (X : TopRep R G) (n : ℕ) :
    resLE hST X n ≫ resLE hHS X n = resLE (hHS.trans hST) X n := by
  refine (_root_.ContinuousCohomology.resMap_comp (X := TopRep.res (T.subtype : T →* G) X)
      (ContinuousMonoidHom.subgroupInclusion hST) (ContinuousMonoidHom.subgroupInclusion hHS)
      (𝟙 _) (𝟙 _) n).symm.trans
    (map_congr (ContinuousMonoidHom.subgroupInclusion_comp_subgroupInclusion hHS hST)
      (heq_of_eq ?_) n)
  ext v
  rfl

end ResLE

section Infl

variable (N : Subgroup G) [N.Normal]

variable {R}

/-- Inflation along `G → G ⧸ N`, the second named instance of `ContinuousCohomology.resMap`: the
coefficients on the quotient are the `N`-invariants `Xᴺ`, and the compatible pair is the quotient
homomorphism together with the inclusion `Xᴺ ↪ X`. -/
noncomputable def infl (X : TopRep R G) (n : ℕ) :
    continuousCohomology n (TopRep.quotientToInvariants X N) ⟶ continuousCohomology n X :=
  _root_.ContinuousCohomology.resMap (Subgroup.quotientMkContinuousMonoidHom N)
    (eqToHom (congrArg (fun ψ => TopRep.res ψ (TopRep.quotientToInvariants X N))
      (Subgroup.coe_quotientMkContinuousMonoidHom N)) ≫ TopRep.quotientToInvariantsι X N) n

-- Not `@[simp]`: `infl` is the intended normal form, and this lemma unfolds it.
/-- The defining equation of `infl`: it is `ContinuousCohomology.resMap` for the compatible pair
consisting of the quotient homomorphism `G → G ⧸ N` and the inclusion `Xᴺ ↪ X`. -/
theorem infl_def (X : TopRep R G) (n : ℕ) :
    infl N X n =
      -- Ascribed: otherwise an open `max v ?w` universe sends `=` into a slow coercion search.
      -- (This follows the ascription idiom of #8346.)
      (_root_.ContinuousCohomology.resMap (X := TopRep.quotientToInvariants X N) (Y := X)
        (Subgroup.quotientMkContinuousMonoidHom N) (eqToHom (congrArg (fun ψ => TopRep.res ψ
          (TopRep.quotientToInvariants X N))
      (Subgroup.coe_quotientMkContinuousMonoidHom N)) ≫ TopRep.quotientToInvariantsι X N) n :) :=
  (rfl)

/-- Inflation is natural in the coefficients. -/
@[reassoc]
theorem coeffMap_comp_infl {X Y : TopRep R G} (f : X ⟶ Y) (n : ℕ) :
    coeffMap (TopRep.quotientToInvariantsMap f N) n ≫ infl N Y n =
      -- Ascribed: otherwise an open `max v ?w` universe sends `=` into a slow coercion search.
      -- (This follows the ascription idiom of #8346.)
      (infl N X n ≫ coeffMap f n :) := by
  -- Ascribed so the chain elaborates before it is unified with the goal; otherwise the goal is
  -- propagated into both `Eq.trans` and checked repeatedly (0.15 s).
  refine ((_root_.ContinuousCohomology.resMap_comp (X := TopRep.quotientToInvariants X N)
      (Y := TopRep.quotientToInvariants Y N) (Z := Y) (ContinuousMonoidHom.id (G ⧸ N))
      (Subgroup.quotientMkContinuousMonoidHom N) (TopRep.quotientToInvariantsMap f N)
      (eqToHom (congrArg (fun ψ => TopRep.res ψ (TopRep.quotientToInvariants Y N))
      (Subgroup.coe_quotientMkContinuousMonoidHom N)) ≫ TopRep.quotientToInvariantsι Y N)
        n).symm.trans (Eq.trans ?_
    (_root_.ContinuousCohomology.resMap_comp (X := TopRep.quotientToInvariants X N) (Y := X)
      (Z := Y)
      (Subgroup.quotientMkContinuousMonoidHom N) (ContinuousMonoidHom.id G)
      (eqToHom (congrArg (fun ψ => TopRep.res ψ (TopRep.quotientToInvariants X N))
      (Subgroup.coe_quotientMkContinuousMonoidHom N)) ≫ TopRep.quotientToInvariantsι X N) f n)) :)
  -- Ascribed for the same reason (0.03 s).
  apply map_congr rfl ?_ n
  apply heq_of_eq
  -- Make the restriction functor and its equality transports explicit after map_congr.
  -- This aligns the source and target objects with eqToHom_naturality_assoc; rewriting the
  -- original coerced map expression does not expose that naturality pattern.
  change (TopRep.resFunctor (Subgroup.quotientMkContinuousMonoidHom N : G →* G ⧸ N)).map
      (X := TopRep.quotientToInvariants X N) (Y := TopRep.quotientToInvariants Y N)
      (TopRep.quotientToInvariantsMap f N) ≫
        eqToHom (congrArg (fun ψ => TopRep.res ψ (TopRep.quotientToInvariants Y N))
          (Subgroup.coe_quotientMkContinuousMonoidHom N)) ≫ TopRep.quotientToInvariantsι Y N =
    (eqToHom (congrArg (fun ψ => TopRep.res ψ (TopRep.quotientToInvariants X N))
      (Subgroup.coe_quotientMkContinuousMonoidHom N)) ≫ TopRep.quotientToInvariantsι X N) ≫ f
  rw [eqToHom_naturality_assoc (fun ψ =>
    (TopRep.resFunctor ψ).map (TopRep.quotientToInvariantsMap f N))
      (Subgroup.coe_quotientMkContinuousMonoidHom N)]
  rw [TopRep.quotientToInvariantsMap_comp_quotientToInvariantsι]
  exact (Category.assoc _ _ _).symm

variable (R) in
/-- Inflation, as a natural transformation of functors on `TopRep R G`; the continuous counterpart
of `groupCohomology.infNatTrans`. -/
noncomputable def inflNatTrans (n : ℕ) :
    TopRep.quotientToInvariantsFunctor R G N ⋙ continuousCohomologyFunctor R (G ⧸ N) n ⟶
      continuousCohomologyFunctor R G n where
  app X := infl N X n
  -- `by apply`, as in `resNatTrans` (6.1 s to 2.6 s). The elaborated value is unchanged.
  naturality _ _ f := by apply coeffMap_comp_infl N f n

/-- The component at `X` of the inflation natural transformation is inflation `infl N X n`. -/
@[simp]
theorem inflNatTrans_app (X : TopRep R G) (n : ℕ) : (inflNatTrans R N n).app X =
    -- Ascribed: otherwise an open `max v ?w` universe sends `=` into a slow coercion search.
    -- (This follows the ascription idiom of #8346.)
    (infl N X n :) :=
  (rfl)

/-- Inflating from `(G ⧸ N) ⧸ P` to `G ⧸ N` and then from `G ⧸ N` to `G` is the map induced by the
composite quotient homomorphism together with the composite inclusion `(Xᴺ)ᴾ ↪ Xᴺ ↪ X` of
coefficients. -/
@[reassoc]
theorem infl_comp_infl (P : Subgroup (G ⧸ N)) [P.Normal] (X : TopRep R G) (n : ℕ) :
    infl P (TopRep.quotientToInvariants X N) n ≫ infl N X n =
      _root_.ContinuousCohomology.resMap
        ((Subgroup.quotientMkContinuousMonoidHom P).comp (Subgroup.quotientMkContinuousMonoidHom N))
        ((TopRep.resFunctor (Subgroup.quotientMkContinuousMonoidHom N : G →* G ⧸ N)).map
            (eqToHom (congrArg (fun ψ => TopRep.res ψ (TopRep.quotientToInvariants
              (TopRep.quotientToInvariants X N) P))
      (Subgroup.coe_quotientMkContinuousMonoidHom P)) ≫ TopRep.quotientToInvariantsι
        (TopRep.quotientToInvariants X N) P) ≫
          (eqToHom (congrArg (fun ψ => TopRep.res ψ (TopRep.quotientToInvariants X N))
      (Subgroup.coe_quotientMkContinuousMonoidHom N)) ≫ TopRep.quotientToInvariantsι X N)) n :=
  (_root_.ContinuousCohomology.resMap_comp (Subgroup.quotientMkContinuousMonoidHom P)
    (Subgroup.quotientMkContinuousMonoidHom N)
    (eqToHom (congrArg (fun ψ => TopRep.res ψ (TopRep.quotientToInvariants
      (TopRep.quotientToInvariants X N) P))
      (Subgroup.coe_quotientMkContinuousMonoidHom P)) ≫ TopRep.quotientToInvariantsι
        (TopRep.quotientToInvariants X N) P)
    (eqToHom (congrArg (fun ψ => TopRep.res ψ (TopRep.quotientToInvariants X N))
      (Subgroup.coe_quotientMkContinuousMonoidHom N)) ≫ TopRep.quotientToInvariantsι X N) n).symm

end Infl

section InflFactor

variable {R} {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- **Restriction along a homomorphism killing a normal subgroup lands in the inflated classes.**
If `φ : H →ₜ* G` is trivial on a normal subgroup `N` of `H`, then every class in the image of
`Hⁿ(G, X) → Hⁿ(H, X)` along `φ` is inflated from `Hⁿ(H ⧸ N, Xᴺ)`: `N` acts trivially on the
restriction of `X`, and `φ` factors through `H ⧸ N`. -/
theorem range_map_le_range_infl (φ : H →ₜ* G) (N : Subgroup H) [N.Normal] (hN : N ≤ φ.ker)
    (X : TopRep R G) (n : ℕ) :
    LinearMap.range (_root_.ContinuousCohomology.resMap φ (𝟙 _) n).hom.toLinearMap ≤
      LinearMap.range (infl N (TopRep.res (φ : H →* G) X) n).hom.toLinearMap := by
  let φbar : H ⧸ N →ₜ* G := φ.quotientLift N hN
  -- `N` acts trivially on the restriction of `X` along `φ`
  have hinv (m : X) : m ∈ ((TopRep.res (φ : H →* G) X).ρ.restrict N.subtype).invariants :=
    ContRepresentation.mem_invariants_restrict.2 fun h hh ↦ by
      have h1 : φ h = 1 := hN hh
      simp [ContRepresentation.restrict_apply_apply, h1]
  let fbar : TopRep.res (φbar : H ⧸ N →* G) X ⟶
      TopRep.quotientToInvariants (TopRep.res (φ : H →* G) X) N := TopRep.ofHom
    { toContinuousLinearMap := (ContinuousLinearMap.id R X).codRestrict _ hinv
      isIntertwining' x := by
        induction x using QuotientGroup.induction_on with | H h => ?_
        ext m
        simp [φbar, ContRepresentation.restrict_apply_apply]
        -- Both sides are `X.ρ (φ h) m`: the coercion of `codRestrict` is the underlying map by
        -- definition. `ContinuousLinearMap.coe_codRestrict_apply` cannot rewrite this, since `simp`
        -- has restated the carrier of `hinv` in a definitionally equal but syntactically
        -- different form.
        rfl }
  -- the pair `(φ, 𝟙)` is the pair `(φbar, fbar)` followed by inflation
  have key : _root_.ContinuousCohomology.resMap φ (𝟙 _) n =
      _root_.ContinuousCohomology.resMap φbar fbar n ≫ infl N (TopRep.res (φ : H →* G) X) n := by
    rw [infl_def, ← _root_.ContinuousCohomology.resMap_comp]
    have hφ : φ = φbar.comp N.quotientMkContinuousMonoidHom := by
      ext h
      simp [φbar]
    refine map_congr_of_hom_apply hφ _ _ (fun m ↦ ?_) n
    -- `map_comp` types the composite at `TopRep.res (φbar.comp _) _`, so `TopRep.comp_apply`
    -- cannot rewrite it; `change` evaluates it.
    change m = (TopRep.quotientToInvariantsι (TopRep.res (φ : H →* G) X) N).hom
      ((eqToHom (congrArg (fun ψ => TopRep.res ψ (TopRep.quotientToInvariants
        (TopRep.res (φ : H →* G) X) N)) (Subgroup.coe_quotientMkContinuousMonoidHom N))).hom
          (fbar.hom m))
    rw [TopRep.eqToHom_hom_apply]
    -- The `cast` is along an equality of definitionally equal carriers, so it is the identity, and
    -- `fbar` and `quotientToInvariantsι` are both the identity on underlying vectors.
    rfl
  rw [key]
  rintro _ ⟨y, rfl⟩
  exact ⟨_, rfl⟩

end InflFactor

section Elementwise

variable {R} {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep R G} {Y : TopRep R H} (φ : H →ₜ* G) (f : TopRep.res (φ : H →* G) X ⟶ Y)

/-- The map induced by a compatible pair on the `(i + 1)`-st term of the coinduced resolution,
evaluated at a point of `H`: it is the map induced on the `i`-th term, applied to the value at the
image point, `(F ↦ f ∘ F ∘ φ)` read one level down. -/
@[simp]
theorem resolutionMap_succ_apply (i : ℕ) (F : (TopRep.resolutionX X (i + 1)).V) (h : H) :
    ((resolutionResMap φ f (i + 1)) F : C(H, (TopRep.resolutionX Y i).V)) h =
      (resolutionResMap φ f i) (F (φ h)) :=
  rfl

/-- The underlying resolution element of the image of a homogeneous cochain under the cochain map
of a compatible pair is the image of its underlying element under the resolution map. -/
theorem coe_cochainsMap_f_apply (i : ℕ) (v : (TopRep.homogeneousCochains X).X i) :
    Subtype.val ((_root_.ContinuousCohomology.cochainsResMap φ f).f i v) =
      (resolutionResMap φ f (i + 1)) v.val :=
  rfl

/-- The cochain map of a compatible pair in degree `0`: the image of a homogeneous `0`-cochain
takes at `h` the image under `f` of its value at `φ h`. -/
theorem cochainsMap_f_zero_apply (v : (TopRep.homogeneousCochains X).X 0) (h : H) :
    ((_root_.ContinuousCohomology.cochainsResMap φ f).f 0 v).val h = f.hom (v.val (φ h)) := by
  rw [coe_cochainsMap_f_apply, resolutionMap_succ_apply,
    resolutionResMap_zero]

/-- The cochain map of a compatible pair in degree `1`: the image of a homogeneous `1`-cochain
takes at `(h₀, h₁)` the image under `f` of its value at `(φ h₀, φ h₁)`. -/
theorem cochainsMap_f_one_apply (v : (TopRep.homogeneousCochains X).X 1) (h₀ h₁ : H) :
    ((_root_.ContinuousCohomology.cochainsResMap φ f).f 1 v).val h₀ h₁ =
      f.hom (v.val (φ h₀) (φ h₁)) := by
  rw [coe_cochainsMap_f_apply, resolutionMap_succ_apply, resolutionMap_succ_apply,
    resolutionResMap_zero]

/-- The map on continuous cohomology induced by a compatible pair, on the class of a cocycle: it
is the class of the image of the cocycle. -/
@[simp]
theorem map_π_apply (n : ℕ) (a : _root_.ContinuousCohomology.cocycles X n) :
    _root_.ContinuousCohomology.resMap φ f n (_root_.ContinuousCohomology.π X n a) =
      _root_.ContinuousCohomology.π Y n (_root_.ContinuousCohomology.cocyclesResMap φ f n a) := by
  have h := ConcreteCategory.congr_hom (_root_.ContinuousCohomology.π_resMap φ f n) a
  simpa only [ConcreteCategory.comp_apply] using h

/-- The underlying cochain of the image of a cocycle under the cocycle map of a compatible pair is
the image of its underlying cochain under the cochain map. -/
theorem iCycles_cocyclesMap_apply (n : ℕ) (a : _root_.ContinuousCohomology.cocycles X n) :
    (TopRep.homogeneousCochains Y).iCycles n (_root_.ContinuousCohomology.cocyclesResMap φ f n a) =
      (_root_.ContinuousCohomology.cochainsResMap φ f).f n
        ((TopRep.homogeneousCochains X).iCycles n a) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (_root_.ContinuousCohomology.cochainsResMap φ f) n) a
  simpa only [ConcreteCategory.comp_apply] using h

/-- A mapped homogeneous one-cocycle is evaluated by applying the underlying additive coefficient
map after precomposing both arguments with the group homomorphism. -/
theorem iCycles_cocyclesMap_one_apply (a : _root_.ContinuousCohomology.cocycles X 1)
    (f' : X.V →+ Y.V) (hf : ∀ m, f.hom m = f' m) (h₀ h₁ : H) :
    ((TopRep.homogeneousCochains Y).iCycles 1
        (_root_.ContinuousCohomology.cocyclesResMap φ f 1 a)).val h₀ h₁ =
      f' (((TopRep.homogeneousCochains X).iCycles 1 a).val (φ h₀) (φ h₁)) := by
  rw [iCycles_cocyclesMap_apply, coe_cochainsMap_f_apply,
    resolutionMap_succ_apply, resolutionMap_succ_apply,
    resolutionResMap_zero, hf]

/-- A mapped homogeneous two-cocycle is evaluated by applying the underlying additive coefficient
map after precomposing all three arguments with the group homomorphism. -/
theorem iCycles_cocyclesMap_two_apply (a : _root_.ContinuousCohomology.cocycles X 2)
    (f' : X.V →+ Y.V) (hf : ∀ m, f.hom m = f' m) (h₀ h₁ h₂ : H) :
    ((TopRep.homogeneousCochains Y).iCycles 2
        (_root_.ContinuousCohomology.cocyclesResMap φ f 2 a)).val h₀ h₁ h₂ =
      f' (((TopRep.homogeneousCochains X).iCycles 2 a).val
        (φ h₀) (φ h₁) (φ h₂)) := by
  rw [iCycles_cocyclesMap_apply, coe_cochainsMap_f_apply,
    resolutionMap_succ_apply, resolutionMap_succ_apply, resolutionMap_succ_apply,
    resolutionResMap_zero, hf]

/-- A coefficient map along an equality of coefficient objects is the transport along the induced
equality of cohomology groups. -/
@[simp]
theorem coeffMap_eqToHom {X Y : TopRep R G} (e : X = Y) (n : ℕ) :
    coeffMap (eqToHom e) n = eqToHom (congrArg (continuousCohomology n) e) := by
  subst e
  simp

end Elementwise

end ContinuousCohomology

end TauCeti
