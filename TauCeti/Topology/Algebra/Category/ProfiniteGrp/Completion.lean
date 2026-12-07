/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
public import TauCeti.CategoryTheory.Pro.Hom
public import TauCeti.Topology.Algebra.Category.ProfiniteGrp.Pro
public import TauCeti.Topology.Algebra.Group.Profinite.Completion

/-!
# The profinite completion of a pro-group

A small cofiltered diagram of groups `G : I ⥤ GrpCat` presents a pro-group. Its profinite
completion `TauCeti.proGroupProfiniteCompletion G` is the limit, in `ProfiniteGrp`, of the
profinite completions of the stages `G_i`. It is a genuine profinite group with its limit
topology; it is not the completion of the abstract inverse limit of the `G_i`, which can be much
smaller. For instance, the tower `ℤ ← ℤ ← ⋯` with all transition maps multiplication by `2` has
trivial abstract limit, while its completion is `∏_{ℓ ≠ 2} ℤ_ℓ`.

The completion has the universal property of the pro-group it completes, against profinite
targets. A continuous homomorphism from `proGroupProfiniteCompletion G` to a finite group comes
from a homomorphism out of a single stage, uniquely up to restriction to a later stage
(`TauCeti.proGroupProfiniteCompletion.homFiniteEquiv`):

`Hom_cont(proGroupProfiniteCompletion G, A) ≃ colim_i Hom(G_i, A)`.

A profinite group `H` is the limit of its finite quotients `H ⧸ N`, so continuous homomorphisms
into `H` are computed by the limit-colimit formula
(`TauCeti.proGroupProfiniteCompletion.homEquiv`)

`Hom_cont(proGroupProfiniteCompletion G, H) ≃ lim_N colim_i Hom(G_i, H ⧸ N)`,

whose right-hand side is the formula `Pro.homEquiv` for morphisms of pro-groups from `G` to the
pro-group `ProfiniteGrp.toPro.obj H` of finite quotients of `H`. This gives the bijection
`homProEquiv G H : Hom_cont(proGroupProfiniteCompletion G, H) ≃ Hom_Pro(G, toPro.obj H)`.
The morphism of pro-groups corresponding to the identity is the unit
`unit G : G ⟶ toPro.obj (proGroupProfiniteCompletion G)`, and `homProEquiv` is precomposition with
it (`homProEquiv_apply`). The unit is natural with respect to all morphisms of pro-groups, not only
those induced by maps of diagrams over a common index: a morphism `f : Pro.mk G ⟶ Pro.mk G'`
induces the continuous homomorphism `map f` of completions, functorially. When every `G_i` is
finite, the unit is an isomorphism (`isIso_unit`).

The pro-group of finite quotients of the completion is not replaced by the constant pro-group on
the abstract group `proGroupProfiniteCompletion G`: morphisms out of a constant pro-group would
see only the abstract group, not its topology.

## Main definitions

In the namespace `TauCeti.proGroupProfiniteCompletion`:

* `TauCeti.proGroupProfiniteCompletion G`: the profinite completion of the pro-group presented
  by `G`.
* `π G i`: its projection to the profinite completion of `G_i`.
* `homFiniteEquiv G A`: for a finite profinite group `A`, the bijection
  `Hom_cont(proGroupProfiniteCompletion G, A) ≃ colim_i Hom(G_i, A)`.
* `homEquiv G H`: for a profinite group `H`, the bijection
  `Hom_cont(proGroupProfiniteCompletion G, H) ≃ lim_N colim_i Hom(G_i, H ⧸ N)`.
* `homConstEquiv G A`: for a finite profinite group `A`, the bijection with the morphisms of
  pro-groups from `G` to the constant pro-group `A`.
* `homProEquiv G H`: the bijection
  `Hom_cont(proGroupProfiniteCompletion G, H) ≃ Hom_Pro(G, toPro.obj H)`.
* `unit G`: the morphism of pro-groups from `G` to the pro-group of finite quotients of its
  completion.
* `map f`: the continuous homomorphism of completions induced by a morphism of pro-groups.

## Main results

* `exists_π_comp_eq`: a continuous homomorphism to a finite group factors through the profinite
  completion of a stage.
* `homFiniteEquiv_comp`: naturality of `homFiniteEquiv` in the target.
* `homEquiv_π_apply`, `homEquiv_symm_apply_comp_proj`: the coordinates of `homEquiv` and of its
  inverse.
* `homProEquiv_comp_π`, `homProEquiv_symm_apply_comp_proj`: the stages of `homProEquiv` and of
  its inverse.
* `homProEquiv_apply`: `homProEquiv` is precomposition with the unit.
* `unit_comp_toProMap_map`, `map_id`, `map_comp`: naturality of the unit and functoriality of
  `map`; `map_lim_map_π`: `map` on the morphism induced by a natural transformation.
* `isIso_unit`: the unit of a system of finite groups is an isomorphism, and `inv_unit_comp_π`
  describes the stages of its inverse.

## References

* A. Schmidt and J. Stix, *Anabelian geometry with étale homotopy types*, Ann. of Math. 184
  (2016), discussion before Corollary 2.5.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe u

namespace TauCeti

open ProfiniteGrp

variable {I : Type u} [SmallCategory I]

/-- The profinite completion of the pro-group presented by a small diagram of groups `G`: the
limit in `ProfiniteGrp` of the profinite completions of the stages of `G`. -/
def proGroupProfiniteCompletion (G : I ⥤ GrpCat.{u}) : ProfiniteGrp.{u} :=
  Limits.limit (G ⋙ profiniteCompletion)

namespace proGroupProfiniteCompletion

variable (G : I ⥤ GrpCat.{u})

/-- The projection from the profinite completion of `G` to the profinite completion of its stage
`G_i`. -/
def π (i : I) : proGroupProfiniteCompletion G ⟶ profiniteCompletion.obj (G.obj i) :=
  limit.π (G ⋙ profiniteCompletion) i

/-- The projections commute with the completed transition maps. This is not a `simp` lemma:
`ProfiniteGrp.profiniteCompletion_map` rewrites its left-hand side. -/
@[reassoc]
theorem π_comp_map {i j : I} (a : i ⟶ j) :
    π G i ≫ profiniteCompletion.map (G.map a) = π G j :=
  limit.w (G ⋙ profiniteCompletion) a

/-- The cone of projections from the profinite completion of `G`. The body is exposed so that
its vertex and legs are definitionally `proGroupProfiniteCompletion G` and `π G i` in `cone_pt`
and `cone_π_app`. -/
@[expose]
def cone : Cone (G ⋙ profiniteCompletion) where
  pt := proGroupProfiniteCompletion G
  π :=
    { app := π G
      naturality := fun _ _ a ↦ (Category.id_comp (π G _)).trans (π_comp_map G a).symm }

@[simp]
theorem cone_pt : (cone G).pt = proGroupProfiniteCompletion G := (rfl)

@[simp]
theorem cone_π_app (i : I) : (cone G).π.app i = π G i := (rfl)

/-- The profinite completion of `G` is the limit of the profinite completions of its stages. -/
def isLimit : IsLimit (cone G) :=
  -- `cone G` is `limit.cone` with its legs renamed `π G i`.
  limit.isLimit (G ⋙ profiniteCompletion)

variable {G} in
/-- Morphisms into the profinite completion of `G` are determined by their projections. -/
@[ext]
theorem hom_ext {X : ProfiniteGrp.{u}} {f g : X ⟶ proGroupProfiniteCompletion G}
    (h : ∀ i, f ≫ π G i = g ≫ π G i) : f = g :=
  (isLimit G).hom_ext h

variable [IsCofiltered I]

section Finite

variable {A : ProfiniteGrp.{u}} [Finite A]

/-- Every continuous homomorphism from the profinite completion of `G` to a finite group factors
through the profinite completion of a stage of `G`. -/
theorem exists_π_comp_eq (f : proGroupProfiniteCompletion G ⟶ A) :
    ∃ (i : I) (g : profiniteCompletion.obj (G.obj i) ⟶ A), π G i ≫ g = f := by
  obtain ⟨i, g, hg⟩ := exists_comp_eq_of_isLimit.{u, u} (isLimit G) f.hom
  exact ⟨i, ofHom g, ProfiniteGrp.hom_ext hg⟩

variable (A)

/-- Homomorphisms from the stages `G_i` to `A` are continuous homomorphisms from their profinite
completions to `A`, naturally in `i`. -/
private def homFiniteDiagramIso :
    G.op ⋙ yoneda.obj ((forget₂ ProfiniteGrp GrpCat).obj A) ≅
      (G ⋙ profiniteCompletion).op ⋙ yoneda.obj A :=
  NatIso.ofComponents (fun _ ↦ (ProfiniteCompletion.adjunction.homEquiv _ _).symm.toIso)
    (fun a ↦ by
      ext φ
      simp [-profiniteCompletion_map, Adjunction.homEquiv_naturality_left_symm])

/-- The cocone over `i ↦ (G_i ⟶ A)` with vertex `proGroupProfiniteCompletion G ⟶ A`, sending `φ`
to its extension to the profinite completion of `G_i` composed with `π G i`, is a colimit cocone:
this is `ProfiniteGrp.isColimitMapCoconeOpYonedaObj` transported along `homFiniteDiagramIso`. -/
private def isColimitHomFiniteCocone :
    IsColimit ((Cocone.precompose (homFiniteDiagramIso G A).hom).obj
      ((yoneda.obj A).mapCocone (cone G).op)) :=
  (IsColimit.precomposeHomEquiv _ _).symm (isColimitMapCoconeOpYonedaObj.{u, u} (isLimit G) A)

/-- For a finite profinite group `A`, continuous homomorphisms from the profinite completion of
`G` to `A` are the filtered colimit of homomorphisms from the stages of `G` to `A`. -/
def homFiniteEquiv :
    (proGroupProfiniteCompletion G ⟶ A) ≃
      colimit (G.op ⋙ yoneda.obj ((forget₂ ProfiniteGrp GrpCat).obj A)) :=
  ((colimit.isColimit _).coconePointUniqueUpToIso (isColimitHomFiniteCocone G A)).toEquiv.symm

/-- The inverse of `homFiniteEquiv` sends the class of a stage homomorphism `φ` to its extension
to the profinite completion of the stage, composed with the projection. -/
@[simp]
theorem homFiniteEquiv_symm_ι {i : I} (φ : G.obj i ⟶ (forget₂ ProfiniteGrp GrpCat).obj A) :
    dsimp% (homFiniteEquiv G A).symm
        (colimit.ι (G.op ⋙ yoneda.obj ((forget₂ ProfiniteGrp GrpCat).obj A)) (op i) φ) =
      π G i ≫ (ProfiniteCompletion.adjunction.homEquiv _ _).symm φ :=
  ConcreteCategory.congr_hom ((colimit.isColimit _).comp_coconePointUniqueUpToIso_hom
    (isColimitHomFiniteCocone G A) (op i)) φ

/-- `homFiniteEquiv` sends `π G i ≫ g` to the class of the restriction of `g` to `G_i`. -/
@[simp]
theorem homFiniteEquiv_π_comp {i : I} (g : profiniteCompletion.obj (G.obj i) ⟶ A) :
    homFiniteEquiv G A (π G i ≫ g) =
      colimit.ι (G.op ⋙ yoneda.obj ((forget₂ ProfiniteGrp GrpCat).obj A)) (op i)
        (ProfiniteCompletion.adjunction.homEquiv _ _ g) := by
  rw [← Equiv.eq_symm_apply, homFiniteEquiv_symm_ι]
  simp

variable {A} in
/-- `homFiniteEquiv` is natural in the finite target: postcomposition with `h : A ⟶ B` becomes
postcomposition of stage homomorphisms with `h`. -/
theorem homFiniteEquiv_comp {B : ProfiniteGrp.{u}} [Finite B]
    (f : proGroupProfiniteCompletion G ⟶ A) (h : A ⟶ B) :
    homFiniteEquiv G B (f ≫ h) =
      colimMap (Functor.whiskerLeft G.op (yoneda.map ((forget₂ ProfiniteGrp GrpCat).map h)))
        (homFiniteEquiv G A f) := by
  obtain ⟨i, g, rfl⟩ := exists_π_comp_eq G f
  simp [← ConcreteCategory.comp_apply, Adjunction.homEquiv_naturality_right]

end Finite

/-- `homFiniteEquiv` over the finite quotients `H ⧸ N` of a profinite group `H`, as a natural
isomorphism of functors of `N`. -/
private def homDiagramIso (H : ProfiniteGrp.{u}) :
    H.diagram ⋙ coyoneda.obj (op (proGroupProfiniteCompletion G)) ≅
      Pro.homStage G (H.diagram ⋙ forget₂ ProfiniteGrp GrpCat) ⋙ colim :=
  NatIso.ofComponents (fun N ↦ (homFiniteEquiv G (H.diagram.obj N)).toIso) (fun b ↦ by
    ext f
    exact homFiniteEquiv_comp G f (H.diagram.map b))

/-- The limit-colimit formula as an isomorphism of types. -/
private def homIso (H : ProfiniteGrp.{u}) :
    (proGroupProfiniteCompletion G ⟶ H) ≅
      limit (Pro.homStage G (H.diagram ⋙ forget₂ ProfiniteGrp GrpCat) ⋙ colim) :=
  homLimitIso (proGroupProfiniteCompletion G) H ≪≫ lim.mapIso (homDiagramIso G H)

/-- Continuous homomorphisms from the profinite completion of `G` to a profinite group `H` are
computed by the limit-colimit formula `lim_N colim_i Hom(G_i, H ⧸ N)`, over the open normal
subgroups `N` of `H` and the stages `G_i` of `G`. -/
def homEquiv (H : ProfiniteGrp.{u}) :
    (proGroupProfiniteCompletion G ⟶ H) ≃
      limit (Pro.homStage G (H.diagram ⋙ forget₂ ProfiniteGrp GrpCat) ⋙ colim) :=
  (homIso G H).toEquiv

/-- The coordinate of `homEquiv G H f` at an open normal subgroup `N` of `H` is the class, under
`homFiniteEquiv`, of the composite of `f` with the projection `H → H ⧸ N`. -/
@[simp]
theorem homEquiv_π_apply (H : ProfiniteGrp.{u}) (f : proGroupProfiniteCompletion G ⟶ H)
    (N : OpenNormalSubgroup H) :
    dsimp% limit.π (Pro.homStage G (H.diagram ⋙ forget₂ ProfiniteGrp GrpCat) ⋙ colim) N
        (homEquiv G H f) =
      homFiniteEquiv G (H.diagram.obj N) (f ≫ ProfiniteGrp.proj N) := by
  have h : (homIso G H).hom ≫
      limit.π (Pro.homStage G (H.diagram ⋙ forget₂ ProfiniteGrp GrpCat) ⋙ colim) N =
      (coyoneda.obj (op (proGroupProfiniteCompletion G))).map (ProfiniteGrp.proj N) ≫
        (homDiagramIso G H).hom.app N := by
    simpa [homIso] using homLimitIso_hom_π_assoc (proGroupProfiniteCompletion G) H N _
  exact ConcreteCategory.congr_hom h f

/-- The continuous homomorphism with given limit-colimit coordinates has, as its composite with
the projection `H → H ⧸ N`, the homomorphism represented by its coordinate at `N`. -/
@[simp]
theorem homEquiv_symm_apply_comp_proj (H : ProfiniteGrp.{u})
    (x : limit (Pro.homStage G (H.diagram ⋙ forget₂ ProfiniteGrp GrpCat) ⋙ colim))
    (N : OpenNormalSubgroup H) :
    (homEquiv G H).symm x ≫ ProfiniteGrp.proj N =
      (homFiniteEquiv G (H.diagram.obj N)).symm
        (limit.π (Pro.homStage G (H.diagram ⋙ forget₂ ProfiniteGrp GrpCat) ⋙ colim) N x) := by
  obtain ⟨f, rfl⟩ := (homEquiv G H).surjective x
  rw [Equiv.symm_apply_apply, homEquiv_π_apply, Equiv.symm_apply_apply]

section Pro

/-! ### The universal property in the pro-category of groups -/

variable {A B : ProfiniteGrp.{u}} [Finite A] [Finite B]

variable (A) in
/-- For a finite group `A`, continuous homomorphisms from the profinite completion of `G` to `A`
are the pro-morphisms from the pro-group `G` to the constant pro-group `A`. -/
def homConstEquiv :
    (proGroupProfiniteCompletion G ⟶ A) ≃
      (Pro.mk G ⟶ Pro.const.obj ((forget₂ ProfiniteGrp GrpCat).obj A)) :=
  (homFiniteEquiv G A).trans (Pro.homConstEquiv G _).symm

/-- `homConstEquiv` sends `π G i ≫ g` to the class of the restriction of `g` to `G_i`. -/
@[simp]
theorem homConstEquiv_π_comp {i : I} (g : profiniteCompletion.obj (G.obj i) ⟶ A) :
    homConstEquiv G A (π G i ≫ g) =
      Pro.π G i ≫ Pro.const.map (ProfiniteCompletion.adjunction.homEquiv _ _ g) := by
  simp [homConstEquiv]

/-- The inverse of `homConstEquiv` sends the class of a homomorphism `g : G_i ⟶ A` to the
composite of `π G i` with the continuous extension of `g` to the completion of `G_i`. -/
@[simp]
theorem homConstEquiv_symm_π_comp_const_map {i : I}
    (g : G.obj i ⟶ (forget₂ ProfiniteGrp GrpCat).obj A) :
    (homConstEquiv G A).symm (Pro.π G i ≫ Pro.const.map g) =
      π G i ≫ (ProfiniteCompletion.adjunction.homEquiv _ _).symm g := by
  rw [Equiv.symm_apply_eq, homConstEquiv_π_comp, Equiv.apply_symm_apply]

/-- `homConstEquiv` is natural in the finite target. -/
theorem homConstEquiv_comp (f : proGroupProfiniteCompletion G ⟶ A) (h : A ⟶ B) :
    homConstEquiv G B (f ≫ h) =
      homConstEquiv G A f ≫ Pro.const.map ((forget₂ ProfiniteGrp GrpCat).map h) := by
  obtain ⟨i, g, rfl⟩ := exists_π_comp_eq G f
  simp [Adjunction.homEquiv_naturality_right]

variable (H : ProfiniteGrp.{u})

/-- Continuous homomorphisms from the profinite completion of `G` to a profinite group `H` are the
morphisms of pro-groups from `G` to the pro-group of finite quotients of `H`. -/
def homProEquiv : (proGroupProfiniteCompletion G ⟶ H) ≃ (Pro.mk G ⟶ toPro.obj H) :=
  (homEquiv G H).trans (Pro.homEquiv G (H.diagram ⋙ forget₂ ProfiniteGrp GrpCat)).symm

/-- The stage at `N` of the pro-morphism corresponding to `f` is the pro-morphism corresponding to
the composite of `f` with the projection `H ⟶ H ⧸ N`. -/
@[simp]
theorem homProEquiv_comp_π (f : proGroupProfiniteCompletion G ⟶ H) (N : OpenNormalSubgroup H) :
    homProEquiv G H f ≫ Pro.π (H.diagram ⋙ forget₂ ProfiniteGrp GrpCat) N =
      homConstEquiv G (H.diagram.obj N) (f ≫ proj N) := by
  -- `homProEquiv G H f` is `(Pro.homEquiv G _).symm (homEquiv G H f)`, whose stages are given by
  -- `Pro.homEquiv_symm_apply_comp_π`.
  refine (Pro.homEquiv_symm_apply_comp_π G (H.diagram ⋙ forget₂ ProfiniteGrp GrpCat)
    (homEquiv G H f) N).trans ?_
  rw [homEquiv_π_apply, homConstEquiv, Equiv.trans_apply]
  -- The two sides differ only by `Functor.comp_obj`, which holds definitionally.
  rfl

/-- The composite of the continuous homomorphism corresponding to a pro-morphism `φ` with the
projection `H ⟶ H ⧸ N` is the homomorphism corresponding to the stage of `φ` at `N`. -/
@[simp]
theorem homProEquiv_symm_apply_comp_proj (φ : Pro.mk G ⟶ toPro.obj H)
    (N : OpenNormalSubgroup H) :
    (homProEquiv G H).symm φ ≫ proj N =
      (homConstEquiv G (H.diagram.obj N)).symm
        (φ ≫ Pro.π (H.diagram ⋙ forget₂ ProfiniteGrp GrpCat) N) := by
  obtain ⟨f, rfl⟩ := (homProEquiv G H).surjective φ
  rw [Equiv.symm_apply_apply, homProEquiv_comp_π, Equiv.symm_apply_apply]

/-- The unit of the profinite completion of the pro-group `G`: the morphism of pro-groups from `G`
to the pro-group of finite quotients of its completion corresponding to the identity. -/
def unit : Pro.mk G ⟶ toPro.obj (proGroupProfiniteCompletion G) :=
  homProEquiv G _ (𝟙 _)

/-- The stage at `N` of the unit is the pro-morphism corresponding to the projection to the
finite quotient by `N`. -/
@[reassoc (attr := simp)]
theorem unit_comp_π (N : OpenNormalSubgroup (proGroupProfiniteCompletion G)) :
    unit G ≫ Pro.π ((proGroupProfiniteCompletion G).diagram ⋙ forget₂ ProfiniteGrp GrpCat) N =
      homConstEquiv G _ (proj N) := by
  rw [unit, homProEquiv_comp_π, Category.id_comp]

/-- Composing the unit with the pro-morphism to a finite group `A` induced by `φ` gives the
pro-morphism corresponding to `φ`. -/
@[reassoc (attr := simp)]
theorem unit_comp_toProConstMap (φ : proGroupProfiniteCompletion G ⟶ A) :
    unit G ≫ toProConstMap φ = homConstEquiv G A φ := by
  obtain ⟨N, g, rfl⟩ := exists_proj_comp_eq φ
  rw [toProConstMap_proj_comp, unit_comp_π_assoc, homConstEquiv_comp]

/-- The universal property of the unit: the bijection `homProEquiv` is precomposition with the
unit. -/
theorem homProEquiv_apply (f : proGroupProfiniteCompletion G ⟶ H) :
    homProEquiv G H f = unit G ≫ toProMap f :=
  Pro.hom_ext fun N ↦ by
    rw [homProEquiv_comp_π, Category.assoc, toProMap_π, unit_comp_toProConstMap]

/-- `homProEquiv` is natural in the profinite target. -/
theorem homProEquiv_comp {H' : ProfiniteGrp.{u}} (f : proGroupProfiniteCompletion G ⟶ H)
    (g : H ⟶ H') : homProEquiv G H' (f ≫ g) = homProEquiv G H f ≫ toProMap g := by
  rw [homProEquiv_apply, homProEquiv_apply, toProMap_comp, Category.assoc]

/-- Continuous homomorphisms out of the profinite completion are determined by their composites
with the unit. -/
theorem hom_ext_unit {f f' : proGroupProfiniteCompletion G ⟶ H}
    (h : unit G ≫ toProMap f = unit G ≫ toProMap f') : f = f' :=
  (homProEquiv G H).injective (by rw [homProEquiv_apply, homProEquiv_apply, h])

section Map

variable {G} {J : Type u} [SmallCategory J] [IsCofiltered J] {G' : J ⥤ GrpCat.{u}}
  {K : Type u} [SmallCategory K] [IsCofiltered K] {G'' : K ⥤ GrpCat.{u}}

/-- The continuous homomorphism of profinite completions induced by a morphism of pro-groups: the
unique one compatible with the units (`unit_comp_toProMap_map`). -/
def map (f : Pro.mk G ⟶ Pro.mk G') :
    proGroupProfiniteCompletion G ⟶ proGroupProfiniteCompletion G' :=
  (homProEquiv G _).symm (f ≫ unit G')

/-- The unit is natural with respect to morphisms of pro-groups. -/
@[reassoc (attr := simp)]
theorem unit_comp_toProMap_map (f : Pro.mk G ⟶ Pro.mk G') :
    unit G ≫ toProMap (map f) = f ≫ unit G' := by
  rw [← homProEquiv_apply, map, Equiv.apply_symm_apply]

/-- `map f` is the only continuous homomorphism compatible with `f` and the units. -/
theorem eq_map_of_unit_comp {f : Pro.mk G ⟶ Pro.mk G'}
    {φ : proGroupProfiniteCompletion G ⟶ proGroupProfiniteCompletion G'}
    (h : unit G ≫ toProMap φ = f ≫ unit G') : φ = map f :=
  hom_ext_unit G _ (by rw [h, unit_comp_toProMap_map])

/-- `map` preserves identities. -/
@[simp]
theorem map_id : map (𝟙 (Pro.mk G)) = 𝟙 _ :=
  (eq_map_of_unit_comp (by simp)).symm

/-- `map` preserves composition. -/
@[simp]
theorem map_comp (f : Pro.mk G ⟶ Pro.mk G') (f' : Pro.mk G' ⟶ Pro.mk G'') :
    map (f ≫ f') = map f ≫ map f' :=
  (eq_map_of_unit_comp (by simp)).symm

/-- Under `homConstEquiv`, precomposition with `map f` is precomposition with `f`. -/
theorem homConstEquiv_map_comp (f : Pro.mk G ⟶ Pro.mk G')
    (φ : proGroupProfiniteCompletion G' ⟶ A) :
    homConstEquiv G A (map f ≫ φ) = f ≫ homConstEquiv G' A φ := by
  rw [← unit_comp_toProConstMap, ← toProMap_comp_toProConstMap, unit_comp_toProMap_map_assoc,
    unit_comp_toProConstMap]

/-- Under `homProEquiv`, precomposition with `map f` is precomposition with `f`. -/
theorem homProEquiv_map_comp (f : Pro.mk G ⟶ Pro.mk G') (φ : proGroupProfiniteCompletion G' ⟶ H) :
    homProEquiv G H (map f ≫ φ) = f ≫ homProEquiv G' H φ := by
  rw [homProEquiv_apply, homProEquiv_apply, toProMap_comp, unit_comp_toProMap_map_assoc]

/-- On the pro-morphism induced by a natural transformation `α : G ⟶ G'` of diagrams over the same
index category, `map` is the limit of the completions of the components of `α`. -/
@[reassoc (attr := simp)]
theorem map_lim_map_π {G' : I ⥤ GrpCat.{u}} (α : G ⟶ G') (i : I) :
    map (Pro.lim.map α) ≫ π G' i = π G i ≫ profiniteCompletion.map (α.app i) := by
  refine hom_ext_proj fun M ↦ (homConstEquiv G _).injective ?_
  simp [-profiniteCompletion_map, homConstEquiv_map_comp, Adjunction.homEquiv_naturality_left]

end Map

section FiniteStages

/-- For a finite stage `G_i`, `homConstEquiv` sends the projection to the completion of `G_i` to the
stage projection of `G` followed by the identification of `G_i` with its completion. -/
@[simp]
theorem homConstEquiv_π (i : I) [Finite (G.obj i)] :
    homConstEquiv G _ (π G i) =
      Pro.π G i ≫ Pro.const.map (ProfiniteCompletion.adjunction.unit.app (G.obj i)) := by
  simpa [Adjunction.homEquiv_unit] using
    homConstEquiv_π_comp G (𝟙 (profiniteCompletion.obj (G.obj i)))

variable [∀ i, Finite (G.obj i)]

/-- For a system of finite groups, the cone of pro-morphisms from the pro-group of finite quotients
of the completion to the stages `G_i`: the projection to the completion of `G_i`, identified with
`G_i`. -/
private def unitInvCone : Cone (G ⋙ Pro.const) where
  pt := toPro.obj (proGroupProfiniteCompletion G)
  π :=
    { app i := toProConstMap (π G i) ≫
        Pro.const.map (inv (ProfiniteCompletion.adjunction.unit.app (G.obj i)))
      naturality i j a := by
        simp only [Functor.comp_obj, Functor.const_obj_obj, Functor.const_obj_map,
          Category.id_comp, Functor.comp_map, Category.assoc, ← Functor.map_comp, ← π_comp_map G a,
          toProConstMap_comp]
        -- It remains to see that the inverses of the units commute with `G.map a`.
        congr 2
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp,
          ProfiniteCompletion.adjunction.unit_naturality] }

/-- For a system of finite groups, the inverse of the unit. -/
private def unitInv : toPro.obj (proGroupProfiniteCompletion G) ⟶ Pro.mk G :=
  Pro.lift (unitInvCone G)

/-- `unitInv G` is a right inverse of the unit. -/
private theorem unit_comp_unitInv : unit G ≫ unitInv G = 𝟙 _ :=
  Pro.hom_ext fun i ↦ by simp [unitInv, unitInvCone]

/-- `unitInv G` is a left inverse of the unit. -/
private theorem unitInv_comp_unit : unitInv G ≫ unit G = 𝟙 _ :=
  Pro.hom_ext fun N ↦ by
    -- Factor the projection to `N` through the completion of a stage `G_i`, as `π G i ≫ g`.
    obtain ⟨i, g, hg⟩ := exists_π_comp_eq G (proj N)
    rw [← toProConstMap_proj, ← hg]
    simp [-Functor.map_inv, unitInv, unitInvCone, toProConstMap_comp, ← Functor.map_comp]

/-- For a system of finite groups, the unit is an isomorphism of pro-groups: such a pro-group is
the pro-group of finite quotients of its profinite completion. -/
instance isIso_unit : IsIso (unit G) :=
  ⟨unitInv G, unit_comp_unitInv G, unitInv_comp_unit G⟩

/-- For a system of finite groups, the stage at `i` of the inverse of the unit is the projection to
the completion of `G_i`, identified with `G_i`. -/
@[reassoc (attr := simp)]
theorem inv_unit_comp_π (i : I) :
    inv (unit G) ≫ Pro.π G i =
      toProConstMap (π G i) ≫
        Pro.const.map (inv (ProfiniteCompletion.adjunction.unit.app (G.obj i))) := by
  rw [IsIso.inv_eq_of_hom_inv_id (unit_comp_unitInv G)]
  exact Pro.lift_π (unitInvCone G) i

end FiniteStages

end Pro

end proGroupProfiniteCompletion

end TauCeti
