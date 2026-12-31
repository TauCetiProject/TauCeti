/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Res.Exact
public import TauCeti.RepresentationTheory.Smooth.Invariants.Level
public import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Invariants of a subgroup of one factor of a product

Let `G` and `J` be topological groups, `K` a subgroup of `G` and `V` a smooth representation of
`G × J` over a commutative ring `A`. The vectors of `V` fixed by `K × 1` form a smooth
representation `V^K` of `J`. For instance the cohomology of a tower with an action of `G × J` still
has an action of `J` at the level `K` of the tower.

The functor `V ↦ V^K` is the restriction to the subgroup `K × J` of `G × J`, followed by the
invariants under the kernel of the projection `K × J → J` (`Subgroup.prodTopSnd`), which is `K`
(`TauCeti.SmoothRep.prodInvariantsFunctor_def`). Without the smoothness of `V^K` this is an instance
of `TauCeti.SmoothRep.levelInvariantsFunctor` (`TauCeti.SmoothRep.prodInvariantsFunctor_comp_ι`).
The functor is characterized by its inclusion into the restriction of `V` to `J`, which is injective
and through which every `J`-equivariant map with values fixed by `K × 1` factors.

## Main definitions

* `TauCeti.SmoothRep.prodInvariantsFunctor`: the functor `V ↦ V^K` from smooth representations of
  `G × J` to smooth representations of `J`.
* `TauCeti.SmoothRep.prodInvariantsInclusion`: the inclusion of `V^K` into the restriction of `V`
  to `J`.
* `TauCeti.SmoothRep.prodInvariantsLift`: the map to `V^K` given by a map to `V` whose values are
  fixed by `K × 1`.

## Main results

* `TauCeti.SmoothRep.mem_range_prodInvariantsInclusion_app_iff`: the image of the inclusion consists
  of the vectors fixed by `K × 1`.
* `TauCeti.SmoothRep.preservesFiniteColimits_prodInvariantsFunctor`: if `K` is compact and has
  invertible pro-order in `A`, then `V ↦ V^K` is exact.
-/

public section

open CategoryTheory CategoryTheory.Limits Representation

namespace TauCeti.SmoothRep

universe w u v v'

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  (K : Subgroup G) (J : Type v') [Group J] [TopologicalSpace J]

/-- **Invariants of a subgroup of the first factor.** For a subgroup `K` of `G`, this functor sends
a smooth representation `V` of `G × J` to the smooth representation `V^K` of `J` on the vectors
fixed by `K × 1`. It restricts `V` to `K × J` and takes invariants under the kernel of the
projection to `J`. -/
-- In this file, but not outside it, the definition unfolds: a vector of `V^K` is an invariant
-- vector of `V`, `prodInvariantsInclusion` is `Subtype.val`, and `V^K` as a representation is the
-- value of `levelInvariantsFunctor` (`prodInvariantsFunctor_comp_ι`). The proofs below that use one
-- of these equalities say so; other files use the lemmas on `prodInvariantsInclusion`.
noncomputable def prodInvariantsFunctor : SmoothRep.{w} A (G × J) ⥤ SmoothRep.{w} A J :=
  resFunctor A ⟨(K.prod (⊤ : Subgroup J)).subtype, continuous_subtypeVal⟩ ⋙
    kerInvariantsFunctor A (K.prodTopSnd J) (K.isOpenQuotientMap_prodTopSnd J)

/-- The invariants of a subgroup `K` of the first factor are the restriction to `K × J` followed by
the invariants under the kernel of the projection to `J`. -/
theorem prodInvariantsFunctor_def :
    prodInvariantsFunctor.{w} A K J =
      resFunctor A ⟨(K.prod (⊤ : Subgroup J)).subtype, continuous_subtypeVal⟩ ⋙
        kerInvariantsFunctor A (K.prodTopSnd J) (K.isOpenQuotientMap_prodTopSnd J) :=
  (rfl)

/-- As a functor to all representations of `J`, the invariants of a subgroup `K` of the first factor
are the invariants under the kernel of the projection `K × J → J`, a quotient of the subgroup
`K × J` of `G × J`. -/
theorem prodInvariantsFunctor_comp_ι :
    prodInvariantsFunctor.{w} A K J ⋙ ι A J =
      levelInvariantsFunctor A (K.prodTopSnd J) (K.isOpenQuotientMap_prodTopSnd J) :=
  (rfl)

/-- Taking invariants of a subgroup of the first factor is additive. -/
instance additive_prodInvariantsFunctor : (prodInvariantsFunctor.{w} A K J).Additive :=
  inferInstanceAs (_ ⋙ _).Additive

/-- Taking invariants of a subgroup of the first factor is `A`-linear. -/
instance linear_prodInvariantsFunctor : (prodInvariantsFunctor.{w} A K J).Linear A :=
  inferInstanceAs ((_ ⋙ _).Linear A)

/-- The inclusion of the invariants `V^K` into `V`, as a natural transformation to the restriction
along `J → G × J`. -/
noncomputable def prodInvariantsInclusion :
    prodInvariantsFunctor.{w} A K J ⟶ resFunctor A (.inr G J) where
  app V := ObjectProperty.homMk <| Rep.ofHom
    ⟨Submodule.subtype (invariants (((resFunctor A
        ⟨(K.prod (⊤ : Subgroup J)).subtype, continuous_subtypeVal⟩).obj V).obj.ρ.comp
          (K.prodTopSnd J : K.prod (⊤ : Subgroup J) →* J).ker.subtype)), fun j ↦ by
      refine LinearMap.ext fun v ↦ ?_
      -- The element `j` is the image of `(1, j)` under the projection `K × J → J`. The action on
      -- `V^K` is by definition that on the value of `levelInvariantsFunctor`.
      let x : K.prod (⊤ : Subgroup J) := ⟨(1, j), ⟨K.one_mem, Subgroup.mem_top j⟩⟩
      exact (congrArg (fun q ↦ Subtype.val (((levelInvariantsFunctor A (K.prodTopSnd J)
        (K.isOpenQuotientMap_prodTopSnd J)).obj V).ρ q v)) (K.prodTopSnd_apply x).symm).trans <|
          (coe_levelInvariantsFunctor_obj_ρ_apply A (K.prodTopSnd J) _ V x v).trans
            congr($(resFunctor_obj_obj_ρ_apply (.inr G J) V j) v.val).symm⟩
  -- Both composites apply the underlying map of the morphism to a vector.
  naturality _ _ f := hom_ext_apply fun v ↦ by
    rw [comp_hom_hom_apply, comp_hom_hom_apply]
    exact (coe_kerInvariantsFunctor_map_hom_hom_apply A (K.prodTopSnd J)
      (K.isOpenQuotientMap_prodTopSnd J) ((resFunctor A _).map f) v).trans <|
        (resFunctor_map_hom_hom_apply
          ⟨(K.prod (⊤ : Subgroup J)).subtype, continuous_subtypeVal⟩ f v.val).trans
          (resFunctor_map_hom_hom_apply (.inr G J) f v.val).symm

variable {A K J}

/-- Under the identification `prodInvariantsFunctor_comp_ι` of `V^K` with the value of
`levelInvariantsFunctor`, the inclusion of `V^K` into `V` is `levelInvariantsSubtype`. -/
theorem prodInvariantsInclusion_app_apply_eq_levelInvariantsSubtype
    (V : SmoothRep.{w} A (G × J)) (v : ((prodInvariantsFunctor A K J).obj V).obj) :
    ((prodInvariantsInclusion A K J).app V).hom.hom v =
      levelInvariantsSubtype A (K.prodTopSnd J) (K.isOpenQuotientMap_prodTopSnd J) V
        (((eqToHom (prodInvariantsFunctor_comp_ι A K J)).app V).hom v) :=
  -- In this file the two functors are equal by definition, so the transport does not change `v`,
  -- and the inclusion of `V^K` is `Subtype.val`.
  (levelInvariantsSubtype_apply A (K.prodTopSnd J) (K.isOpenQuotientMap_prodTopSnd J) V v).symm

/-- The inclusion of the invariants of a subgroup of the first factor is injective. -/
theorem prodInvariantsInclusion_app_hom_hom_injective (V : SmoothRep.{w} A (G × J)) :
    Function.Injective ((prodInvariantsInclusion A K J).app V).hom.hom :=
  -- The inclusion is `Subtype.val` by definition.
  Subtype.val_injective

instance mono_prodInvariantsInclusion_app (V : SmoothRep.{w} A (G × J)) :
    Mono ((prodInvariantsInclusion A K J).app V) :=
  (mono_iff_injective _).2 (prodInvariantsInclusion_app_hom_hom_injective V)

/-- Morphisms into `V^K` are equal if their values are equal in `V`. -/
theorem prodInvariantsFunctor_hom_ext {M : SmoothRep.{w} A J} {V : SmoothRep.{w} A (G × J)}
    {f g : M ⟶ (prodInvariantsFunctor A K J).obj V}
    (h : ∀ m, ((prodInvariantsInclusion A K J).app V).hom.hom (f.hom.hom m) =
      ((prodInvariantsInclusion A K J).app V).hom.hom (g.hom.hom m)) : f = g :=
  hom_ext_apply fun m ↦ prodInvariantsInclusion_app_hom_hom_injective V (h m)

/-- On invariant vectors, `prodInvariantsFunctor` applies the underlying map of `f`. -/
@[simp↓]
theorem prodInvariantsInclusion_app_map_apply {V W : SmoothRep.{w} A (G × J)} (f : V ⟶ W)
    (v : ((prodInvariantsFunctor A K J).obj V).obj) :
    ((prodInvariantsInclusion A K J).app W).hom.hom
        (((prodInvariantsFunctor A K J).map f).hom.hom v) =
      f.hom.hom (((prodInvariantsInclusion A K J).app V).hom.hom v) :=
  (comp_hom_hom_apply _ _ v).symm.trans <|
    congr(($((prodInvariantsInclusion A K J).naturality f)).hom.hom v).trans <|
      (comp_hom_hom_apply _ _ v).trans (resFunctor_map_hom_hom_apply (.inr G J) f _)

/-- The element `j` of `J` acts on `V^K` as `(1, j)` acts on `V`. -/
@[simp↓]
theorem prodInvariantsInclusion_app_ρ_apply (V : SmoothRep.{w} A (G × J)) (j : J)
    (v : ((prodInvariantsFunctor A K J).obj V).obj) :
    ((prodInvariantsInclusion A K J).app V).hom.hom
        (((prodInvariantsFunctor A K J).obj V).obj.ρ j v) =
      V.obj.ρ (1, j) (((prodInvariantsInclusion A K J).app V).hom.hom v) :=
  (Rep.hom_comm_apply ((prodInvariantsInclusion A K J).app V).hom j v).trans
    congr($(resFunctor_obj_obj_ρ_apply (.inr G J) V j) _)

/-- The vectors in the image of `V^K` are fixed by `K × 1`. -/
@[simp↓]
theorem ρ_prodInvariantsInclusion_app_apply (V : SmoothRep.{w} A (G × J)) {k : G} (hk : k ∈ K)
    (v : ((prodInvariantsFunctor A K J).obj V).obj) :
    V.obj.ρ (k, 1) (((prodInvariantsInclusion A K J).app V).hom.hom v) =
      ((prodInvariantsInclusion A K J).app V).hom.hom v :=
  let x : K.prod (⊤ : Subgroup J) := ⟨(k, 1), ⟨hk, Subgroup.mem_top 1⟩⟩
  -- By definition `v` is an invariant vector of `V`, and the inclusion sends it to `v.val`.
  congr($(resFunctor_obj_obj_ρ_apply _ V x) v.val).symm.trans
    ((mem_invariants _ _).1 v.property ⟨x, MonoidHom.mem_ker.2 (by simp [x])⟩)

/-- The image of `V^K` in `V` consists of the vectors fixed by `K × 1`. -/
theorem mem_range_prodInvariantsInclusion_app_iff (V : SmoothRep.{w} A (G × J)) (v : V.obj) :
    v ∈ Set.range ((prodInvariantsInclusion A K J).app V).hom.hom ↔
      ∀ k ∈ K, V.obj.ρ (k, 1) v = v := by
  -- By definition a vector of `V^K` is an invariant vector of `V`, which the inclusion preserves.
  refine ⟨?_, fun h ↦ ⟨⟨v, fun x ↦ ?_⟩, rfl⟩⟩
  · rintro ⟨w, rfl⟩ k hk
    exact ρ_prodInvariantsInclusion_app_apply V hk w
  · refine congr($(resFunctor_obj_obj_ρ_apply _ V x.val) v).trans <| Eq.trans ?_
      (h _ x.val.property.1)
    have hx : x.val.val = (x.val.val.1, 1) :=
      Prod.ext rfl (by simpa using MonoidHom.mem_ker.1 x.property)
    exact congr(V.obj.ρ $hx v)

/-- **The universal property of the invariants of a subgroup of the first factor.** A morphism `f`
from a smooth representation `M` of `J` to the restriction of `V` to `J`, with values fixed by
`K × 1`, factors through `V^K`. The factorization is unique by
`TauCeti.SmoothRep.prodInvariantsFunctor_hom_ext`. -/
noncomputable def prodInvariantsLift {M : SmoothRep.{w} A J} {V : SmoothRep.{w} A (G × J)}
    (f : M ⟶ (resFunctor A (.inr G J)).obj V)
    (hf : ∀ k ∈ K, ∀ m, V.obj.ρ (k, 1) (f.hom.hom m) = f.hom.hom m) :
    M ⟶ (prodInvariantsFunctor A K J).obj V :=
  -- The representation `V^K` is by definition the value of `levelInvariantsFunctor`.
  ObjectProperty.homMk <| levelInvariantsLift A (K.prodTopSnd J) (K.isOpenQuotientMap_prodTopSnd J)
    (V := V) f.hom.hom.toLinearMap fun x m ↦ by
      -- As `x = (k, 1) * (1, j)`, equivariance for `x` is equivariance for `j` and invariance.
      have hx : x.val = (x.val.1, 1) * (1, K.prodTopSnd J x) := by simp
      refine (hf _ x.property.1 _).symm.trans ?_
      refine (congrArg (V.obj.ρ (x.val.1, 1))
        ((Rep.hom_comm_apply f.hom (K.prodTopSnd J x) m).trans
          congr($(resFunctor_obj_obj_ρ_apply (.inr G J) V _) (f.hom.hom m)))).trans ?_
      exact (congr($(V.obj.ρ.map_mul _ _) (f.hom.hom m))).symm.trans congr(V.obj.ρ $hx.symm _)

/-- The map to `V^K` attached to `f` has the same values as `f`. -/
@[simp↓]
theorem prodInvariantsInclusion_app_prodInvariantsLift_apply {M : SmoothRep.{w} A J}
    {V : SmoothRep.{w} A (G × J)} (f : M ⟶ (resFunctor A (.inr G J)).obj V)
    (hf : ∀ k ∈ K, ∀ m, V.obj.ρ (k, 1) (f.hom.hom m) = f.hom.hom m) (m : M.obj) :
    ((prodInvariantsInclusion A K J).app V).hom.hom ((prodInvariantsLift f hf).hom.hom m) =
      f.hom.hom m :=
  -- By definition the inclusion is `Subtype.val` and `prodInvariantsLift` is `levelInvariantsLift`.
  coe_levelInvariantsLift_hom_apply A (K.prodTopSnd J) (K.isOpenQuotientMap_prodTopSnd J)
    (V := V) f.hom.hom.toLinearMap _ m

/-- The map to `V^K` attached to `f`, followed by the inclusion of `V^K`, is `f`. -/
@[reassoc (attr := simp)]
theorem prodInvariantsLift_comp_prodInvariantsInclusion_app {M : SmoothRep.{w} A J}
    {V : SmoothRep.{w} A (G × J)} (f : M ⟶ (resFunctor A (.inr G J)).obj V)
    (hf : ∀ k ∈ K, ∀ m, V.obj.ρ (k, 1) (f.hom.hom m) = f.hom.hom m) :
    prodInvariantsLift f hf ≫ (prodInvariantsInclusion A K J).app V = f :=
  hom_ext_apply fun m ↦ (comp_hom_hom_apply _ _ m).trans
    (prodInvariantsInclusion_app_prodInvariantsLift_apply f hf m)

/-- The invariants of the trivial subgroup are all vectors. -/
instance isIso_prodInvariantsInclusion_bot_app (V : SmoothRep.{w} A (G × J)) :
    IsIso ((prodInvariantsInclusion A (⊥ : Subgroup G) J).app V) := by
  refine (isIso_iff_of_reflects_iso _ (ι A J)).1 <| (ConcreteCategory.isIso_iff_bijective _).2
    ⟨prodInvariantsInclusion_app_hom_hom_injective V, fun v ↦
      (mem_range_prodInvariantsInclusion_app_iff V v).2 fun k hk ↦ ?_⟩
  rw [Subgroup.mem_bot.1 hk, ← Prod.one_eq_mk, map_one]
  exact one_apply_eq_self _

/-- If `K` is compact and has invertible pro-order in `A`, then the invariants under the kernel of
the projection `K × J → J` are right exact on smooth representations of `K × J`. -/
theorem preservesFiniteColimits_kerInvariantsFunctor_prodTopSnd [SeparatelyContinuousMul G]
    [SeparatelyContinuousMul J] [CompactSpace K] (hK : HasUnitProOrder A K) :
    PreservesFiniteColimits
      (kerInvariantsFunctor.{w} A (K.prodTopSnd J) (K.isOpenQuotientMap_prodTopSnd J)) :=
  have : CompactSpace (K.prodTopSnd J : K.prod (⊤ : Subgroup J) →* J).ker :=
    (K.kerProdTopSndContinuousMulEquiv J).toHomeomorph.symm.compactSpace
  preservesFiniteColimits_kerInvariantsFunctor _
    (hK.of_equiv (K.kerProdTopSndContinuousMulEquiv J).symm)

/-- **Invariants of a compact subgroup of invertible pro-order in the first factor are right
exact.** They are always left exact, by `preservesFiniteLimits_prodInvariantsFunctor`. -/
theorem preservesFiniteColimits_prodInvariantsFunctor [SeparatelyContinuousMul G]
    [SeparatelyContinuousMul J] [CompactSpace K] (hK : HasUnitProOrder A K) :
    PreservesFiniteColimits (prodInvariantsFunctor.{w} A K J) :=
  have := preservesFiniteColimits_kerInvariantsFunctor_prodTopSnd.{w} (J := J) hK
  inferInstanceAs (PreservesFiniteColimits (_ ⋙ _))

/-- Taking invariants of a subgroup of the first factor is left exact. -/
instance preservesFiniteLimits_prodInvariantsFunctor :
    PreservesFiniteLimits (prodInvariantsFunctor.{w} A K J) :=
  inferInstanceAs (PreservesFiniteLimits (_ ⋙ _))

end TauCeti.SmoothRep
