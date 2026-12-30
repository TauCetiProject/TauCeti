/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Res.Exact
public import TauCeti.RepresentationTheory.Smooth.Invariants.Inflation
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Prod

/-!
# Invariants of a subgroup of one factor of a product

Let `G` and `J` be topological groups, `K` a subgroup of `G` and `V` a smooth representation of
`G × J` over a commutative ring `A`. The vectors of `V` fixed by `K × 1` form a smooth
representation `V^K` of `J`. For instance the cohomology of a tower with an action of `G × J` has
at the level `K` of the tower an action of `J` only.

The functor `V ↦ V^K` is the restriction to the subgroup `K × J` of `G × J`, followed by the
invariants under the kernel of the projection `K × J → J` (`Subgroup.prodTopSnd`), which is `K`.

## Main definitions

* `TauCeti.SmoothRep.prodInvariantsFunctor`: the functor `V ↦ V^K` from smooth representations of
  `G × J` to smooth representations of `J`.
* `TauCeti.SmoothRep.prodInvariantsInclusion`: the inclusion of `V^K` into the restriction of `V`
  to `J`.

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
-- The definition is exposed because a vector of `(prodInvariantsFunctor A K J).obj V` has the type
-- of an invariant vector of `V` only after unfolding.
@[expose] noncomputable def prodInvariantsFunctor : SmoothRep.{w} A (G × J) ⥤ SmoothRep.{w} A J :=
  resFunctor A ⟨(K.prod (⊤ : Subgroup J)).subtype, continuous_subtypeVal⟩ ⋙
    kerInvariantsFunctor A (K.prodTopSnd J) (K.isOpenQuotientMap_prodTopSnd J)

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
      exact Rep.coe_kerInvariants_ρ_apply (K.prodTopSnd J : K.prod (⊤ : Subgroup J) →* J)
        (K.isOpenQuotientMap_prodTopSnd J).surjective _ ⟨(1, j), ⟨K.one_mem, trivial⟩⟩ v⟩
  naturality _ _ _ := rfl

variable {A K J}

/-- The inclusion of the invariants of a subgroup of the first factor is injective. -/
theorem prodInvariantsInclusion_app_hom_hom_injective (V : SmoothRep.{w} A (G × J)) :
    Function.Injective ((prodInvariantsInclusion A K J).app V).hom.hom :=
  Subtype.val_injective

instance mono_prodInvariantsInclusion_app (V : SmoothRep.{w} A (G × J)) :
    Mono ((prodInvariantsInclusion A K J).app V) :=
  (mono_iff_injective _).2 (prodInvariantsInclusion_app_hom_hom_injective V)

/-- The image of `V^K` in `V` consists of the vectors fixed by `K × 1`. -/
theorem mem_range_prodInvariantsInclusion_app_iff (V : SmoothRep.{w} A (G × J)) (v : V.obj) :
    v ∈ Set.range ((prodInvariantsInclusion A K J).app V).hom.hom ↔
      ∀ k ∈ K, V.obj.ρ (k, 1) v = v := by
  refine ⟨?_, fun h ↦ ⟨⟨v, fun x ↦ ?_⟩, rfl⟩⟩
  · rintro ⟨w, rfl⟩ k hk
    exact w.property ⟨⟨(k, 1), ⟨hk, trivial⟩⟩, rfl⟩
  · refine Eq.trans ?_ (h _ x.val.property.1)
    have hx : x.val.val = (x.val.val.1, 1) := Prod.ext rfl x.property
    exact congr(V.obj.ρ $hx v)

/-- If `K` is compact and has invertible pro-order in `A`, then the invariants under the kernel of
the projection `K × J → J` are right exact on smooth representations of `K × J`. -/
theorem preservesFiniteColimits_kerInvariantsFunctor_prodTopSnd [SeparatelyContinuousMul G]
    [SeparatelyContinuousMul J] [CompactSpace K] (hK : HasUnitProOrder A K) :
    PreservesFiniteColimits
      (kerInvariantsFunctor.{w} A (K.prodTopSnd J) (K.isOpenQuotientMap_prodTopSnd J)) :=
  have : CompactSpace (K.prodTopSnd J : K.prod (⊤ : Subgroup J) →* J).ker :=
    (K.kerProdTopSndEquiv J).toHomeomorph.symm.compactSpace
  preservesFiniteColimits_kerInvariantsFunctor _ (hK.of_equiv (K.kerProdTopSndEquiv J).symm)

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
