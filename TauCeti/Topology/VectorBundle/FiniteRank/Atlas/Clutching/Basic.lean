/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.Topology.Category.TopCat.Pushout
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Pullback
import TauCeti.CategoryTheory.Limits.Types.Pushouts
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Patching

/-!
# Clutching data for vector bundles over a pushout

Let `X` be the pushout of two maps `m : S ⟶ A` and `g : S ⟶ B`, for instance a space covered by two
closed subsets `A` and `B` with intersection `S`
(`CategoryTheory.IsPushout.of_isClosedEmbedding_of_range_union_range`), such as a sphere covered by
two discs or a suspension covered by two cones, or a quotient `X = A / S`, where `B` is a point. A
*clutching datum* consists of vector bundles `E` over `A` and `F` over `B` and an isomorphism `φ` of
their pullbacks to `S`. Clutching data are the objects of the categorical pullback
`pullbackFunctor 𝕜 m.hom ⊡ pullbackFunctor 𝕜 g.hom`, and a bundle over `X` has a clutching datum,
given by its pullbacks to `A` and `B`. This is the functor `CategoricalPullback.patchingFunctor` of
the square `FiniteRankAtlas.pullbackFunctorCompIsoOfCommSq`.

Bundle maps over `X` are glued from bundle maps over `A` and `B` that agree over `S`, so this
functor is fully faithful (`FiniteRankAtlas.fullyFaithfulPatchingFunctorOfIsPushout`). Hence a
bundle over `X` with a given clutching datum is unique up to a unique compatible isomorphism, and
isomorphic clutching data, for instance data that differ by a change of trivializations, belong to
isomorphic bundles (`CategoryTheory.Functor.FullyFaithful.preimageIso`). That every clutching datum
comes from a bundle is proved in
`TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Clutching.Existence`.

For a pushout of compact Hausdorff spaces, formed in `CompHaus`, a bundle clutched from two trivial
bundles by an invertible matrix of functions is described by `TauCeti.ClutchingFrames`.

## Main declarations

* `FiniteRankAtlas.exists_hom_of_isPushout`, `FiniteRankAtlas.hom_ext_of_isPushout`: bundle maps
  over a pushout are glued from bundle maps over the two sides.
* `FiniteRankAtlas.fullyFaithfulPatchingFunctorOfIsPushout`: the functor from bundles over a pushout
  to clutching data is fully faithful.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter I, §1.4.
* M. Karoubi, *K-Theory: An Introduction*, Grundlehren **226**, Springer (1978), Chapter I, §3.
-/

public section

open Bundle CategoryTheory CategoryTheory.Limits Topology

namespace TauCeti.FiniteRankAtlas

universe u v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {S A B X : TopCat.{u}} {m : S ⟶ A} {g : S ⟶ B}
  {i : A ⟶ X} {j : B ⟶ X}

section Hom

variable {D D' : FiniteRankAtlas 𝕜 X}

/-- Bundle maps over the corner of a pushout square agree as soon as their pullbacks to the two
sides agree. -/
theorem hom_ext_of_isPushout (sq : IsPushout m g i j) {u v : D ⟶ D'}
    (hi : pullbackMap i.hom u = pullbackMap i.hom v)
    (hj : pullbackMap j.hom u = pullbackMap j.hom v) : u = v := by
  refine hom_ext fun x ↦ ?_
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ :=
    (TopCat.range_union_range_of_isPushout sq).symm ▸ Set.mem_univ x
  exacts [fiberMap_eq_of_pullbackMap_eq i.hom hi a, fiberMap_eq_of_pullbackMap_eq j.hom hj b]

/-- **Bundle maps over a pushout.** Let `D` and `D'` be bundles over the corner of a pushout square.
Bundle maps between their pullbacks to the two sides that agree over the attaching space, where the
two pullbacks of each bundle are identified by `pullbackFunctorCompIsoOfCommSq`, come from a bundle
map `D ⟶ D'`. -/
theorem exists_hom_of_isPushout (sq : IsPushout m g i j)
    (α : D.pullback i.hom ⟶ D'.pullback i.hom) (β : D.pullback j.hom ⟶ D'.pullback j.hom)
    (h : pullbackMap m.hom α ≫ (pullbackFunctorCompIsoOfCommSq 𝕜 sq.hom_w).hom.app D' =
      (pullbackFunctorCompIsoOfCommSq 𝕜 sq.hom_w).hom.app D ≫ pullbackMap g.hom β) :
    ∃ u : D ⟶ D', pullbackMap i.hom u = α ∧ pullbackMap j.hom u = β := by
  -- Read `h` on the vectors of `D` and `D'`.
  have hv (s : S) (v : D.Fiber (i (m s))) (w : D.Fiber (j (g s)))
      (hvw : (⟨i (m s), v⟩ : TotalSpace Unit D.Fiber) = ⟨j (g s), w⟩) :
      (⟨i (m s), α.fiberMap (m s) v⟩ : TotalSpace Unit D'.Fiber) =
        ⟨j (g s), β.fiberMap (g s) w⟩ := by
    obtain rfl := (TotalSpace.mk_inj (E := D.Fiber)).1 <|
      (mk_fiberMap_pullbackFunctorCompIsoOfCommSq_hom_app sq.hom_w D s v).trans hvw
    exact (pullbackMap_comp_hom_app_eq_iff sq.hom_w).1 h s v
  have heq {x y : X} (hxy : x = y) (T : D.Fiber x →ₗ[𝕜] D'.Fiber x)
      (T' : D.Fiber y →ₗ[𝕜] D'.Fiber y)
      (hT : ∀ v w, (⟨x, v⟩ : TotalSpace Unit D.Fiber) = ⟨y, w⟩ →
        (⟨x, T v⟩ : TotalSpace Unit D'.Fiber) = ⟨y, T' w⟩) : T ≍ T' := by
    subst hxy
    exact heq_of_eq (LinearMap.ext fun v ↦ (TotalSpace.mk_inj (E := D'.Fiber)).1 (hT v v rfl))
  obtain ⟨φ, hα, hβ⟩ := TauCeti.Types.exists_forall_eq_of_isPushout
    ((forget TopCat).map_isPushout sq) (T := fun x ↦ D.Fiber x →ₗ[𝕜] D'.Fiber x)
    (fun a ↦ α.fiberMap a) (fun b ↦ β.fiberMap b) fun s ↦ heq (sq.w_apply s) _ _ (hv s)
  obtain ⟨u, hu⟩ := exists_hom_fiberMap_eq_of_isQuotientMap_sumElim (f := i.hom) (g := j.hom)
    (TopCat.isQuotientMap_sumElim_of_isPushout sq) φ α β (fun a ↦ (hα a).symm) fun b ↦ (hβ b).symm
  exact ⟨u, hom_ext fun a ↦ (fiberMap_pullbackMap _ _ a).trans ((hu _).trans (hα a)),
    hom_ext fun b ↦ (fiberMap_pullbackMap _ _ b).trans ((hu _).trans (hβ b))⟩

end Hom

section PatchingFunctor

/-- **The functor to clutching data is faithful**: a bundle map over the corner of a pushout square
is determined by its pullbacks to the two sides. -/
theorem faithful_patchingFunctor_of_isPushout (sq : IsPushout m g i j) :
    (CategoricalPullback.patchingFunctor (pullbackFunctorCompIsoOfCommSq 𝕜 sq.hom_w)).Faithful where
  map_injective {D D' u v} huv := by
    have hi := congrArg CategoricalPullback.Hom.fst huv
    have hj := congrArg CategoricalPullback.Hom.snd huv
    rw [CategoricalPullback.patchingFunctor_map_fst, CategoricalPullback.patchingFunctor_map_fst,
      pullbackFunctor_map, pullbackFunctor_map] at hi
    rw [CategoricalPullback.patchingFunctor_map_snd, CategoricalPullback.patchingFunctor_map_snd,
      pullbackFunctor_map, pullbackFunctor_map] at hj
    exact hom_ext_of_isPushout sq hi hj

/-- **The functor to clutching data is full**: morphisms of the clutching data of two bundles over
the corner of a pushout square come from bundle maps. -/
theorem full_patchingFunctor_of_isPushout (sq : IsPushout m g i j) :
    (CategoricalPullback.patchingFunctor (pullbackFunctorCompIsoOfCommSq 𝕜 sq.hom_w)).Full where
  map_surjective {D D'} c := by
    obtain ⟨u, hi, hj⟩ := exists_hom_of_isPushout sq c.fst c.snd c.w
    exact ⟨u, CategoricalPullback.hom_ext
      ((CategoricalPullback.patchingFunctor_map_fst _ u).trans <|
        (pullbackFunctor_map _ _ u).trans hi)
      ((CategoricalPullback.patchingFunctor_map_snd _ u).trans <|
        (pullbackFunctor_map _ _ u).trans hj)⟩

variable (𝕜) in
/-- **The functor to clutching data is fully faithful.** Let `X` be the pushout of `m : S ⟶ A` and
`g : S ⟶ B`. Bundles over `X` embed fully faithfully into the triples of a bundle over `A`, a bundle
over `B` and an isomorphism of their pullbacks to `S`. -/
noncomputable def fullyFaithfulPatchingFunctorOfIsPushout (sq : IsPushout m g i j) :
    (CategoricalPullback.patchingFunctor
      (pullbackFunctorCompIsoOfCommSq 𝕜 sq.hom_w)).FullyFaithful :=
  have := faithful_patchingFunctor_of_isPushout (𝕜 := 𝕜) sq
  have := full_patchingFunctor_of_isPushout (𝕜 := 𝕜) sq
  .ofFullyFaithful _

end PatchingFunctor

end TauCeti.FiniteRankAtlas
