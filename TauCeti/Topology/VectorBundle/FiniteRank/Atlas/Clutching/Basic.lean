/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.Topology.Category.TopCat.Pushout
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Pullback
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Chart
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

## Main declarations

* `FiniteRankAtlas.continuousOn_inverse_comp_of_isPushout`: the transition between two frames over
  `X` is continuous if the frames are continuous over the two sides.
* `FiniteRankAtlas.exists_hom_of_isPushout`, `FiniteRankAtlas.hom_ext_of_isPushout`: bundle maps
  over a pushout are glued from bundle maps over the two sides.
* `FiniteRankAtlas.pullbackFunctorCompIsoOfCommSq`: the two ways of pulling back along a commutative
  square are isomorphic.
* `FiniteRankAtlas.fullyFaithfulPatchingFunctorOfIsPushout`: the functor from bundles over a pushout
  to clutching data is fully faithful.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter I, §1.4.
* M. Karoubi, *K-Theory: An Introduction*, Grundlehren **226**, Springer (1978), Chapter I, §3.
-/

public section

open Bundle CategoryTheory CategoryTheory.Limits Topology

namespace TauCeti.FiniteRankAtlas

universe u v w

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {S A B X : TopCat.{u}} {m : S ⟶ A} {g : S ⟶ B}
  {i : A ⟶ X} {j : B ⟶ X}

/-- **Continuity of transitions over a pushout.** Let `V` be a family of topological vector spaces
over the corner of a pushout square whose pullbacks to the two sides are identified with the fibres
of bundles `E` and `F`, and let `f` and `f'` be families of operators from coordinate spaces to `V`
which over an open set `U` are continuous when read in `E` and in `F`. If `f'` is invertible over
`U`, then the operators `(f' x)⁻¹ ∘ f x` between coordinate spaces are continuous on `U`. -/
theorem continuousOn_inverse_comp_of_isPushout (sq : IsPushout m g i j) {V : X → Type w}
    [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
    {E : FiniteRankAtlas 𝕜 A} {F : FiniteRankAtlas 𝕜 B} (eA : ∀ a, E.Fiber a ≃L[𝕜] V (i a))
    (eB : ∀ b, F.Fiber b ≃L[𝕜] V (j b)) {ι κ : Type*} [Finite ι] [DecidableEq ι]
    [DecidableEq κ] {f : ∀ x, (ι → 𝕜) →L[𝕜] V x} {f' : ∀ x, (κ → 𝕜) →L[𝕜] V x} {U : Set X}
    (hU : IsOpen U) (hinv : ∀ x ∈ U, (f' x).IsInvertible)
    (hfA : ∀ k, ContinuousOn (fun a ↦
      (⟨a, (eA a).symm (f (i a) (Pi.single k 1))⟩ : TotalSpace Unit E.Fiber)) (i ⁻¹' U))
    (hfB : ∀ k, ContinuousOn (fun b ↦
      (⟨b, (eB b).symm (f (j b) (Pi.single k 1))⟩ : TotalSpace Unit F.Fiber)) (j ⁻¹' U))
    (hfA' : ∀ k, ContinuousOn (fun a ↦
      (⟨a, (eA a).symm (f' (i a) (Pi.single k 1))⟩ : TotalSpace Unit E.Fiber)) (i ⁻¹' U))
    (hfB' : ∀ k, ContinuousOn (fun b ↦
      (⟨b, (eB b).symm (f' (j b) (Pi.single k 1))⟩ : TotalSpace Unit F.Fiber)) (j ⁻¹' U)) :
    ContinuousOn (fun x ↦ (f' x).inverse.comp (f x)) U := by
  -- On each side, compare with the transition between the frames of `E` or `F`.
  have key {Y : Type u} [TopologicalSpace Y] {C : FiniteRankAtlas 𝕜 Y} {p : Y → X}
      (hp : Continuous p) (e : ∀ y, C.Fiber y ≃L[𝕜] V (p y))
      (hf : ∀ k, ContinuousOn (fun y ↦
        (⟨y, (e y).symm (f (p y) (Pi.single k 1))⟩ : TotalSpace Unit C.Fiber)) (p ⁻¹' U))
      (hf' : ∀ k, ContinuousOn (fun y ↦
        (⟨y, (e y).symm (f' (p y) (Pi.single k 1))⟩ : TotalSpace Unit C.Fiber)) (p ⁻¹' U))
      (y : Y) (hy : p y ∈ U) : ContinuousAt (fun y ↦ (f' (p y)).inverse.comp (f (p y))) y := by
    have hn := (hU.preimage hp).mem_nhds hy
    have he (y : Y) : ((e y).symm : V (p y) →L[𝕜] C.Fiber y).IsInvertible := ⟨_, rfl⟩
    refine (continuousAt_inverse_comp (b := id)
      (φ := fun y ↦ ((e y).symm : V (p y) →L[𝕜] C.Fiber y).comp (f (p y)))
      (ψ := fun y ↦ ((e y).symm : V (p y) →L[𝕜] C.Fiber y).comp (f' (p y)))
      (fun k ↦ (hf k).continuousAt hn) (fun k ↦ (hf' k).continuousAt hn)
      ((he y).comp (hinv _ hy))).congr (.of_forall fun y ↦ ?_)
    exact (he y).inverse_comp_comp_comp _ _
  refine ((TopCat.isQuotientMap_sumElim_of_isPushout sq).continuousOn_isOpen_iff hU).2
    fun p hp ↦ ContinuousAt.continuousWithinAt ?_
  rcases p with a | b
  · exact IsOpenEmbedding.inl.continuousAt_iff.1 (key i.hom.continuous eA hfA hfA' a hp)
  · exact IsOpenEmbedding.inr.continuousAt_iff.1 (key j.hom.continuous eB hfB hfB' b hp)

variable (𝕜) in
/-- The two ways of pulling bundles back along a commutative square are naturally isomorphic, by the
identity on every fibre. -/
def pullbackFunctorCompIsoOfCommSq (h : m ≫ i = g ≫ j) :
    pullbackFunctor 𝕜 i.hom ⋙ pullbackFunctor 𝕜 m.hom ≅
      pullbackFunctor 𝕜 j.hom ⋙ pullbackFunctor 𝕜 g.hom :=
  eqToIso <| (pullbackFunctor_comp m.hom i.hom).trans <|
    (congrArg (fun f : S ⟶ X ↦ pullbackFunctor 𝕜 f.hom) h).trans
      (pullbackFunctor_comp g.hom j.hom).symm

/-- A vector of the pullback of a bundle along the first way round a commutative square is the same
vector of the bundle as its image under `pullbackFunctorCompIsoOfCommSq`. -/
theorem mk_fiberMap_pullbackFunctorCompIsoOfCommSq_hom_app (h : m ≫ i = g ≫ j)
    (D : FiniteRankAtlas 𝕜 X) (s : S) (v : D.Fiber (i (m s))) :
    (⟨j (g s), ((pullbackFunctorCompIsoOfCommSq 𝕜 h).hom.app D).fiberMap s v⟩ :
      TotalSpace Unit D.Fiber) = ⟨i (m s), v⟩ := by
  have key {f f' : S ⟶ X} (hf : f = f') (v : D.Fiber (f s)) :
      (⟨f' s, (eqToHom (congrArg (fun f : S ⟶ X ↦ D.pullback f.hom) hf)).fiberMap s v⟩ :
        TotalSpace Unit D.Fiber) = ⟨f s, v⟩ := by
    subst hf
    rw [eqToHom_refl, fiberMap_id]
    exact congrArg (TotalSpace.mk (f s)) (LinearMap.id_apply v)
  rw [pullbackFunctorCompIsoOfCommSq, eqToIso.hom, eqToHom_app]
  exact key h v

/-- A vector of the pullback of a bundle along the second way round a commutative square is the same
vector of the bundle as its image under the inverse of `pullbackFunctorCompIsoOfCommSq`. -/
theorem mk_fiberMap_pullbackFunctorCompIsoOfCommSq_inv_app (h : m ≫ i = g ≫ j)
    (D : FiniteRankAtlas 𝕜 X) (s : S) (v : D.Fiber (j (g s))) :
    (⟨i (m s), ((pullbackFunctorCompIsoOfCommSq 𝕜 h).inv.app D).fiberMap s v⟩ :
      TotalSpace Unit D.Fiber) = ⟨j (g s), v⟩ :=
  (mk_fiberMap_pullbackFunctorCompIsoOfCommSq_hom_app h D s _).symm.trans <|
    congrArg (TotalSpace.mk (F := Unit) (E := D.Fiber) (j (g s)))
      (((pullbackFunctorCompIsoOfCommSq 𝕜 h).app D).finiteRankAtlas_fiberMap_inv_hom_id_apply s v)

/-- Let `G` be a bundle over the corner of a commutative square, and let `α` and `β` be bundle maps
from `E` and `F` to its pullbacks to the two sides. Then `α` and `β` are compatible with a bundle
map `φ` over the attaching space, that is, they satisfy the condition on morphisms of clutching
data, exactly when `α` sends each vector of `E` to the same vector of `G` as `β` sends its image
under `φ`. -/
theorem pullbackMap_comp_hom_app_eq_iff (h : m ≫ i = g ≫ j) {E : FiniteRankAtlas 𝕜 A}
    {F : FiniteRankAtlas 𝕜 B} {G : FiniteRankAtlas 𝕜 X} {φ : E.pullback m.hom ⟶ F.pullback g.hom}
    {α : E ⟶ G.pullback i.hom} {β : F ⟶ G.pullback j.hom} :
    pullbackMap m.hom α ≫ (pullbackFunctorCompIsoOfCommSq 𝕜 h).hom.app G =
        φ ≫ pullbackMap g.hom β ↔
      ∀ (s : S) (v : E.Fiber (m s)), (⟨i (m s), α.fiberMap (m s) v⟩ : TotalSpace Unit G.Fiber) =
        ⟨j (g s), β.fiberMap (g s) (φ.fiberMap s v)⟩ := by
  -- The objects in the equation are values of composite functors, which agree with iterated
  -- pullbacks only by definition, so `fiberMap_comp` is applied by unification, not by `rw`.
  have hl (s : S) (v : E.Fiber (m s)) :=
    (LinearMap.congr_fun (fiberMap_comp (pullbackMap m.hom α)
      ((pullbackFunctorCompIsoOfCommSq 𝕜 h).hom.app G) s) v).trans <|
        congrArg (((pullbackFunctorCompIsoOfCommSq 𝕜 h).hom.app G).fiberMap s) <|
          LinearMap.congr_fun (fiberMap_pullbackMap m.hom α s) v
  have hr (s : S) (v : E.Fiber (m s)) :=
    (LinearMap.congr_fun (fiberMap_comp φ (pullbackMap g.hom β) s) v).trans <|
      LinearMap.congr_fun (fiberMap_pullbackMap g.hom β s) (φ.fiberMap s v)
  have hG (s : S) (v : E.Fiber (m s)) :=
    mk_fiberMap_pullbackFunctorCompIsoOfCommSq_hom_app h G s (α.fiberMap (m s) v)
  refine ⟨fun H s v ↦ (hG s v).symm.trans <| congrArg (TotalSpace.mk (j (g s))) <|
    (hl s v).symm.trans <| (LinearMap.congr_fun (congrArg (Hom.fiberMap · s) H) v).trans (hr s v),
    fun H ↦ hom_ext fun s ↦ LinearMap.ext fun v ↦ (hl s v).trans <| Eq.trans ?_ (hr s v).symm⟩
  exact (TotalSpace.mk_inj (E := G.Fiber)).1 ((hG s v).trans (H s v))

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
    (h : pullbackMap m.hom α ≫ (pullbackFunctorCompIsoOfCommSq 𝕜 sq.w).hom.app D' =
      (pullbackFunctorCompIsoOfCommSq 𝕜 sq.w).hom.app D ≫ pullbackMap g.hom β) :
    ∃ u : D ⟶ D', pullbackMap i.hom u = α ∧ pullbackMap j.hom u = β := by
  -- Read `h` on the vectors of `D` and `D'`.
  have hv (s : S) (v : D.Fiber (i (m s))) (w : D.Fiber (j (g s)))
      (hvw : (⟨i (m s), v⟩ : TotalSpace Unit D.Fiber) = ⟨j (g s), w⟩) :
      (⟨i (m s), α.fiberMap (m s) v⟩ : TotalSpace Unit D'.Fiber) =
        ⟨j (g s), β.fiberMap (g s) w⟩ := by
    obtain rfl := (TotalSpace.mk_inj (E := D.Fiber)).1 <|
      (mk_fiberMap_pullbackFunctorCompIsoOfCommSq_hom_app sq.w D s v).trans hvw
    exact (pullbackMap_comp_hom_app_eq_iff sq.w).1 h s v
  have heq {x y : X} (hxy : x = y) (T : D.Fiber x →ₗ[𝕜] D'.Fiber x)
      (T' : D.Fiber y →ₗ[𝕜] D'.Fiber y)
      (hT : ∀ v w, (⟨x, v⟩ : TotalSpace Unit D.Fiber) = ⟨y, w⟩ →
        (⟨x, T v⟩ : TotalSpace Unit D'.Fiber) = ⟨y, T' w⟩) : T ≍ T' := by
    subst hxy
    exact heq_of_eq (LinearMap.ext fun v ↦ (TotalSpace.mk_inj (E := D'.Fiber)).1 (hT v v rfl))
  obtain ⟨φ, hα, hβ⟩ := sq.exists_forall_eq_of_heq (T := fun x ↦ D.Fiber x →ₗ[𝕜] D'.Fiber x)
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
    (CategoricalPullback.patchingFunctor (pullbackFunctorCompIsoOfCommSq 𝕜 sq.w)).Faithful where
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
    (CategoricalPullback.patchingFunctor (pullbackFunctorCompIsoOfCommSq 𝕜 sq.w)).Full where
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
      (pullbackFunctorCompIsoOfCommSq 𝕜 sq.w)).FullyFaithful :=
  have := faithful_patchingFunctor_of_isPushout (𝕜 := 𝕜) sq
  have := full_patchingFunctor_of_isPushout (𝕜 := 𝕜) sq
  .ofFullyFaithful _

end PatchingFunctor

end TauCeti.FiniteRankAtlas
