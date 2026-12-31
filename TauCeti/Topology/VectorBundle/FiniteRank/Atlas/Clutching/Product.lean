/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Preadditive
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Biproduct
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Clutching.Existence
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.HomotopyInvariance
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Map
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Clutching.Homotopy

/-!
# Clutching bundles over a product with a glued space

Let `A` be a compact R₁ space, `B` a regular space, `m : S → A` a closed embedding and `g : S → B` a
map, and let `X × T` be glued from `X × A` and `X × B` along `X × S` by `id × m` and `id × g`. This
is a hypothesis on the products: if `T` is glued from `A` and `B`, it does not follow for every
space `X`. A *clutching datum* over `X × S`
consists of two bundles `E` and `F` over `X` and an isomorphism `φ` of their pullbacks to `X × S`
(`TauCeti.FiniteRankAtlas.ProdClutchingData`). It is a continuous family of isomorphisms `E_x ≃ F_x`
indexed by `S`. Clutching pulls `E` back to `X × A` and `F` back to `X × B` and glues the two
bundles by `φ`, from the first side to the second. The result is a bundle over `X × T`
(`TauCeti.FiniteRankAtlas.prodClutchingFunctor`), described on vectors by
`TauCeti.FiniteRankAtlas.mk_fiberMap_prodClutchingFunctorCompPullbackInlIso_inv_app`. The main
example is the sphere `T = S²`, glued from two discs along the circle.

## Main results

* A bundle over `X × T` is the bundle clutched from `(E, F, φ)` exactly when its pullbacks to
  `X × A` and `X × B` are those of `E` and `F`, compatibly with `φ`
  (`TauCeti.FiniteRankAtlas.nonempty_prodClutchingFunctor_obj_iso_iff`).
* Two data give isomorphic bundles exactly when they differ by a change of trivialization over
  `X × A` and `X × B` (`TauCeti.FiniteRankAtlas.nonempty_prodClutchingFunctor_obj_iso_obj_iff`).
* If `A` and `B` are contractible and compact, every bundle over `X × T` is clutched
  (`TauCeti.FiniteRankAtlas.essSurj_prodClutchingFunctor`). It can be clutched from an automorphism
  of the pullback of a single bundle `E` that is the identity over a chosen point `s₀ : S`
  (`TauCeti.FiniteRankAtlas.exists_sliceIso_eq_refl_and_nonempty_prodClutchingFunctor_obj_iso`).
* Homotopic clutching isomorphisms give isomorphic bundles
  (`TauCeti.FiniteRankAtlas.nonempty_prodClutchingFunctor_obj_iso_of_finiteRankAtlasHomotopic`).
* If `m` and `g` are nullhomotopic, for instance if `A` and `B` are contractible, isomorphic
  clutched bundles have clutching isomorphisms that are homotopic up to isomorphisms over `X`
  (`TauCeti.FiniteRankAtlas.exists_finiteRankAtlasHomotopic_of_prodClutchingFunctor_obj_iso`). For
  automorphisms normalized in this way, they are homotopic up to conjugation
  (`TauCeti.FiniteRankAtlas.exists_finiteRankAtlasHomotopic_conj_of_prodClutchingFunctor_obj_iso`).
* Clutching is additive, so a clutching isomorphism compatible with finite biproducts gives the
  biproduct of the clutched bundles
  (`TauCeti.FiniteRankAtlas.nonempty_prodClutchingFunctor_obj_iso_biproduct`, and
  `TauCeti.FiniteRankAtlas.nonempty_prodClutchingFunctor_obj_iso_biprod` for two summands). It
  sends the identity of `E` to the pullback of `E`, and commutes with pullback in `X`
  (`TauCeti.FiniteRankAtlas.nonempty_prodClutchingFunctor_obj_refl_iso`,
  `TauCeti.FiniteRankAtlas.nonempty_prodClutchingFunctor_obj_pullback_iso`).

The bundles are real or complex, over a paracompact regular space `X`, for instance a paracompact
Hausdorff space, and may have different ranks at different points.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter I, §1.4 and Chapter II, §2.2.
* A. Hatcher, *Vector Bundles and K-Theory*, §1.2 and §2.1.
-/

public section

open Bundle CategoryTheory CategoryTheory.Limits Topology
open scoped CategoryTheory.Limits.CategoricalPullback

namespace TauCeti.FiniteRankAtlas

universe u v w

section Data

variable (𝕜 : Type v) [NontriviallyNormedField 𝕜] (X : Type u) [TopologicalSpace X]
  {S A B : Type*} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]

variable (S) in
/-- Clutching data over `X × S`: two bundles `P.fst` and `P.snd` over `X` and an isomorphism
`P.iso`, from the first to the second, of their pullbacks to `X × S`. A morphism of data is a pair
of bundle maps over `X` compatible with the isomorphisms. -/
abbrev ProdClutchingData : Type _ :=
  (pullbackFunctor 𝕜 (ContinuousMap.fst : C(X × S, X))) ⊡
    (pullbackFunctor 𝕜 (ContinuousMap.fst : C(X × S, X)))

variable (m : C(S, A)) (g : C(S, B))

/-- Pulling a bundle over `X` back to `X × A` and then to `X × S` is pulling it back to `X × S`. -/
@[instance_reducible]
private def prodSquare : CatCommSq (pullbackFunctor 𝕜 (ContinuousMap.fst : C(X × S, X)))
    (pullbackFunctor 𝕜 (ContinuousMap.fst : C(X × A, X))) (𝟭 _)
    (pullbackFunctor 𝕜 ((ContinuousMap.id X).prodMap m)) :=
  -- The iterated pullback is literally the pullback along `fst ∘ (id × m) = fst` (`pullback_comp`),
  -- so the components are identities, and the identity laws are applied by unification.
  ⟨NatIso.ofComponents (fun E ↦ Iso.refl (E.pullback (ContinuousMap.fst : C(X × S, X))))
    fun u ↦ (Category.comp_id (pullbackMap (ContinuousMap.fst : C(X × S, X)) u)).trans <|
      (pullbackMap_pullbackMap ((ContinuousMap.id X).prodMap m) .fst u).symm.trans
        (Category.id_comp _).symm⟩

variable {𝕜 X}

private theorem prodSquare_iso_hom_app (E : FiniteRankAtlas 𝕜 X) :
    (prodSquare 𝕜 X m).iso.hom.app E = 𝟙 (E.pullback (ContinuousMap.fst : C(X × S, X))) := (rfl)

private theorem prodSquare_iso_inv_app (E : FiniteRankAtlas 𝕜 X) :
    (prodSquare 𝕜 X m).iso.inv.app E = 𝟙 (E.pullback (ContinuousMap.fst : C(X × S, X))) := (rfl)

variable (𝕜 X) in
/-- The transformation of cospans that pulls a clutching datum over `X × S` back to `X × A` on the
first bundle and to `X × B` on the second. -/
private def prodTransform :
    CatCospanTransform (pullbackFunctor 𝕜 (ContinuousMap.fst : C(X × S, X)))
      (pullbackFunctor 𝕜 (ContinuousMap.fst : C(X × S, X)))
      (pullbackFunctor 𝕜 ((ContinuousMap.id X).prodMap m))
      (pullbackFunctor 𝕜 ((ContinuousMap.id X).prodMap g)) where
  left := pullbackFunctor 𝕜 (ContinuousMap.fst : C(X × A, X))
  right := pullbackFunctor 𝕜 (ContinuousMap.fst : C(X × B, X))
  base := 𝟭 _
  squareLeft := prodSquare 𝕜 X m
  squareRight := prodSquare 𝕜 X g

private theorem map_prodTransform_obj_iso_hom (P : ProdClutchingData 𝕜 X S) :
    ((CategoricalPullback.map (prodTransform 𝕜 X m g)).obj P).iso.hom = P.iso.hom := by
  -- The two outer factors are identities, over objects that agree only by definition.
  refine (CategoricalPullback.map_obj_iso_hom _ _).trans ?_
  refine (congrArg₂ (· ≫ P.iso.hom ≫ ·) (prodSquare_iso_inv_app m P.fst)
    (prodSquare_iso_hom_app g P.snd)).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- **Normalization of clutching data.** Every clutching datum is isomorphic to one given by an
automorphism of the pullback of a single bundle that restricts to the identity over `X × {s₀}`. -/
theorem exists_sliceIso_eq_refl_and_nonempty_iso (P : ProdClutchingData 𝕜 X S) (s₀ : S) :
    ∃ f : P.fst.pullback (ContinuousMap.fst : C(X × S, X)) ≅ P.fst.pullback ContinuousMap.fst,
      sliceIso f s₀ = Iso.refl _ ∧ Nonempty (P ≅ ⟨P.fst, P.fst, f⟩) := by
  let b : P.snd ≅ P.fst := (sliceIso P.iso s₀).symm
  let f : P.fst.pullback (ContinuousMap.fst : C(X × S, X)) ≅ P.fst.pullback ContinuousMap.fst :=
    P.iso ≪≫ (pullbackFunctor 𝕜 ContinuousMap.fst).mapIso b
  refine ⟨f, ?_, ⟨CategoricalPullback.mkIso (.refl _) b ?_⟩⟩
  · have hf : sliceIso f s₀ = sliceIso P.iso s₀ ≪≫ b :=
      (sliceIso_trans _ _ s₀).trans (congrArg _ (sliceIso_mapIso b s₀))
    rw [hf, Iso.self_symm_id]
  · -- `f` is an automorphism of the object of `pullbackFunctor` only by unfolding it, so the
    -- identity laws are applied by unification.
    exact (congrArg (· ≫ f.hom) ((pullbackFunctor 𝕜 .fst).map_id P.fst)).trans
      (Category.id_comp f.hom)

end Data

section Functor

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X]
  {S A B T : Type w} [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace T] {m : C(S, A)} {g : C(S, B)} {i : C(A, T)} {j : C(B, T)}
  [ParacompactSpace X] [RegularSpace X] [CompactSpace A] [R1Space A] [RegularSpace B]
  (sq : IsPushout (TopCat.ofHom ((ContinuousMap.id X).prodMap m))
    (TopCat.ofHom ((ContinuousMap.id X).prodMap g)) (TopCat.ofHom ((ContinuousMap.id X).prodMap i))
    (TopCat.ofHom ((ContinuousMap.id X).prodMap j))) (hm : IsClosedEmbedding m)

variable (𝕜) in
/-- **Generalized clutching.** The bundle over `X × T` glued from the pullback of `P.fst` to `X × A`
and the pullback of `P.snd` to `X × B` by the isomorphism `P.iso` over `X × S`, functorially in the
clutching datum `P`. -/
noncomputable def prodClutchingFunctor : ProdClutchingData 𝕜 X S ⥤ FiniteRankAtlas 𝕜 (X × T) :=
  CategoricalPullback.map (prodTransform 𝕜 X m g) ⋙
    (clutchingEquivalence 𝕜 sq (.prodMap .id hm)).inverse

variable (𝕜) in
/-- The pullback of the clutched bundle to `X × A` is the pullback of the first bundle, naturally in
the clutching datum. -/
noncomputable def prodClutchingFunctorCompPullbackInlIso :
    prodClutchingFunctor 𝕜 sq hm ⋙ pullbackFunctor 𝕜 ((ContinuousMap.id X).prodMap i) ≅
      CategoricalPullback.π₁ _ _ ⋙ pullbackFunctor 𝕜 .fst :=
  -- By definition `map ψ ⋙ π₁` is `π₁ ⋙ ψ.left`.
  Functor.isoWhiskerLeft (CategoricalPullback.map (prodTransform 𝕜 X m g))
    (clutchingInverseCompPullbackInlIso 𝕜 sq (.prodMap .id hm))

variable (𝕜) in
/-- The pullback of the clutched bundle to `X × B` is the pullback of the second bundle, naturally
in the clutching datum. -/
noncomputable def prodClutchingFunctorCompPullbackInrIso :
    prodClutchingFunctor 𝕜 sq hm ⋙ pullbackFunctor 𝕜 ((ContinuousMap.id X).prodMap j) ≅
      CategoricalPullback.π₂ _ _ ⋙ pullbackFunctor 𝕜 .fst :=
  -- By definition `map ψ ⋙ π₂` is `π₂ ⋙ ψ.right`.
  Functor.isoWhiskerLeft (CategoricalPullback.map (prodTransform 𝕜 X m g))
    (clutchingInverseCompPullbackInrIso 𝕜 sq (.prodMap .id hm))

variable {sq hm} {P Q : ProdClutchingData 𝕜 X S}

variable (P) in
/-- **The gluing in the clutched bundle.** Over the point of `X × T` that comes from `s : S`, a
vector `v` of the first bundle at `x` is glued to the vector `P.iso (x, s) v` of the second. -/
theorem mk_fiberMap_prodClutchingFunctorCompPullbackInlIso_inv_app (x : X) (s : S)
    (v : P.fst.Fiber x) :
    (⟨(x, i (m s)),
        ((prodClutchingFunctorCompPullbackInlIso 𝕜 sq hm).inv.app P).fiberMap (x, m s) v⟩ :
      TotalSpace Unit ((prodClutchingFunctor 𝕜 sq hm).obj P).Fiber) =
      ⟨(x, j (g s)), ((prodClutchingFunctorCompPullbackInrIso 𝕜 sq hm).inv.app P).fiberMap (x, g s)
        (P.iso.hom.fiberMap (x, s) v)⟩ := by
  have h := (pullbackMap_comp_hom_app_eq_iff sq.toCommSq.hom_comp_eq).1
    (pullbackMap_clutchingInverseCompPullbackInlIso_inv_app_comp sq (.prodMap .id hm)
      ((CategoricalPullback.map (prodTransform 𝕜 X m g)).obj P)) (x, s) v
  rw [map_prodTransform_obj_iso_hom] at h
  -- `h` is the goal after unfolding the definitions of the two whiskered isomorphisms.
  exact h

/-- A bundle `D` over `X × T` is the bundle clutched from `P` exactly when its pullbacks to `X × A`
and `X × B` are those of `P.fst` and `P.snd`, by isomorphisms `α` and `β` such that `α` sends every
vector over `X × S` to the same vector of `D` as `β` sends its image under `P.iso`. -/
theorem nonempty_prodClutchingFunctor_obj_iso_iff {D : FiniteRankAtlas 𝕜 (X × T)} :
    Nonempty ((prodClutchingFunctor 𝕜 sq hm).obj P ≅ D) ↔
      ∃ (α : P.fst.pullback (ContinuousMap.fst : C(X × A, X)) ≅
            D.pullback ((ContinuousMap.id X).prodMap i))
        (β : P.snd.pullback (ContinuousMap.fst : C(X × B, X)) ≅
            D.pullback ((ContinuousMap.id X).prodMap j)),
        ∀ (x : X) (s : S) (v : P.fst.Fiber x),
          (⟨(x, i (m s)), α.hom.fiberMap (x, m s) v⟩ : TotalSpace Unit D.Fiber) =
            ⟨(x, j (g s)), β.hom.fiberMap (x, g s) (P.iso.hom.fiberMap (x, s) v)⟩ := by
  let e := clutchingEquivalence 𝕜 sq (.prodMap .id hm)
  let R := (CategoricalPullback.map (prodTransform 𝕜 X m g)).obj P
  have h : Nonempty ((prodClutchingFunctor 𝕜 sq hm).obj P ≅ D) ↔ Nonempty (R ≅ e.functor.obj D) :=
    ⟨fun ⟨a⟩ ↦ ⟨(e.counitIso.app R).symm ≪≫ e.functor.mapIso a⟩,
      fun ⟨b⟩ ↦ ⟨e.inverse.mapIso b ≪≫ (e.unitIso.app D).symm⟩⟩
  have he : e.functor = _ := clutchingEquivalence_functor sq (.prodMap .id hm)
  rw [he] at h
  refine h.trans (CategoricalPullback.nonempty_iso_iff.trans ?_)
  -- The components of `R` and of the patching functor at `D` are the pullbacks in the statement by
  -- definition.
  refine exists_congr fun α ↦ exists_congr fun β ↦ ?_
  refine (pullbackMap_comp_hom_app_eq_iff sq.toCommSq.hom_comp_eq (φ := R.iso.hom)
    (α := α.hom) (β := β.hom)).trans ?_
  have hR : R.iso.hom = P.iso.hom := map_prodTransform_obj_iso_hom m g P
  rw [hR]
  exact Prod.forall

variable (P Q) in
/-- **Change of trivialization**, as an equation of bundle maps over `X × S`. Two clutching data
give isomorphic bundles over `X × T` exactly when there are isomorphisms `α` over `X × A` and `β`
over `X × B` of the pulled-back bundles whose pullbacks to `X × S` carry one clutching isomorphism
to the other. See `nonempty_prodClutchingFunctor_obj_iso_obj_iff` for the statement on vectors. -/
theorem nonempty_prodClutchingFunctor_obj_iso_obj_iff_exists_comp_eq :
    Nonempty ((prodClutchingFunctor 𝕜 sq hm).obj P ≅ (prodClutchingFunctor 𝕜 sq hm).obj Q) ↔
      ∃ (α : P.fst.pullback (ContinuousMap.fst : C(X × A, X)) ≅ Q.fst.pullback ContinuousMap.fst)
        (β : P.snd.pullback (ContinuousMap.fst : C(X × B, X)) ≅ Q.snd.pullback ContinuousMap.fst),
        pullbackMap ((ContinuousMap.id X).prodMap m) α.hom ≫ Q.iso.hom =
          P.iso.hom ≫ pullbackMap ((ContinuousMap.id X).prodMap g) β.hom := by
  let M := CategoricalPullback.map (prodTransform 𝕜 X m g)
  have h : Nonempty ((prodClutchingFunctor 𝕜 sq hm).obj P ≅ (prodClutchingFunctor 𝕜 sq hm).obj Q) ↔
      Nonempty (M.obj P ≅ M.obj Q) :=
    (clutchingEquivalence 𝕜 sq (.prodMap .id hm)).fullyFaithfulInverse.isoEquiv.nonempty_congr.symm
  have hP : (M.obj P).iso.hom = P.iso.hom := map_prodTransform_obj_iso_hom m g P
  have hQ : (M.obj Q).iso.hom = Q.iso.hom := map_prodTransform_obj_iso_hom m g Q
  refine h.trans (CategoricalPullback.nonempty_iso_iff.trans ?_)
  rw [hP, hQ]
  -- The components of `M.obj P` and `M.obj Q` are the pullbacks in the statement by definition.
  exact Iff.rfl

/-- **Change of trivialization.** Two clutching data give isomorphic bundles over `X × T` exactly
when there are isomorphisms `α` over `X × A` and `β` over `X × B` of the pulled-back bundles that
carry one clutching isomorphism to the other: `Q.iso ∘ α = β ∘ P.iso` over `X × S`. -/
theorem nonempty_prodClutchingFunctor_obj_iso_obj_iff :
    Nonempty ((prodClutchingFunctor 𝕜 sq hm).obj P ≅ (prodClutchingFunctor 𝕜 sq hm).obj Q) ↔
      ∃ (α : P.fst.pullback (ContinuousMap.fst : C(X × A, X)) ≅ Q.fst.pullback ContinuousMap.fst)
        (β : P.snd.pullback (ContinuousMap.fst : C(X × B, X)) ≅ Q.snd.pullback ContinuousMap.fst),
        ∀ (x : X) (s : S) (v : P.fst.Fiber x),
          Q.iso.hom.fiberMap (x, s) (α.hom.fiberMap (x, m s) v) =
            β.hom.fiberMap (x, g s) (P.iso.hom.fiberMap (x, s) v) := by
  refine (nonempty_prodClutchingFunctor_obj_iso_obj_iff_exists_comp_eq P Q).trans <|
    exists_congr fun α ↦ exists_congr fun β ↦ ?_
  -- We regard the two pulled-back maps as maps between the objects that `P.iso` and `Q.iso` relate.
  -- These are the objects of `pullbackMap` only by unfolding `pullback`.
  let u : (pullbackFunctor 𝕜 (ContinuousMap.fst : C(X × S, X))).obj P.fst ⟶
      (pullbackFunctor 𝕜 .fst).obj Q.fst := pullbackMap ((ContinuousMap.id X).prodMap m) α.hom
  let w : (pullbackFunctor 𝕜 (ContinuousMap.fst : C(X × S, X))).obj P.snd ⟶
      (pullbackFunctor 𝕜 .fst).obj Q.snd := pullbackMap ((ContinuousMap.id X).prodMap g) β.hom
  have hu (x : X) (s : S) : u.fiberMap (x, s) = α.hom.fiberMap (x, m s) :=
    fiberMap_pullbackMap ((ContinuousMap.id X).prodMap m) α.hom (x, s)
  have hw (x : X) (s : S) : w.fiberMap (x, s) = β.hom.fiberMap (x, g s) :=
    fiberMap_pullbackMap ((ContinuousMap.id X).prodMap g) β.hom (x, s)
  have key (x : X) (s : S) :
      (u ≫ Q.iso.hom).fiberMap (x, s) = (P.iso.hom ≫ w).fiberMap (x, s) ↔
        ∀ v : P.fst.Fiber x, Q.iso.hom.fiberMap (x, s) (α.hom.fiberMap (x, m s) v) =
          β.hom.fiberMap (x, g s) (P.iso.hom.fiberMap (x, s) v) := by
    rw [fiberMap_comp, fiberMap_comp, hu, hw]
    exact LinearMap.ext_iff
  exact ⟨fun H x s ↦ (key x s).1 (congrArg (Hom.fiberMap · (x, s)) H),
    fun H ↦ hom_ext fun ⟨x, s⟩ ↦ (key x s).2 (H x s)⟩

/-- Clutching is additive, so it sends direct sums of clutching data to direct sums of bundles. -/
instance additive_prodClutchingFunctor : (prodClutchingFunctor 𝕜 sq hm).Additive := by
  -- The outer functors of `prodTransform` are by definition pullback functors.
  have : (prodTransform 𝕜 X m g).left.Additive :=
    inferInstanceAs (pullbackFunctor 𝕜 (ContinuousMap.fst : C(X × A, X))).Additive
  have : (prodTransform 𝕜 X m g).right.Additive :=
    inferInstanceAs (pullbackFunctor 𝕜 (ContinuousMap.fst : C(X × B, X))).Additive
  have : (clutchingEquivalence 𝕜 sq (.prodMap .id hm)).functor.Additive :=
    additive_clutchingEquivalence_functor sq (.prodMap .id hm)
  exact inferInstanceAs (CategoricalPullback.map (prodTransform 𝕜 X m g) ⋙
    (clutchingEquivalence 𝕜 sq (.prodMap .id hm)).inverse).Additive

/-- **Every bundle is clutched.** If `A` and `B` are contractible and compact, every bundle over
`X × T` is isomorphic to one clutched from an isomorphism over `X × S`. -/
instance essSurj_prodClutchingFunctor [ContractibleSpace A] [ContractibleSpace B]
    [CompactSpace B] :
    (prodClutchingFunctor 𝕜 sq hm).EssSurj := by
  -- The outer functors of `prodTransform` are by definition pullback functors along projections,
  -- and its middle functor is the identity.
  have : (prodTransform 𝕜 X m g).left.EssSurj := essSurj_pullbackFunctor_fst
  have : (prodTransform 𝕜 X m g).right.EssSurj := essSurj_pullbackFunctor_fst
  have : (prodTransform 𝕜 X m g).base.Full := inferInstanceAs (𝟭 _).Full
  have : (prodTransform 𝕜 X m g).base.Faithful := inferInstanceAs (𝟭 _).Faithful
  exact inferInstanceAs (CategoricalPullback.map (prodTransform 𝕜 X m g) ⋙
    (clutchingEquivalence 𝕜 sq (.prodMap .id hm)).inverse).EssSurj

/-- **Biproducts of clutching data.** Let `b₁` and `b₂` be biproducts of the first and of the second
bundles of a finite family `P` of clutching data. If a clutching isomorphism `w` between their
points is compatible with the projections, then `w` clutches the biproduct of the bundles clutched
from the data `P j`. -/
theorem nonempty_prodClutchingFunctor_obj_iso_biproduct {J : Type} [Finite J]
    {P : J → ProdClutchingData 𝕜 X S} {b₁ : Bicone fun j ↦ (P j).fst}
    {b₂ : Bicone fun j ↦ (P j).snd} (hb₁ : b₁.IsBilimit) (hb₂ : b₂.IsBilimit)
    (w : b₁.pt.pullback (ContinuousMap.fst : C(X × S, X)) ≅ b₂.pt.pullback ContinuousMap.fst)
    (hπ : ∀ j, pullbackMap .fst (b₁.«π» j) ≫ (P j).iso.hom = w.hom ≫ pullbackMap .fst (b₂.«π» j)) :
    Nonempty ((prodClutchingFunctor 𝕜 sq hm).obj ⟨b₁.pt, b₂.pt, w⟩ ≅
      ⨁ fun j ↦ (prodClutchingFunctor 𝕜 sq hm).obj (P j)) := by
  have := Fintype.ofFinite J
  have hι := CategoricalPullback.map_ι_comp_eq_of_map_π_comp_eq w hπ hb₁
  let b := CategoricalPullback.biconeMk b₁ b₂ w hπ hι
  have hb : b.IsBilimit := CategoricalPullback.biconeMkIsBilimit w hπ hι hb₁ hb₂
  let F := prodClutchingFunctor 𝕜 sq hm
  have hF : (F.mapBicone b).IsBilimit := isBilimitOfPreserves F hb
  exact ⟨biproduct.uniqueUpToIso (fun j ↦ F.obj (P j)) hF⟩

/-- **Direct sums of two clutching data.** Let `e₁` and `e₂` split the first and the second bundle
of a clutching datum `R` into those of `P` and `Q`. If the clutching isomorphisms are compatible
with the projections, then `R` clutches the direct sum of the bundles clutched from `P` and `Q`. -/
theorem nonempty_prodClutchingFunctor_obj_iso_biprod {P Q R : ProdClutchingData 𝕜 X S}
    (e₁ : R.fst ≅ P.fst ⊞ Q.fst) (e₂ : R.snd ≅ P.snd ⊞ Q.snd)
    (hfst : pullbackMap .fst (e₁.hom ≫ biprod.fst) ≫ P.iso.hom =
      R.iso.hom ≫ pullbackMap .fst (e₂.hom ≫ biprod.fst))
    (hsnd : pullbackMap .fst (e₁.hom ≫ biprod.snd) ≫ Q.iso.hom =
      R.iso.hom ≫ pullbackMap .fst (e₂.hom ≫ biprod.snd)) :
    Nonempty ((prodClutchingFunctor 𝕜 sq hm).obj R ≅
      (prodClutchingFunctor 𝕜 sq hm).obj P ⊞ (prodClutchingFunctor 𝕜 sq hm).obj Q) := by
  -- The projections define a morphism `R ⟶ P ⊞ Q` with components `e₁` and `e₂`. The values of `π₁`
  -- and `π₂` are the components by definition, so the lemmas on biproducts are applied by
  -- unification.
  let u : R ⟶ P ⊞ Q := biprod.lift ⟨_, _, hfst⟩ ⟨_, _, hsnd⟩
  have h₁ : (CategoricalPullback.π₁ _ _).map u =
      (e₁ ≪≫ ((CategoricalPullback.π₁ _ _).mapBiprod P Q).symm).hom :=
    (Iso.eq_comp_inv _).2 <| (biprod.map_lift_mapBiprod ..).trans <|
      biprod.hom_ext _ _ (biprod.lift_fst ..) (biprod.lift_snd ..)
  have h₂ : (CategoricalPullback.π₂ _ _).map u =
      (e₂ ≪≫ ((CategoricalPullback.π₂ _ _).mapBiprod P Q).symm).hom :=
    (Iso.eq_comp_inv _).2 <| (biprod.map_lift_mapBiprod ..).trans <|
      biprod.hom_ext _ _ (biprod.lift_fst ..) (biprod.lift_snd ..)
  have h₁' : IsIso ((CategoricalPullback.π₁ _ _).map u) := h₁ ▸ Iso.isIso_hom _
  have h₂' : IsIso ((CategoricalPullback.π₂ _ _).map u) := h₂ ▸ Iso.isIso_hom _
  have : IsIso u := (CategoricalPullback.isIso_iff _ _ u).2 ⟨h₁', h₂'⟩
  exact ⟨(prodClutchingFunctor 𝕜 sq hm).mapIso (asIso u) ≪≫
    (prodClutchingFunctor 𝕜 sq hm).mapBiprod P Q⟩

/-- If `A` and `B` are contractible and compact, every bundle over `X × T` is clutched from an
automorphism `f` of the pullback to `X × S` of a single bundle `E` over `X`, and `f` can be chosen
to be the identity over `X × {s₀}`. -/
theorem exists_sliceIso_eq_refl_and_nonempty_prodClutchingFunctor_obj_iso [ContractibleSpace A]
    [ContractibleSpace B] [CompactSpace B] (D : FiniteRankAtlas 𝕜 (X × T)) (s₀ : S) :
    ∃ (E : FiniteRankAtlas 𝕜 X)
      (f : E.pullback (ContinuousMap.fst : C(X × S, X)) ≅ E.pullback ContinuousMap.fst),
      sliceIso f s₀ = Iso.refl _ ∧
        Nonempty ((prodClutchingFunctor 𝕜 sq hm).obj ⟨E, E, f⟩ ≅ D) := by
  obtain ⟨f, hf, ⟨e⟩⟩ := exists_sliceIso_eq_refl_and_nonempty_iso
    ((prodClutchingFunctor 𝕜 sq hm).objPreimage D) s₀
  exact ⟨_, f, hf, ⟨((prodClutchingFunctor 𝕜 sq hm).mapIso e).symm ≪≫
    (prodClutchingFunctor 𝕜 sq hm).objObjPreimageIso D⟩⟩

/-- **Clutching depends only on the homotopy class of the clutching isomorphism.** If two
isomorphisms `φ₀` and `φ₁` over `X × S` are homotopic through isomorphisms, they clutch isomorphic
bundles over `X × T`. -/
theorem nonempty_prodClutchingFunctor_obj_iso_of_finiteRankAtlasHomotopic
    {E F : FiniteRankAtlas 𝕜 X}
    {φ₀ φ₁ : E.pullback (ContinuousMap.fst : C(X × S, X)) ≅ F.pullback ContinuousMap.fst}
    (h : φ₀.FiniteRankAtlasHomotopic φ₁) :
    Nonempty ((prodClutchingFunctor 𝕜 sq hm).obj ⟨E, F, φ₀⟩ ≅
      (prodClutchingFunctor 𝕜 sq hm).obj ⟨E, F, φ₁⟩) := by
  -- By definition, the bundle clutched from `P` is the image under the inverse of
  -- `clutchingEquivalence` of a datum over `X × A` and `X × B` with the same isomorphism as `P`.
  have e (φ : E.pullback (ContinuousMap.fst : C(X × S, X)) ≅ F.pullback ContinuousMap.fst) :
      ((CategoricalPullback.map (prodTransform 𝕜 X m g)).obj ⟨E, F, φ⟩).iso = φ :=
    Iso.ext (map_prodTransform_obj_iso_hom m g ⟨E, F, φ⟩)
  exact nonempty_clutchingEquivalence_inverse_obj_iso_of_finiteRankAtlasHomotopic sq
    (.prodMap .id hm) ((congrArg₂ Iso.FiniteRankAtlasHomotopic (e φ₀) (e φ₁)).mpr h)

/-- **The homotopy class of the clutching isomorphism.** If the gluing maps `m` and `g` are
nullhomotopic, for instance if `A` and `B` are contractible, and two data give isomorphic bundles
over `X × T`, then their clutching isomorphisms are homotopic through isomorphisms, up to
isomorphisms `a` and `b` over `X` of the first and second bundles. -/
theorem exists_finiteRankAtlasHomotopic_of_prodClutchingFunctor_obj_iso
    (hm' : m.Nullhomotopic) (hg : g.Nullhomotopic)
    (h : Nonempty ((prodClutchingFunctor 𝕜 sq hm).obj P ≅ (prodClutchingFunctor 𝕜 sq hm).obj Q)) :
    ∃ (a : P.fst ≅ Q.fst) (b : P.snd ≅ Q.snd),
      P.iso.FiniteRankAtlasHomotopic ((pullbackFunctor 𝕜 .fst).mapIso a ≪≫ Q.iso ≪≫
        ((pullbackFunctor 𝕜 .fst).mapIso b).symm) := by
  obtain ⟨α, β, H⟩ := (nonempty_prodClutchingFunctor_obj_iso_obj_iff_exists_comp_eq P Q).1 h
  obtain ⟨a₀, ha⟩ := hm'.comp_left (.snd : C(X × S, S))
  obtain ⟨b₀, hb⟩ := hg.comp_left (.snd : C(X × S, S))
  have hα := finiteRankAtlasHomotopic_mapIso_prodMk α (ContinuousMap.fst : C(X × S, X)) ha
  have hβ := finiteRankAtlasHomotopic_mapIso_prodMk β (ContinuousMap.fst : C(X × S, X)) hb
  refine ⟨sliceIso α a₀, sliceIso β b₀, ?_⟩
  have key := hα.hcomp ((Iso.FiniteRankAtlasHomotopic.refl Q.iso).hcomp hβ.symm₂)
  -- As in `nonempty_prodClutchingFunctor_obj_iso_obj_iff`, we regard the pullbacks of `α` and `β`
  -- as isomorphisms between the objects that `P.iso` and `Q.iso` relate.
  let u : (pullbackFunctor 𝕜 (ContinuousMap.fst : C(X × S, X))).obj P.fst ≅
      (pullbackFunctor 𝕜 .fst).obj Q.fst :=
    (pullbackFunctor 𝕜 (.prodMk .fst (m.comp .snd))).mapIso α
  let w : (pullbackFunctor 𝕜 (ContinuousMap.fst : C(X × S, X))).obj P.snd ≅
      (pullbackFunctor 𝕜 .fst).obj Q.snd :=
    (pullbackFunctor 𝕜 (.prodMk .fst (g.comp .snd))).mapIso β
  -- By definition `id × m` in `H` is `(fst, m ∘ snd)`, and the same for `g`. We cannot rewrite `H`
  -- with this equality, because the bundles in it depend on the map.
  have huw : u ≪≫ Q.iso = P.iso ≪≫ w := Iso.ext H
  have hP : P.iso = u ≪≫ Q.iso ≪≫ w.symm := by
    rw [← Iso.trans_assoc, huw, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  rw [mapIso_sliceIso, mapIso_sliceIso, hP]
  exact key

/-- If the gluing maps `m` and `g` are nullhomotopic, for instance if `A` and `B` are contractible,
and two automorphisms `f` and `k`, normalized to be the identity over `X × {s₀}`, clutch isomorphic
bundles over `X × T`, then `f` is homotopic through automorphisms to a conjugate of `k` by an
isomorphism `E ≅ F` over `X`. -/
theorem exists_finiteRankAtlasHomotopic_conj_of_prodClutchingFunctor_obj_iso
    (hm' : m.Nullhomotopic) (hg : g.Nullhomotopic) {E F : FiniteRankAtlas 𝕜 X}
    {f : E.pullback (ContinuousMap.fst : C(X × S, X)) ≅ E.pullback ContinuousMap.fst}
    {k : F.pullback (ContinuousMap.fst : C(X × S, X)) ≅ F.pullback ContinuousMap.fst} {s₀ : S}
    (hf : sliceIso f s₀ = Iso.refl _) (hk : sliceIso k s₀ = Iso.refl _)
    (h : Nonempty ((prodClutchingFunctor 𝕜 sq hm).obj ⟨E, E, f⟩ ≅
      (prodClutchingFunctor 𝕜 sq hm).obj ⟨F, F, k⟩)) :
    ∃ a : E ≅ F, f.FiniteRankAtlasHomotopic ((pullbackFunctor 𝕜 .fst).mapIso a ≪≫ k ≪≫
      ((pullbackFunctor 𝕜 .fst).mapIso a).symm) := by
  obtain ⟨a, b, hab⟩ := exists_finiteRankAtlasHomotopic_of_prodClutchingFunctor_obj_iso hm' hg h
  exact ⟨a, finiteRankAtlasHomotopic_conj_of_sliceIso_eq_refl hf hk hab⟩

/-- The bundle clutched from the identity of the pullback of `E` is the pullback of `E`. -/
theorem nonempty_prodClutchingFunctor_obj_refl_iso (E : FiniteRankAtlas 𝕜 X) :
    Nonempty ((prodClutchingFunctor 𝕜 sq hm).obj ⟨E, E, Iso.refl _⟩ ≅
      E.pullback (ContinuousMap.fst : C(X × T, X))) := by
  -- The pullbacks of `E.pullback fst` along `id × i` and `id × j` are literally the pullbacks of
  -- `E` along `fst` (`pullback_comp`), so both isomorphisms are identities.
  refine nonempty_prodClutchingFunctor_obj_iso_iff.2 ⟨.refl _, .refl _, fun x s v ↦ ?_⟩
  refine pullback_totalSpace_ext E .fst (ConcreteCategory.congr_hom sq.w (x, s)) ?_
  simp only [Iso.refl_hom, fiberMap_id]
  -- Both vectors lift to `v` over `x`. The fibres are those of `E` only by unfolding `pullback`, so
  -- `pullbackLift_mk` is applied by unification.
  exact (E.pullbackLift_mk .fst (x, i (m s)) v).trans (E.pullbackLift_mk .fst (x, j (g s)) v).symm

section BaseChange

variable {X' : Type*} [TopologicalSpace X'] [ParacompactSpace X'] [RegularSpace X']
  {sq' : IsPushout (TopCat.ofHom ((ContinuousMap.id X').prodMap m))
    (TopCat.ofHom ((ContinuousMap.id X').prodMap g))
    (TopCat.ofHom ((ContinuousMap.id X').prodMap i))
    (TopCat.ofHom ((ContinuousMap.id X').prodMap j))}

/-- **Clutching commutes with base change.** For `h : X' → X`, the bundle over `X' × T` clutched
from the pullback of a datum `P` along `h` is the pullback along `h × id` of the bundle clutched
from `P`. -/
theorem nonempty_prodClutchingFunctor_obj_pullback_iso (h : C(X', X))
    (P : ProdClutchingData 𝕜 X S) :
    Nonempty ((prodClutchingFunctor 𝕜 sq' hm).obj ⟨P.fst.pullback h, P.snd.pullback h,
      (pullbackFunctor 𝕜 (h.prodMap (.id S))).mapIso P.iso⟩ ≅
        ((prodClutchingFunctor 𝕜 sq hm).obj P).pullback (h.prodMap (.id T))) := by
  obtain ⟨α, β, H⟩ := nonempty_prodClutchingFunctor_obj_iso_iff (sq := sq) (hm := hm) (P := P)
    |>.1 ⟨.refl _⟩
  -- By definition `fst ∘ (h × id) = h ∘ fst` and `(h × id) ∘ (id × i) = (id × i) ∘ (h × id)`, and
  -- the same for `j`. So by `pullback_comp` the two ways of pulling back are literally equal, here
  -- for `α` and `β` and in the statement for `P.iso`.
  refine nonempty_prodClutchingFunctor_obj_iso_iff.2
    ⟨(pullbackFunctor 𝕜 (h.prodMap (.id A))).mapIso α,
      (pullbackFunctor 𝕜 (h.prodMap (.id B))).mapIso β, fun x s v ↦ ?_⟩
  refine pullback_totalSpace_ext _ _ (ConcreteCategory.congr_hom sq'.w (x, s)) ?_
  simp only [Functor.mapIso_hom, pullbackFunctor_map, fiberMap_pullbackMap]
  -- The fibres of the pullbacks along `h × id` are those of the original bundles by unfolding
  -- `pullback`, so `pullbackLift_mk` is applied by unification.
  refine (pullbackLift_mk _ _ _ _).trans (Eq.trans ?_ (pullbackLift_mk _ _ _ _).symm)
  exact H (h x) s v

end BaseChange

end Functor

end TauCeti.FiniteRankAtlas
