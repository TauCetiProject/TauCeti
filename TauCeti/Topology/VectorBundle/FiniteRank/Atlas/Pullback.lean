/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.BiproductEnd
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Preadditive
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Trivial
public import TauCeti.Topology.VectorBundle.FiniteRank.Pullback

/-!
# Pullback of variable-rank bundle atlases

A continuous map `f : C(X, Y)` pulls a variable-rank atlas `A : FiniteRankAtlas 𝕜 Y` back to
`A.pullback f : FiniteRankAtlas 𝕜 X`. Its rank is `A.rank.comap f`, its fibre at `x` is the fibre of
`A` at `f x`, and on each clopen rank stratum its point-indexed core is the pullback
`TauCeti.FiniteRankBundleCore.pullback` of the corresponding stratum core of `A`, so that the chart
at `x` is the inverse image of the chart at `f x` (`chartBaseSet_pullback`). As for cores, the
charts are indexed by the new base points, so the pulled-back atlas lives in the universe of `X`.
No bounded-rank, finite-cover, compactness or separation hypothesis is needed.

The total space of the pullback carries the reconstructed bundle topology of `A.pullback f`. It is
the topology of a pullback: a map into it is continuous exactly when its base projection and its
image under the canonical lift `pullbackLift` to the total space of `A` are continuous
(`continuous_totalSpace_pullback_iff`, `continuous_mk_pullback_iff`).

Bundle maps pull back fibrewise (`pullbackMap`), giving the additive functor
`pullbackFunctor f : FiniteRankAtlas 𝕜 Y ⥤ FiniteRankAtlas 𝕜 X`. Being additive it preserves the
zero atlas and Whitney sums, which are the biproducts of the atlas category
(`pullbackBiconeIsBilimit`). It is a ring homomorphism on endomorphisms (`pullbackEnd`), and acts
entrywise on the matrix of an endomorphism of a sum of copies of an atlas
(`pullbackMap_endRingEquivMatrix_symm`). Pullback along a
composite is literally the iterated pullback (`pullback_comp`, `pullbackFunctor_comp`), pullback
along the identity is naturally isomorphic to the identity (`pullbackIdIso`,
`pullbackFunctorIdIso`), and trivial atlases pull back to trivial atlases (`pullback_trivial`).
Pullback along the inclusion of a subset is restriction (`restrictFunctor`), which is fully faithful
for the whole space (`fullyFaithfulRestrictFunctorUniv`). The two ways of pulling back along a
commutative square are naturally isomorphic, by the identity on every fibre
(`pullbackFunctorCompIsoOfCommSq`). In particular, restriction is compatible with pullback
along maps of pairs (`restrictFunctorCompPullbackIso`), and along a map with a left inverse, such as
the inclusion of a retract, every atlas is a pullback up to isomorphism
(`essSurj_pullbackFunctor_of_leftInverse`).
These are the bundle-level inputs for the contravariant functoriality of the Grothendieck group of
finite-rank bundles.

A bundle map over `X × T` between pullbacks of bundles over `X` restricts to a bundle map over each
slice `X × {t}` (`sliceHom`), and an isomorphism restricts to an isomorphism (`sliceIso`). Clutching
over `X × T` and homotopies of bundle isomorphisms use this restriction.

## Implementation notes

After unfolding `pullback`, the fibre of `A.pullback f` over `x` is literally that of `A` over
`f x`, and `pullbackMap` and `sliceHom` do not change the fibre maps. In particular the fibre of
`E.pullback .fst` over `(x, t)` is that of `E` over `x`. This is why the lemmas that say how
`pullbackMap`, `sliceHom` and `sliceIso` act on identities, composites, inverses, sums and scalar
multiples hold by `rfl`.
-/

public section

open Bundle CategoryTheory

namespace TauCeti.FiniteRankAtlas

universe u v w z

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]
  {X : Type u} {Y : Type w} {Z : Type z}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Pull back a variable-rank atlas along a continuous map. The rank is composed with the map, and
on the rank-`n` stratum the point-indexed core is the pullback of the rank-`n` stratum core of `A`
along the restriction of `f`, so that the chart at `x` is the inverse image of the chart at
`f x`. -/
-- Expose the rank so that `(A.pullback f).Fiber x` reduces to `A.Fiber (f x)`.
@[expose]
def pullback (A : FiniteRankAtlas 𝕜 Y) (f : C(X, Y)) : FiniteRankAtlas 𝕜 X where
  rank := A.rank.comap f
  charts n := ((A.stratumCore n).pullback (f.restrictPreimage {y | A.rank y = n})).core
  indexAt_eq _ _ := rfl

variable (A : FiniteRankAtlas 𝕜 Y) (f : C(X, Y))

/-- The rank of a pulled-back atlas is the composite of the rank with the map. -/
@[simp] theorem rank_pullback : (A.pullback f).rank = A.rank.comap f := (rfl)

/-- The rank-`n` stratum core of a pulled-back atlas is the pullback of the rank-`n` stratum core
along the restriction of the map to the rank-`n` strata. -/
theorem stratumCore_pullback (n : ℕ) :
    (A.pullback f).stratumCore n =
      (A.stratumCore n).pullback (f.restrictPreimage {y | A.rank y = n}) := (rfl)

/-- The preferred chart of a pulled-back atlas at `x` is the inverse image of the preferred chart of
the original atlas at `f x`. -/
@[simp] theorem chartBaseSet_pullback (x : X) :
    (A.pullback f).chartBaseSet x = f ⁻¹' A.chartBaseSet (f x) := by
  ext z
  simp only [Set.mem_preimage, mem_chartBaseSet_iff]
  -- The rank-stratum chart of the pulled-back core at `x` is by definition the preimage of the
  -- rank-stratum chart at `f x`.
  rfl

/-- The canonical map from the total space of the pullback to the total space of `A`. It covers `f`
on the base and is the identity on fibres. -/
def pullbackLift (p : TotalSpace Unit (A.pullback f).Fiber) : TotalSpace Unit A.Fiber :=
  ⟨f p.proj, p.snd⟩

@[simp] theorem pullbackLift_mk (x : X) (v : (A.pullback f).Fiber x) :
    A.pullbackLift f ⟨x, v⟩ = ⟨f x, v⟩ := (rfl)

@[simp] theorem proj_pullbackLift (p : TotalSpace Unit (A.pullback f).Fiber) :
    (A.pullbackLift f p).proj = f p.proj := (rfl)

section Continuity

variable {W : Type*} [TopologicalSpace W]

/-- A map `w ↦ ⟨b w, s w⟩` into the total space of a pulled-back atlas over a continuous base map
`b` is continuous exactly when the corresponding map `w ↦ ⟨f (b w), s w⟩` into the total space of
the original atlas is continuous. -/
theorem continuous_mk_pullback_iff {b : W → X} (hb : Continuous b)
    (s : ∀ w, (A.pullback f).Fiber (b w)) :
    Continuous (fun w => (⟨b w, s w⟩ : TotalSpace Unit (A.pullback f).Fiber)) ↔
      Continuous (fun w => (⟨f (b w), s w⟩ : TotalSpace Unit A.Fiber)) := by
  refine ((A.pullback f).continuous_mk_iff_rankStrata hb s).trans
    (Iff.trans (forall_congr' fun n => ?_)
      (A.continuous_mk_iff_rankStrata (b := fun w => f (b w)) (f.continuous.comp hb) s).symm)
  -- On each stratum this is the pullback criterion for the stratum core, whose base projection is
  -- continuous because `b` is.
  refine ((A.stratumCore n).continuous_core_pullback_iff _).trans
    ((and_iff_right ((hb.comp continuous_subtypeVal).subtype_mk _)).trans ?_)
  exact Iff.of_eq <| congrArg Continuous <|
    funext fun _ => FiniteRankBundleCore.pullbackLift_mk _ _ _ _

/-- The canonical lift from the total space of the pullback to the total space of `A` is
continuous. -/
@[fun_prop] theorem continuous_pullbackLift : Continuous (A.pullbackLift f) :=
  (A.continuous_mk_pullback_iff f (A.pullback f).continuous_proj
    (fun p : TotalSpace Unit (A.pullback f).Fiber => p.snd)).1 continuous_id

/-- The total space of a pulled-back atlas carries the pullback topology: a map into it is
continuous exactly when its base projection and its composite with `pullbackLift` are
continuous. -/
theorem continuous_totalSpace_pullback_iff {q : W → TotalSpace Unit (A.pullback f).Fiber} :
    Continuous q ↔
      Continuous (fun w => (q w).proj) ∧ Continuous (fun w => A.pullbackLift f (q w)) := by
  refine ⟨fun hq => ⟨(A.pullback f).continuous_proj.comp hq,
    (A.continuous_pullbackLift f).comp hq⟩, fun ⟨hp, hl⟩ => ?_⟩
  exact (A.continuous_mk_pullback_iff f hp (fun w => (q w).snd)).2 hl

end Continuity

/-- A point of the total space of a pulled-back atlas is determined by its base point and its image
under the canonical lift to the total space of the original atlas. -/
theorem pullback_totalSpace_ext {p q : TotalSpace Unit (A.pullback f).Fiber}
    (hproj : p.proj = q.proj) (hlift : A.pullbackLift f p = A.pullbackLift f q) : p = q := by
  rcases p with ⟨x, v⟩
  rcases q with ⟨x', v'⟩
  obtain rfl : x = x' := hproj
  rw [pullbackLift_mk, pullbackLift_mk] at hlift
  obtain rfl : v = v' := (TotalSpace.mk_inj (E := A.Fiber) (b := f x)).1 hlift
  rfl

variable {A} in
/-- Pull back a bundle map of atlases fibrewise along a continuous map. -/
def pullbackMap {D : FiniteRankAtlas 𝕜 Y} (g : A ⟶ D) : A.pullback f ⟶ D.pullback f where
  fiberMap x := g.fiberMap (f x)
  continuous_totalSpaceMap :=
    (D.continuous_totalSpace_pullback_iff f).2 ⟨(A.pullback f).continuous_proj,
      g.continuous_totalSpaceMap.comp (A.continuous_pullbackLift f)⟩

section PullbackMap

variable {A} {D C : FiniteRankAtlas 𝕜 Y}

/-- The pulled-back bundle map acts on the fibre at `x` as the original map on the fibre at
`f x`. -/
@[simp] theorem fiberMap_pullbackMap (g : A ⟶ D) (x : X) :
    (pullbackMap f g).fiberMap x = g.fiberMap (f x) := (rfl)

/-- Bundle maps with the same pullback along `f` agree on the fibres over the image of `f`. -/
theorem fiberMap_eq_of_pullbackMap_eq {g₁ g₂ : A ⟶ D} (h : pullbackMap f g₁ = pullbackMap f g₂)
    (x : X) : g₁.fiberMap (f x) = g₂.fiberMap (f x) := by
  rw [← fiberMap_pullbackMap, h, fiberMap_pullbackMap]

/-- The pulled-back bundle map acts on the fibre at `x` as the continuous linear fibre map of the
original map at `f x`. -/
@[simp] theorem fiberCLM_pullbackMap (g : A ⟶ D) (x : X) :
    (pullbackMap f g).fiberCLM x = g.fiberCLM (f x) :=
  ContinuousLinearMap.ext fun v ↦
    ((pullbackMap f g).fiberCLM_apply x v).trans (g.fiberCLM_apply (f x) v).symm

/-- The canonical lifts intertwine a pulled-back bundle map with the original one. -/
@[simp] theorem pullbackLift_totalSpaceMap (g : A ⟶ D)
    (p : TotalSpace Unit (A.pullback f).Fiber) :
    D.pullbackLift f ((pullbackMap f g).totalSpaceMap p) =
      g.totalSpaceMap (A.pullbackLift f p) := by
  rcases p with ⟨x, v⟩
  simp only [Hom.totalSpaceMap_mk, pullbackLift_mk]
  exact (g.totalSpaceMap_mk (f x) v).symm

@[simp] theorem pullbackMap_id : pullbackMap f (𝟙 A) = 𝟙 (A.pullback f) := (rfl)

@[simp] theorem pullbackMap_comp (g : A ⟶ D) (h : D ⟶ C) :
    pullbackMap f (g ≫ h) = pullbackMap f g ≫ pullbackMap f h := (rfl)

@[simp] theorem pullbackMap_zero : pullbackMap f (0 : A ⟶ D) = 0 := (rfl)

@[simp] theorem pullbackMap_add (g h : A ⟶ D) :
    pullbackMap f (g + h) = pullbackMap f g + pullbackMap f h := (rfl)

@[simp] theorem pullbackMap_neg (g : A ⟶ D) : pullbackMap f (-g) = -pullbackMap f g := (rfl)

@[simp] theorem pullbackMap_sub (g h : A ⟶ D) :
    pullbackMap f (g - h) = pullbackMap f g - pullbackMap f h := (rfl)

@[simp] theorem pullbackMap_smul (c : C(Y, 𝕜)) (g : A ⟶ D) :
    pullbackMap f (c • g) = c.comp f • pullbackMap f g := (rfl)

end PullbackMap

variable (𝕜) in
/-- Pullback of variable-rank atlases and their bundle maps along a continuous map. -/
-- Expose the object and morphism assignments for the generated projection lemmas.
@[expose, simps]
def pullbackFunctor : FiniteRankAtlas 𝕜 Y ⥤ FiniteRankAtlas 𝕜 X where
  obj A := A.pullback f
  map g := pullbackMap f g

/-- Pullback is additive; in particular it preserves the zero atlas and Whitney sums. -/
instance : (pullbackFunctor 𝕜 f).Additive where
  map_add := pullbackMap_add f _ _

/-- Pullback along a continuous map as a ring homomorphism from the endomorphisms of `A` to those of
`A.pullback f`. -/
def pullbackEnd : End A →+* End (A.pullback f) :=
  -- By definition `A.pullback f` is the image of `A` under the functor.
  (pullbackFunctor 𝕜 f).mapEndRingHom A

variable {A} in
@[simp] theorem asHom_pullbackEnd (g : End A) : (pullbackEnd A f g).asHom = pullbackMap f g.asHom :=
  (pullbackFunctor 𝕜 f).mapEndRingHom_apply_asHom A g

/-- The pullback of a bicone of bundles along a continuous map, with the pulled-back projections and
inclusions. It is the image of the bicone under `pullbackFunctor`. -/
-- Reducible, so that its point is seen to be a pullback in the types of bundle maps.
@[simps]
abbrev pullbackBicone {J : Type*} {F : J → FiniteRankAtlas 𝕜 Y} (b : Limits.Bicone F) :
    Limits.Bicone fun j ↦ (F j).pullback f where
  pt := b.pt.pullback f
  «π» j := pullbackMap f (b.«π» j)
  ι j := pullbackMap f (b.ι j)
  ι_π := ((pullbackFunctor 𝕜 f).mapBicone b).ι_π

/-- The pullback of a biproduct of finitely many bundles is the biproduct of their pullbacks. -/
noncomputable def pullbackBiconeIsBilimit {J : Type} [Finite J] {F : J → FiniteRankAtlas 𝕜 Y}
    {b : Limits.Bicone F} (hb : b.IsBilimit) : (pullbackBicone f b).IsBilimit :=
  -- By definition `pullbackBicone f b` is the image of `b` under the functor.
  Limits.isBilimitOfPreserves (pullbackFunctor 𝕜 f) hb

/-- Pullback of endomorphisms of a sum of copies of `A` pulls back the entries of their matrices. -/
theorem pullbackMap_endRingEquivMatrix_symm {J : Type} [Fintype J] {b : Limits.Bicone fun _ : J ↦ A}
    (hb : b.IsBilimit) (M : Matrix J J (End A)) :
    pullbackMap f (hb.endRingEquivMatrix.symm M).asHom =
      ((pullbackBiconeIsBilimit f hb).endRingEquivMatrix.symm (M.map (pullbackEnd A f))).asHom := by
  rw [← asHom_pullbackEnd]
  refine congrArg End.asHom ((RingEquiv.eq_symm_apply _).2 ?_)
  -- By definition `pullbackEnd` and `pullbackBicone` are given by the functor.
  refine (Limits.Bicone.IsBilimit.endRingEquivMatrix_mapEndRingHom (pullbackFunctor 𝕜 f) hb
    (pullbackBiconeIsBilimit f hb) _).trans ?_
  rw [RingEquiv.apply_symm_apply]
  rfl

/-- Evaluating a pulled-back atlas at `x` is evaluating the original atlas at `f x`. -/
theorem pullbackFunctor_comp_fiberFunctor (x : X) :
    pullbackFunctor 𝕜 f ⋙ fiberFunctor x = fiberFunctor (f x) := (rfl)

/-- Pulling back a trivial atlas gives the trivial atlas of the pulled-back rank. -/
@[simp] theorem pullback_trivial (r : LocallyConstant Y ℕ) :
    (trivial 𝕜 Y r).pullback f = trivial 𝕜 X (r.comap f) := (rfl)

/-- Pulling back a bundle morphism between trivial atlases of constant ranks composes its operator
family with the map. -/
@[simp] theorem trivialConstHomAddEquiv_pullbackMap {m n : ℕ}
    (g : trivial 𝕜 Y (.const Y m) ⟶ trivial 𝕜 Y (.const Y n)) :
    trivialConstHomAddEquiv m n (pullbackMap f g) = (trivialConstHomAddEquiv m n g).comp f :=
  ContinuousMap.ext fun x ↦ (trivialConstHomAddEquiv_apply (X := X) _ x).trans <|
    (fiberCLM_pullbackMap f g x).trans (trivialConstHomAddEquiv_apply g (f x)).symm

/-- Pullback along a composite is the iterated pullback, with literally the same coordinate
data. -/
@[simp] theorem pullback_comp (g : C(Y, Z)) (B : FiniteRankAtlas 𝕜 Z) :
    (B.pullback g).pullback f = B.pullback (g.comp f) := (rfl)

/-- Pulling a bundle map back along `g` and then along `f` is pulling it back along `g.comp f`. -/
@[simp] theorem pullbackMap_pullbackMap (g : C(Y, Z)) {B B' : FiniteRankAtlas 𝕜 Z} (h : B ⟶ B') :
    pullbackMap f (pullbackMap g h) = pullbackMap (g.comp f) h := (rfl)

/-- The canonical lift of a composite pullback factors through the two individual lifts. -/
theorem pullbackLift_comp (g : C(Y, Z)) (B : FiniteRankAtlas 𝕜 Z)
    (p : TotalSpace Unit (B.pullback (g.comp f)).Fiber) :
    B.pullbackLift (g.comp f) p = B.pullbackLift g ((B.pullback g).pullbackLift f p) := (rfl)

/-- Pullback along a composite is the composite of the pullback functors. -/
theorem pullbackFunctor_comp (g : C(Y, Z)) :
    pullbackFunctor 𝕜 g ⋙ pullbackFunctor 𝕜 f = pullbackFunctor 𝕜 (g.comp f) := (rfl)

/-- Pullback along the identity is isomorphic to the original atlas, by the identity on every
fibre. -/
def pullbackIdIso : A.pullback (ContinuousMap.id Y) ≅ A :=
  isoMk (fun _ => LinearEquiv.refl 𝕜 _) (A.continuous_pullbackLift _)
    ((A.continuous_totalSpace_pullback_iff _).2 ⟨A.continuous_proj, continuous_id⟩)

@[simp] theorem fiberMap_pullbackIdIso_hom (y : Y) :
    (pullbackIdIso A).hom.fiberMap y = LinearMap.id := by
  unfold pullbackIdIso
  exact fiberMap_isoMk_hom _ _ _ y

@[simp] theorem fiberMap_pullbackIdIso_inv (y : Y) :
    (pullbackIdIso A).inv.fiberMap y = LinearMap.id := by
  unfold pullbackIdIso
  exact fiberMap_isoMk_inv _ _ _ y

/-- Regarding a morphism between pullbacks along the identity as a morphism between the original
atlases does not change its fibre maps. -/
theorem fiberMap_pullbackIdIso_inv_comp_comp_hom {A D : FiniteRankAtlas 𝕜 Y}
    (g : A.pullback (.id Y) ⟶ D.pullback (.id Y)) (y : Y) :
    ((pullbackIdIso A).inv ≫ g ≫ (pullbackIdIso D).hom).fiberMap y = g.fiberMap y := by
  rw [fiberMap_comp, fiberMap_comp, fiberMap_pullbackIdIso_inv, fiberMap_pullbackIdIso_hom]
  -- The fibres of a pullback along the identity are literally those of the original atlas, so the
  -- identity laws are applied by unification.
  exact (LinearMap.comp_id _).trans (LinearMap.id_comp _)

variable (𝕜 Y) in
/-- Pullback along the identity is naturally isomorphic to the identity functor. -/
def pullbackFunctorIdIso : pullbackFunctor 𝕜 (ContinuousMap.id Y) ≅ 𝟭 (FiniteRankAtlas 𝕜 Y) :=
  NatIso.ofComponents pullbackIdIso fun g => hom_ext fun y => by
    rw [fiberMap_comp, fiberMap_comp, fiberMap_pullbackIdIso_hom, fiberMap_pullbackIdIso_hom]
    simp only [pullbackFunctor_map, fiberMap_pullbackMap, ContinuousMap.id_apply, Functor.id_map]
    exact (LinearMap.id_comp _).trans (LinearMap.comp_id _).symm

@[simp] theorem pullbackFunctorIdIso_hom_app :
    (pullbackFunctorIdIso 𝕜 Y).hom.app A = (pullbackIdIso A).hom := (rfl)

@[simp] theorem pullbackFunctorIdIso_inv_app :
    (pullbackFunctorIdIso 𝕜 Y).inv.app A = (pullbackIdIso A).inv := (rfl)

section CommSq

variable {S : Type*} {T : Type*} [TopologicalSpace S] [TopologicalSpace T] {m : C(S, X)}
  {g : C(S, Y)} {i : C(X, T)} {j : C(Y, T)}

variable (𝕜) in
/-- The two ways of pulling bundles back along a commutative square are naturally isomorphic, by the
identity on every fibre. -/
def pullbackFunctorCompIsoOfCommSq (h : i.comp m = j.comp g) :
    pullbackFunctor 𝕜 i ⋙ pullbackFunctor 𝕜 m ≅ pullbackFunctor 𝕜 j ⋙ pullbackFunctor 𝕜 g :=
  eqToIso <| (pullbackFunctor_comp m i).trans <|
    (congrArg (pullbackFunctor 𝕜) h).trans (pullbackFunctor_comp g j).symm

/-- The components of `pullbackFunctorCompIsoOfCommSq` are the identifications of pullbacks along
equal maps. -/
-- This is not a `simp` lemma, so that `simp` can use the fibrewise rules below.
theorem pullbackFunctorCompIsoOfCommSq_hom_app (h : i.comp m = j.comp g)
    (D : FiniteRankAtlas 𝕜 T) :
    (pullbackFunctorCompIsoOfCommSq 𝕜 h).hom.app D = eqToHom ((pullback_comp m i D).trans <|
      (congrArg D.pullback h).trans (pullback_comp g j D).symm) := by
  unfold pullbackFunctorCompIsoOfCommSq
  rw [eqToIso.hom]
  exact eqToHom_app _ D

/-- The components of the inverse of `pullbackFunctorCompIsoOfCommSq` are the identifications of
pullbacks along equal maps. -/
theorem pullbackFunctorCompIsoOfCommSq_inv_app (h : i.comp m = j.comp g)
    (D : FiniteRankAtlas 𝕜 T) :
    (pullbackFunctorCompIsoOfCommSq 𝕜 h).inv.app D = eqToHom ((pullback_comp g j D).trans <|
      (congrArg D.pullback h.symm).trans (pullback_comp m i D).symm) := by
  unfold pullbackFunctorCompIsoOfCommSq
  rw [eqToIso.inv]
  exact eqToHom_app _ D

/-- A vector of the pullback of a bundle along the first way round a commutative square is the same
vector of the bundle as its image under `pullbackFunctorCompIsoOfCommSq`. -/
-- The two pullbacks are written in their `simp` normal form, so that `simp` can use the lemma.
@[simp] theorem mk_fiberMap_pullbackFunctorCompIsoOfCommSq_hom_app (h : i.comp m = j.comp g)
    (D : FiniteRankAtlas 𝕜 T) (s : S) (v : D.Fiber (i (m s))) :
    (⟨j (g s), Hom.fiberMap (A := (pullbackFunctor 𝕜 m).obj ((pullbackFunctor 𝕜 i).obj D))
      (D := (pullbackFunctor 𝕜 g).obj ((pullbackFunctor 𝕜 j).obj D))
      ((pullbackFunctorCompIsoOfCommSq 𝕜 h).hom.app D) s v⟩ : TotalSpace Unit D.Fiber) =
        ⟨i (m s), v⟩ := by
  have key {f f' : C(S, T)} (hf : f = f') (v : D.Fiber (f s)) :
      (⟨f' s, (eqToHom (congrArg D.pullback hf)).fiberMap s v⟩ : TotalSpace Unit D.Fiber) =
        ⟨f s, v⟩ := by
    subst hf
    rw [eqToHom_refl, fiberMap_id]
    exact congrArg (TotalSpace.mk (f s)) (LinearMap.id_apply v)
  rw [pullbackFunctorCompIsoOfCommSq_hom_app]
  exact key h v

/-- A vector of the pullback of a bundle along the second way round a commutative square is the same
vector of the bundle as its image under the inverse of `pullbackFunctorCompIsoOfCommSq`. -/
@[simp] theorem mk_fiberMap_pullbackFunctorCompIsoOfCommSq_inv_app (h : i.comp m = j.comp g)
    (D : FiniteRankAtlas 𝕜 T) (s : S) (v : D.Fiber (j (g s))) :
    (⟨i (m s), Hom.fiberMap (A := (pullbackFunctor 𝕜 g).obj ((pullbackFunctor 𝕜 j).obj D))
      (D := (pullbackFunctor 𝕜 m).obj ((pullbackFunctor 𝕜 i).obj D))
      ((pullbackFunctorCompIsoOfCommSq 𝕜 h).inv.app D) s v⟩ : TotalSpace Unit D.Fiber) =
        ⟨j (g s), v⟩ :=
  (mk_fiberMap_pullbackFunctorCompIsoOfCommSq_hom_app h D s _).symm.trans <|
    congrArg (TotalSpace.mk (F := Unit) (E := D.Fiber) (j (g s)))
      (((pullbackFunctorCompIsoOfCommSq 𝕜 h).app D).finiteRankAtlas_fiberMap_inv_hom_id_apply s v)

/-- Let `G` be a bundle over the corner of a commutative square, and let `α` and `β` be bundle maps
from `E` and `F` to its pullbacks to the two sides. Then `α` and `β` are compatible with a bundle
map `φ` between the pullbacks of `E` and `F` exactly when `α` sends each vector of `E` to the same
vector of `G` as `β` sends its image under `φ`. -/
theorem pullbackMap_comp_hom_app_eq_iff (h : i.comp m = j.comp g) {E : FiniteRankAtlas 𝕜 X}
    {F : FiniteRankAtlas 𝕜 Y} {G : FiniteRankAtlas 𝕜 T} {φ : E.pullback m ⟶ F.pullback g}
    {α : E ⟶ G.pullback i} {β : F ⟶ G.pullback j} :
    pullbackMap m α ≫ (pullbackFunctorCompIsoOfCommSq 𝕜 h).hom.app G = φ ≫ pullbackMap g β ↔
      ∀ (s : S) (v : E.Fiber (m s)), (⟨i (m s), α.fiberMap (m s) v⟩ : TotalSpace Unit G.Fiber) =
        ⟨j (g s), β.fiberMap (g s) (φ.fiberMap s v)⟩ := by
  -- The objects in the equation are values of composite functors, which agree with iterated
  -- pullbacks only by definition, so `fiberMap_comp` is applied by unification, not by `rw`.
  have hl (s : S) (v : E.Fiber (m s)) :=
    (LinearMap.congr_fun (fiberMap_comp (pullbackMap m α)
      ((pullbackFunctorCompIsoOfCommSq 𝕜 h).hom.app G) s) v).trans <|
        congrArg (((pullbackFunctorCompIsoOfCommSq 𝕜 h).hom.app G).fiberMap s) <|
          LinearMap.congr_fun (fiberMap_pullbackMap m α s) v
  have hr (s : S) (v : E.Fiber (m s)) :=
    (LinearMap.congr_fun (fiberMap_comp φ (pullbackMap g β) s) v).trans <|
      LinearMap.congr_fun (fiberMap_pullbackMap g β s) (φ.fiberMap s v)
  have hG (s : S) (v : E.Fiber (m s)) :=
    mk_fiberMap_pullbackFunctorCompIsoOfCommSq_hom_app h G s (α.fiberMap (m s) v)
  refine ⟨fun H s v ↦ (hG s v).symm.trans <| congrArg (TotalSpace.mk (j (g s))) <|
    (hl s v).symm.trans <| (LinearMap.congr_fun (congrArg (Hom.fiberMap · s) H) v).trans (hr s v),
    fun H ↦ hom_ext fun s ↦ LinearMap.ext fun v ↦ (hl s v).trans <| Eq.trans ?_ (hr s v).symm⟩
  exact (TotalSpace.mk_inj (E := G.Fiber)).1 ((hG s v).trans (H s v))

end CommSq

section Section

variable {i : C(X, Y)} {r : C(Y, X)}

variable (𝕜) in
/-- If `r` is a left inverse of `i`, for instance a retraction onto a subspace with inclusion `i`,
then pulling back along `r` and then along `i` is naturally isomorphic to the identity. -/
def pullbackFunctorCompIsoOfLeftInverse (h : r.comp i = .id X) :
    pullbackFunctor 𝕜 r ⋙ pullbackFunctor 𝕜 i ≅ 𝟭 (FiniteRankAtlas 𝕜 X) :=
  eqToIso ((pullbackFunctor_comp i r).trans (congrArg (pullbackFunctor 𝕜) h)) ≪≫
    pullbackFunctorIdIso 𝕜 X

@[simp] theorem pullbackFunctorCompIsoOfLeftInverse_hom_app (h : r.comp i = .id X)
    (A : FiniteRankAtlas 𝕜 X) :
    (pullbackFunctorCompIsoOfLeftInverse 𝕜 h).hom.app A =
      eqToHom ((pullback_comp i r A).trans (congrArg A.pullback h)) ≫ (pullbackIdIso A).hom :=
  congrArg (· ≫ (pullbackIdIso A).hom) <|
    eqToHom_app ((pullbackFunctor_comp i r).trans (congrArg (pullbackFunctor 𝕜) h)) A

@[simp] theorem pullbackFunctorCompIsoOfLeftInverse_inv_app (h : r.comp i = .id X)
    (A : FiniteRankAtlas 𝕜 X) :
    (pullbackFunctorCompIsoOfLeftInverse 𝕜 h).inv.app A = (pullbackIdIso A).inv ≫
      eqToHom ((pullback_comp i r A).trans (congrArg A.pullback h)).symm :=
  congrArg ((pullbackIdIso A).inv ≫ ·) <|
    eqToHom_app ((pullbackFunctor_comp i r).trans (congrArg (pullbackFunctor 𝕜) h)).symm A

/-- If `i` has a continuous left inverse, then every atlas over its source is isomorphic to a
pullback along `i`. -/
theorem essSurj_pullbackFunctor_of_leftInverse (h : r.comp i = .id X) :
    (pullbackFunctor 𝕜 i).EssSurj where
  mem_essImage A := ⟨A.pullback r, ⟨(pullbackFunctorCompIsoOfLeftInverse 𝕜 h).app A⟩⟩

end Section

section Slice

variable {T : Type*} [TopologicalSpace T] {E F G : FiniteRankAtlas 𝕜 X}

/-- The restriction to `X × {t}` of bundle maps over `X × T` between atlases pulled back from
`X`, as an additive map. -/
def sliceHom (t : T) :
    (E.pullback (ContinuousMap.fst : C(X × T, X)) ⟶ F.pullback .fst) →+ (E ⟶ F) :=
  AddMonoidHom.mk' (fun g ↦
    { fiberMap x := g.fiberMap (x, t)
      continuous_totalSpaceMap := (F.continuous_pullbackLift _).comp <|
        g.continuous_totalSpaceMap.comp <| (E.continuous_mk_pullback_iff .fst
          (b := fun p : TotalSpace Unit E.Fiber ↦ (p.proj, t)) (by fun_prop) fun p ↦ p.snd).2
            continuous_id }) fun g h ↦ hom_ext fun x ↦ fiberMap_add g h (x, t)

@[simp] theorem fiberMap_sliceHom (t : T)
    (g : E.pullback (ContinuousMap.fst : C(X × T, X)) ⟶ F.pullback .fst) (x : X) :
    (sliceHom t g).fiberMap x = g.fiberMap (x, t) := (rfl)

/-- A bundle map pulled back from `X` restricts to itself on every slice. -/
@[simp] theorem sliceHom_pullbackMap (t : T) (g : E ⟶ F) :
    sliceHom t (pullbackMap .fst g) = g := (rfl)

/-- The restriction of the identity to a slice is the identity. -/
@[simp] theorem sliceHom_id (E : FiniteRankAtlas 𝕜 X) (t : T) :
    sliceHom t (𝟙 (E.pullback (ContinuousMap.fst : C(X × T, X)))) = 𝟙 E := (rfl)

/-- Restriction to a slice commutes with composition. -/
@[simp] theorem sliceHom_comp (t : T)
    (g : E.pullback (ContinuousMap.fst : C(X × T, X)) ⟶ F.pullback .fst)
    (h : F.pullback (ContinuousMap.fst : C(X × T, X)) ⟶ G.pullback .fst) :
    sliceHom t (g ≫ h) = sliceHom t g ≫ sliceHom t h := (rfl)

/-- Restriction to a slice restricts the scalar function as well. -/
@[simp] theorem sliceHom_smul (t : T) (c : C(X × T, 𝕜))
    (g : E.pullback (ContinuousMap.fst : C(X × T, X)) ⟶ F.pullback .fst) :
    sliceHom t (c • g) = c.comp ((ContinuousMap.id X).prodMk (.const X t)) • sliceHom t g := (rfl)

/-- The pullback along `b : Z → X` of the restriction of `g` to the slice at `t` is the pullback of
`g` along `z ↦ (b z, t)`. -/
@[simp] theorem pullbackMap_sliceHom (t : T) (b : C(Z, X))
    (g : E.pullback (ContinuousMap.fst : C(X × T, X)) ⟶ F.pullback .fst) :
    pullbackMap b (sliceHom t g) = pullbackMap (b.prodMk (.const Z t)) g := (rfl)

/-- The restriction to the slice `X × {t}` of an isomorphism over `X × T` between the pullbacks of
two bundles over `X`, as an isomorphism of the two bundles. -/
def sliceIso (φ : E.pullback (ContinuousMap.fst : C(X × T, X)) ≅ F.pullback ContinuousMap.fst)
    (t : T) : E ≅ F where
  hom := sliceHom t φ.hom
  inv := sliceHom t φ.inv
  hom_inv_id := by rw [← sliceHom_comp, φ.hom_inv_id, sliceHom_id]
  inv_hom_id := by rw [← sliceHom_comp, φ.inv_hom_id, sliceHom_id]

@[simp] theorem sliceIso_hom
    (φ : E.pullback (ContinuousMap.fst : C(X × T, X)) ≅ F.pullback ContinuousMap.fst) (t : T) :
    (sliceIso φ t).hom = sliceHom t φ.hom := (rfl)

@[simp] theorem sliceIso_inv
    (φ : E.pullback (ContinuousMap.fst : C(X × T, X)) ≅ F.pullback ContinuousMap.fst) (t : T) :
    (sliceIso φ t).inv = sliceHom t φ.inv := (rfl)

/-- Restriction to a slice commutes with taking inverses. -/
@[simp] theorem sliceIso_symm
    (φ : E.pullback (ContinuousMap.fst : C(X × T, X)) ≅ F.pullback ContinuousMap.fst) (t : T) :
    sliceIso φ.symm t = (sliceIso φ t).symm := (rfl)

/-- The restriction of the identity to a slice is the identity. -/
@[simp] theorem sliceIso_refl (E : FiniteRankAtlas 𝕜 X) (t : T) :
    sliceIso (Iso.refl (E.pullback (ContinuousMap.fst : C(X × T, X)))) t = Iso.refl E :=
  Iso.ext (sliceHom_id E t)

/-- Restriction to a slice commutes with composition. -/
@[simp] theorem sliceIso_trans
    (φ : E.pullback (ContinuousMap.fst : C(X × T, X)) ≅ F.pullback ContinuousMap.fst)
    (ψ : F.pullback (ContinuousMap.fst : C(X × T, X)) ≅ G.pullback ContinuousMap.fst) (t : T) :
    sliceIso (φ ≪≫ ψ) t = sliceIso φ t ≪≫ sliceIso ψ t :=
  Iso.ext (sliceHom_comp t φ.hom ψ.hom)

/-- The restriction to a slice of an isomorphism pulled back from `X` is that isomorphism. -/
@[simp] theorem sliceIso_mapIso (e : E ≅ F) (t : T) :
    sliceIso ((pullbackFunctor 𝕜 (ContinuousMap.fst : C(X × T, X))).mapIso e) t = e :=
  -- `mapIso e` is an isomorphism of `E.pullback fst` and `F.pullback fst` only by unfolding
  -- `pullbackFunctor`, so the lemma is applied by unification.
  Iso.ext (sliceHom_pullbackMap t e.hom)

/-- The pullback along `b : Z → X` of the restriction of `φ` to the slice at `t` is the pullback of
`φ` along `z ↦ (b z, t)`. -/
theorem mapIso_sliceIso
    (φ : E.pullback (ContinuousMap.fst : C(X × T, X)) ≅ F.pullback ContinuousMap.fst)
    (t : T) (b : C(Z, X)) : (pullbackFunctor 𝕜 b).mapIso (sliceIso φ t) =
      (pullbackFunctor 𝕜 (b.prodMk (.const Z t))).mapIso φ :=
  -- As in `sliceIso_mapIso`, the lemma is applied by unification.
  Iso.ext (pullbackMap_sliceHom t b φ.hom)

end Slice

section Restrict

variable (𝕜 X) in
/-- The restriction of bundle atlases over `X` to a subset `S`, the pullback along the inclusion
`S → X`. -/
abbrev restrictFunctor (S : Set X) : FiniteRankAtlas 𝕜 X ⥤ FiniteRankAtlas 𝕜 S :=
  pullbackFunctor 𝕜 (ContinuousMap.subtypeVal S)

variable (𝕜) in
/-- For a map of pairs `f : (X, S) → (Y, T)`, restricting to `T` and pulling back along `f|_S` is
pulling back along `f` and restricting to `S`: both are pullback along `S → Y`. -/
def restrictFunctorCompPullbackIso (f : C(X, Y)) {S : Set X} {T : Set Y} (hf : Set.MapsTo f S T) :
    restrictFunctor 𝕜 Y T ⋙ pullbackFunctor 𝕜 ⟨hf.restrict f S T, f.continuous.restrict hf⟩ ≅
      pullbackFunctor 𝕜 f ⋙ restrictFunctor 𝕜 X S :=
  pullbackFunctorCompIsoOfCommSq 𝕜 rfl

@[simp] theorem restrictFunctorCompPullbackIso_hom_app (f : C(X, Y)) {S : Set X} {T : Set Y}
    (hf : Set.MapsTo f S T) (A : FiniteRankAtlas 𝕜 Y) :
    (restrictFunctorCompPullbackIso 𝕜 f hf).hom.app A =
      𝟙 (A.pullback (f.comp (.subtypeVal S))) :=
  (pullbackFunctorCompIsoOfCommSq_hom_app rfl A).trans (eqToHom_refl _ _)

@[simp] theorem restrictFunctorCompPullbackIso_inv_app (f : C(X, Y)) {S : Set X} {T : Set Y}
    (hf : Set.MapsTo f S T) (A : FiniteRankAtlas 𝕜 Y) :
    (restrictFunctorCompPullbackIso 𝕜 f hf).inv.app A =
      𝟙 (A.pullback (f.comp (.subtypeVal S))) :=
  (pullbackFunctorCompIsoOfCommSq_inv_app rfl A).trans (eqToHom_refl _ _)

/-- If an isomorphism `σ` over a subset agrees at a point with an isomorphism `γ` over the whole
space, then `σ ∘ γ⁻¹` is the identity at this point. -/
theorem fiberMap_mapIso_symm_trans_eq_id {P : Set X} {A D : FiniteRankAtlas 𝕜 X} (γ : A ≅ D)
    (σ : (restrictFunctor 𝕜 X P).obj A ≅ (restrictFunctor 𝕜 X P).obj D) (p : P)
    (h : σ.hom.fiberMap p = γ.hom.fiberMap p) :
    (((restrictFunctor 𝕜 X P).mapIso γ).symm ≪≫ σ).hom.fiberMap p = LinearMap.id :=
  -- The fibres of the restrictions over `p` are literally those of `A` and `D`.
  (fiberMap_comp _ σ.hom p).trans <|
    (congrArg₂ (· ∘ₗ ·) h (fiberMap_pullbackMap (.subtypeVal P) γ.inv p)).trans
      (γ.finiteRankAtlas_fiberMap_inv_hom_id p)

variable (𝕜 X) in
/-- Restriction to all of `X` is fully faithful: a bundle morphism over `Set.univ` is the
restriction of its pullback along the homeomorphism `X ≃ₜ Set.univ`, which has the same fibre
maps. -/
noncomputable def fullyFaithfulRestrictFunctorUniv :
    (restrictFunctor 𝕜 X Set.univ).FullyFaithful where
  preimage {A D} g := (pullbackIdIso A).inv ≫
    -- Pulling `g` back along `X ≃ₜ Set.univ` gives these fibre maps over the pullback along
    -- `subtypeVal ∘ (X ≃ₜ Set.univ)`, which is literally the pullback along the identity of `X`.
    (⟨fun x ↦ g.fiberMap ⟨x, Set.mem_univ x⟩,
      (pullbackMap (Homeomorph.Set.univ X).symm.toContinuousMap g).continuous_totalSpaceMap⟩ :
      A.pullback (ContinuousMap.id X) ⟶ D.pullback (ContinuousMap.id X)) ≫ (pullbackIdIso D).hom
  -- The fibre maps of `pullbackIdIso` are identities between fibres that agree only up to
  -- unfolding `pullback`, so `LinearMap.id_comp` and `LinearMap.comp_id` close the goals by `rfl`.
  map_preimage g := hom_ext fun y ↦ by
    simp only [pullbackFunctor_map, pullbackMap_comp, fiberMap_comp, fiberMap_pullbackMap,
      fiberMap_pullbackIdIso_hom, fiberMap_pullbackIdIso_inv]
    rfl
  preimage_map f := hom_ext fun x ↦ by
    simp only [pullbackFunctor_map, fiberMap_pullbackMap, fiberMap_comp,
      fiberMap_pullbackIdIso_hom, fiberMap_pullbackIdIso_inv]
    rfl

end Restrict

end TauCeti.FiniteRankAtlas
