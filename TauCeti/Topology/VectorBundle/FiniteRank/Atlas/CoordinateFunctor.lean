/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Chart
public import TauCeti.Topology.VectorBundle.FiniteRank.CoordinateFunctor
public import TauCeti.Topology.VectorBundle.Core.Congr
public import TauCeti.Topology.VectorBundle.Core.LocallyConstant
import TauCeti.Topology.Algebra.Module.Equiv.Fin

/-!
# Continuous coordinate functors on variable-rank bundle atlases

A continuous coordinate functor `Φ : TauCeti.CoordinateFunctor 𝕜 𝕜'` acts on constant-rank cores by
applying `Φ` to their transitions (`TauCeti.CoordinateFunctor.mapCore`). This file extends that
action to variable-rank atlases. The atlas `Φ.mapAtlas A` has the locally constant rank
`Φ.rank ∘ A.rank` and the fibre `Fin (Φ.rank (A.rank x)) → 𝕜'` over `x`. On a rank stratum of
`Φ.rank ∘ A.rank` the rank of `A` may still vary between clopen pieces, because `Φ.rank` need not
be injective (for the exterior power `⋀ʲ` it is `n ↦ n.choose j`). On each piece the stratum core
is `Φ.mapCore` of the pulled-back stratum core of `A`, and
`TauCeti.CoordinateFunctor.mapAtlasStratumCore` glues the pieces along the locally constant rank
of `A`.

Near every point the chart coordinates of `Φ.mapAtlas A` are the images under `Φ` of those of `A`
(`TauCeti.CoordinateFunctor.chartCLM_mapAtlas`). By the local matrix criterion for bundle maps the
images under `Φ` of the fibre maps of a bundle map therefore form a bundle map
`TauCeti.CoordinateFunctor.mapAtlasHom`, and these assemble into a functor
`TauCeti.CoordinateFunctor.atlasFunctor`, additive when the action of `Φ` on maps is. The
construction commutes with pullback (`TauCeti.CoordinateFunctor.pullbackMapAtlasIso`) and sends
trivial atlases to trivial atlases (`TauCeti.CoordinateFunctor.mapAtlasTrivialIso`), in both cases
by the identity on every fibre. Ranks need not be bounded, the base is an arbitrary topological
space, and the scalar fields need not be complete.

Conjugation, realification, complexification and the exterior powers are continuous coordinate
functors, so this gives each of them on bundles of locally constant rank.

## Main definitions

* `TauCeti.CoordinateFunctor.mapAtlas`: the atlas obtained by applying `Φ` to the transitions.
* `TauCeti.CoordinateFunctor.mapAtlasHom`: the image of a bundle map.
* `TauCeti.CoordinateFunctor.atlasFunctor`: the bundle operation of `Φ`, as a functor.
* `TauCeti.CoordinateFunctor.pullbackMapAtlasIso`: the operation commutes with pullback.
* `TauCeti.CoordinateFunctor.mapAtlasTrivialIso`: the operation preserves trivial atlases.

## Main results

* `TauCeti.CoordinateFunctor.chartCLM_mapAtlas`, `TauCeti.CoordinateFunctor.chartSymmCLM_mapAtlas`
  and `TauCeti.CoordinateFunctor.chartBaseSet_mapAtlas`: the charts of `Φ.mapAtlas A`.
* `TauCeti.CoordinateFunctor.fiberCLM_mapAtlasHom`: the fibre maps of `Φ.mapAtlasHom f`.
* `TauCeti.CoordinateFunctor.atlasFunctor_additive`: additivity.

## References

* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Princeton (1974), §3, for continuous
  functors on vector spaces and the bundle operations they induce.
* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.2.
-/

public section

open Bundle CategoryTheory Filter Topology

namespace TauCeti.CoordinateFunctor

open FiniteRankAtlas

universe u v w w'

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {𝕜' : Type w} [NontriviallyNormedField 𝕜']
  (Φ : CoordinateFunctor 𝕜 𝕜') {X : Type u} [TopologicalSpace X]

section Construction

variable (A : FiniteRankAtlas 𝕜 X)

/-- On the stratum where `Φ.rank ∘ A.rank` takes the value `n`, the rank of `A`. -/
private def pieceIndex (n : ℕ) (x : {x : X // Φ.rank (A.rank x) = n}) :
    {p : ℕ // Φ.rank p = n} :=
  ⟨A.rank x.val, x.property⟩

/-- The rank of `A` is locally constant on every stratum of `Φ.rank ∘ A.rank`. -/
private theorem isLocallyConstant_pieceIndex (n : ℕ) :
    IsLocallyConstant (pieceIndex Φ A n) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
  filter_upwards [(A.rank.isLocallyConstant.comp_continuous continuous_subtypeVal).eventually_eq x]
    with y hy
  exact Subtype.ext hy

/-- The inclusion of the piece of the rank-`n` stratum of `Φ.rank ∘ A.rank` where `A` has rank `p`
into the rank-`p` stratum of `A`. -/
private def pieceInclusion (n : ℕ) (p : {p : ℕ // Φ.rank p = n}) :
    C({x : {x : X // Φ.rank (A.rank x) = n} // pieceIndex Φ A n x = p},
      {x : X // A.rank x = p.val}) :=
  ⟨fun x ↦ ⟨x.val.val, congrArg Subtype.val x.property⟩,
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩

/-- `Φ.mapCore` of the pulled-back stratum core of `A` on the piece where `A` has rank `p`. -/
private def pieceCore (n : ℕ) (p : {p : ℕ // Φ.rank p = n}) :
    FiniteRankBundleCore 𝕜' {x : {x : X // Φ.rank (A.rank x) = n} // pieceIndex Φ A n x = p} :=
  Φ.mapCore ((A.stratumCore p.val).pullback (pieceInclusion Φ A n p))

/-- Every piece core has rank `n`. -/
private theorem rank_pieceCore (n : ℕ) (p : {p : ℕ // Φ.rank p = n}) :
    (pieceCore Φ A n p).rank = n :=
  p.property

/-- The core of `Φ.mapAtlas A` on the rank-`n` stratum of `Φ.rank ∘ A.rank`: on each piece where
`A` has rank `p`, `Φ.mapCore` of the pulled-back stratum core of `A`, with its model transported
from `Fin (Φ.rank p) → 𝕜'` to `Fin n → 𝕜'`, glued along the locally constant rank of `A`. -/
noncomputable def mapAtlasStratumCore (n : ℕ) :
    VectorBundleCore 𝕜' {x : X // Φ.rank (A.rank x) = n} (Fin n → 𝕜')
      {x : X // Φ.rank (A.rank x) = n} :=
  (isLocallyConstant_pieceIndex Φ A n).pointIndexedVectorBundleCore fun p ↦
    (pieceCore Φ A n p).core.congrModel
      (ContinuousLinearEquiv.piCongrLeft 𝕜' (fun _ : Fin n ↦ 𝕜')
        (finCongr (rank_pieceCore Φ A n p)))

/-- Every point of a stratum is its own preferred chart index in `Φ.mapAtlasStratumCore A n`. -/
@[simp] theorem indexAt_mapAtlasStratumCore (n : ℕ) (x : {x : X // Φ.rank (A.rank x) = n}) :
    (Φ.mapAtlasStratumCore A n).indexAt x = x :=
  (isLocallyConstant_pieceIndex Φ A n).indexAt_pointIndexedVectorBundleCore _
    (fun p y ↦ ((pieceCore Φ A n p).core.indexAt_congrModel _ y).trans
      ((pieceCore Φ A n p).indexAt_eq y)) x

/-- The chart domains of `Φ.mapAtlasStratumCore A n` are those of `A`. -/
private theorem image_baseSet_mapAtlasStratumCore (z : X) :
    Subtype.val '' (Φ.mapAtlasStratumCore A (Φ.rank (A.rank z))).baseSet ⟨z, rfl⟩ =
      A.chartBaseSet z := by
  rw [mapAtlasStratumCore, IsLocallyConstant.baseSet_pointIndexedVectorBundleCore,
    VectorBundleCore.baseSet_congrModel, pieceCore]
  ext x
  simp only [Set.mem_image, mem_chartBaseSet_iff]
  constructor
  · rintro ⟨_, ⟨⟨⟨y, hy⟩, hp⟩, hm, rfl⟩, rfl⟩
    exact ⟨_, hm⟩
  · rintro ⟨hA, hm⟩
    have hx : Φ.rank (A.rank x) = Φ.rank (A.rank z) := congrArg Φ.rank hA
    exact ⟨⟨x, hx⟩, ⟨⟨⟨x, hx⟩, Subtype.ext hA⟩, hm, rfl⟩, rfl⟩

end Construction

/-- **A continuous coordinate functor applied to a variable-rank atlas.** The atlas of locally
constant rank `Φ.rank ∘ A.rank` whose transitions are, near every point, the images under `Φ` of
the transitions of `A` (`TauCeti.CoordinateFunctor.chartCLM_mapAtlas`). -/
-- Expose the rank so that `(Φ.mapAtlas A).Fiber x` reduces to `Fin (Φ.rank (A.rank x)) → 𝕜'`, also
-- during implicit matching of images of fibre maps.
@[expose, implicit_reducible]
noncomputable def mapAtlas (A : FiniteRankAtlas 𝕜 X) : FiniteRankAtlas 𝕜' X where
  rank := ⟨fun x ↦ Φ.rank (A.rank x), A.rank.isLocallyConstant.comp Φ.rank⟩
  charts := Φ.mapAtlasStratumCore A
  indexAt_eq := Φ.indexAt_mapAtlasStratumCore A

/-- The rank of `Φ.mapAtlas A` is `Φ.rank` of the rank of `A`. -/
@[simp] theorem rank_mapAtlas (A : FiniteRankAtlas 𝕜 X) :
    (Φ.mapAtlas A).rank = A.rank.map Φ.rank := (rfl)

/-- Pointwise form of `TauCeti.CoordinateFunctor.rank_mapAtlas`. -/
theorem rank_mapAtlas_apply (A : FiniteRankAtlas 𝕜 X) (x : X) :
    (Φ.mapAtlas A).rank x = Φ.rank (A.rank x) := (rfl)

/-- The chart domains of `Φ.mapAtlas A` are those of `A`. -/
@[simp] theorem chartBaseSet_mapAtlas (A : FiniteRankAtlas 𝕜 X) (z : X) :
    (Φ.mapAtlas A).chartBaseSet z = A.chartBaseSet z :=
  (FiniteRankAtlas.chartBaseSet_def _ z).trans (image_baseSet_mapAtlasStratumCore Φ A z)

/-- Over points where `A` has the rank it has at `z`, the transitions of `Φ.mapAtlas A` are the
images under `Φ` of the transitions of `A`. -/
private theorem coordChange_mapAtlas_charts (A : FiniteRankAtlas 𝕜 X) {z i j y : X}
    (hi : A.rank i = A.rank z) (hj : A.rank j = A.rank z) (hy : A.rank y = A.rank z) :
    ((Φ.mapAtlas A).charts ((Φ.mapAtlas A).rank z)).coordChange ⟨i, congrArg Φ.rank hi⟩
        ⟨j, congrArg Φ.rank hj⟩ ⟨y, congrArg Φ.rank hy⟩ =
      Φ.map ((A.charts (A.rank z)).coordChange ⟨i, hi⟩ ⟨j, hj⟩ ⟨y, hy⟩) := by
  have hw {w : X} (h : A.rank w = A.rank z) :
      pieceIndex Φ A _ ⟨w, congrArg Φ.rank h⟩ = ⟨A.rank z, rfl⟩ := Subtype.ext h
  refine ((isLocallyConstant_pieceIndex Φ A _).coordChange_pointIndexedVectorBundleCore_same _
    ⟨A.rank z, rfl⟩ ⟨_, hw hi⟩ ⟨_, hw hj⟩ ⟨_, hw hy⟩).trans ?_
  rw [VectorBundleCore.coordChange_congrModel]
  refine ContinuousLinearMap.ext fun v ↦ funext fun k ↦ ?_
  -- On the piece of `z` the transitions are by definition `Φ.map` of those of `A` at the same
  -- points, transported along `finCongr` of `Φ.rank (A.rank z) = Φ.rank (A.rank z)`; `rw` cannot
  -- rewrite inside this dependent transport. Read pointwise, it reindexes along `Fin.cast`, which
  -- is the identity.
  refine (congrFun (ContinuousLinearEquiv.arrowCongr_apply _ _ _ v) k).trans ?_
  refine (ContinuousLinearEquiv.piCongrLeft_finCongr_apply _ _ k).trans ?_
  exact (congrFun (congrArg _ (funext fun i ↦ congrArg v (Fin.cast_eq_self i))) _).trans
    (congrArg _ (Fin.cast_eq_self k))

/-- Reindexing the fibre of `Φ.mapAtlas A` along ranks `Φ.rank m` is the image under `Φ` of the
reindexing of the fibre of `A` along `m`. -/
theorem coe_stratumFiberEquiv_mapAtlas (A : FiniteRankAtlas 𝕜 X) {x : X} {m : ℕ}
    (hA : A.rank x = m) :
    ((Φ.mapAtlas A).stratumFiberEquiv (congrArg Φ.rank hA) :
        (Φ.mapAtlas A).Fiber x →L[𝕜'] (Fin (Φ.rank m) → 𝕜')) =
      Φ.map (A.stratumFiberEquiv hA : A.Fiber x →L[𝕜] (Fin m → 𝕜)) := by
  rw [stratumFiberEquiv_def, stratumFiberEquiv_def]
  exact (Φ.map_piCongrLeft_finCongr hA).symm

/-- Reindexing coordinates back to the fibre of `Φ.mapAtlas A` is the image under `Φ` of the
reindexing back to the fibre of `A`. -/
theorem coe_stratumFiberEquiv_symm_mapAtlas (A : FiniteRankAtlas 𝕜 X) {x : X} {m : ℕ}
    (hA : A.rank x = m) :
    (((Φ.mapAtlas A).stratumFiberEquiv (congrArg Φ.rank hA)).symm :
        (Fin (Φ.rank m) → 𝕜') →L[𝕜'] (Φ.mapAtlas A).Fiber x) =
      Φ.map ((A.stratumFiberEquiv hA).symm : (Fin m → 𝕜) →L[𝕜] A.Fiber x) := by
  rw [stratumFiberEquiv_def, stratumFiberEquiv_def, ContinuousLinearEquiv.piCongrLeft_finCongr_symm,
    ContinuousLinearEquiv.piCongrLeft_finCongr_symm]
  exact (Φ.map_piCongrLeft_finCongr hA.symm).symm

/-- **Charts of `Φ.mapAtlas A`.** Over a point where `A` has the rank it has at `z`, the coordinates
in the chart of `Φ.mapAtlas A` centred at `z` are the images under `Φ` of the coordinates of `A`. -/
theorem chartCLM_mapAtlas (A : FiniteRankAtlas 𝕜 X) {z x : X} (hA : A.rank x = A.rank z) :
    (Φ.mapAtlas A).chartCLM z x = Φ.map (A.chartCLM z x) := by
  rw [chartCLM_of_rank_eq (A := Φ.mapAtlas A) (congrArg Φ.rank hA), chartCLM_of_rank_eq hA,
    Φ.map_comp, coordChange_mapAtlas_charts Φ A hA rfl hA, coe_stratumFiberEquiv_mapAtlas]

/-- **Inverse charts of `Φ.mapAtlas A`.** Over a point where `A` has the rank it has at `z`, the
inverse chart coordinates of `Φ.mapAtlas A` centred at `z` are the images under `Φ` of those
of `A`. -/
theorem chartSymmCLM_mapAtlas (A : FiniteRankAtlas 𝕜 X) {z x : X} (hA : A.rank x = A.rank z) :
    (Φ.mapAtlas A).chartSymmCLM z x = Φ.map (A.chartSymmCLM z x) := by
  rw [chartSymmCLM_of_rank_eq (A := Φ.mapAtlas A) (congrArg Φ.rank hA),
    chartSymmCLM_of_rank_eq hA, Φ.map_comp, coordChange_mapAtlas_charts Φ A rfl hA hA,
    coe_stratumFiberEquiv_symm_mapAtlas]

section MapAtlasHom

variable {A D C : FiniteRankAtlas 𝕜 X}

/-- The image under `Φ` of a bundle map, acting on every fibre as `Φ` of the fibre map. Near every
point it is given in charts by the image under `Φ` of the local matrices of the original map, so it
is continuous. -/
noncomputable def mapAtlasHom (f : A ⟶ D) : Φ.mapAtlas A ⟶ Φ.mapAtlas D where
  fiberMap x := (Φ.map (f.fiberCLM x)).toLinearMap
  continuous_totalSpaceMap := by
    refine (continuous_totalSpaceMap_iff (A := Φ.mapAtlas A) (D := Φ.mapAtlas D)
      (φ := fun x ↦ Φ.map (f.fiberCLM x))).2 fun z ↦ ?_
    obtain ⟨T, hT, hf⟩ := f.exists_continuousAt_chartCLM_comp z
    refine ⟨fun x ↦ Φ.map (T x), ((Φ.continuous_map _ _).continuousAt).comp hT, ?_⟩
    filter_upwards [hf, A.rank.isLocallyConstant.eventually_eq z,
      D.rank.isLocallyConstant.eventually_eq z] with x hfx hA hD
    rw [chartCLM_mapAtlas Φ A hA, chartCLM_mapAtlas Φ D hD, ← Φ.map_comp, ← Φ.map_comp, hfx]

/-- On every fibre, the image of a bundle map is the image under `Φ` of its fibre map. -/
@[simp] theorem fiberCLM_mapAtlasHom (f : A ⟶ D) (x : X) :
    (Φ.mapAtlasHom f).fiberCLM x = Φ.map (f.fiberCLM x) :=
  ContinuousLinearMap.ext fun v ↦ Hom.fiberCLM_apply _ x v

/-- The image of the identity is the identity. -/
@[simp] theorem mapAtlasHom_id (A : FiniteRankAtlas 𝕜 X) :
    Φ.mapAtlasHom (𝟙 A) = 𝟙 (Φ.mapAtlas A) :=
  hom_ext_fiberCLM fun x ↦ by
    rw [fiberCLM_mapAtlasHom, fiberCLM_id, fiberCLM_id]
    exact Φ.map_id _

/-- Images of bundle maps compose. -/
@[simp] theorem mapAtlasHom_comp (f : A ⟶ D) (g : D ⟶ C) :
    Φ.mapAtlasHom (f ≫ g) = Φ.mapAtlasHom f ≫ Φ.mapAtlasHom g :=
  hom_ext_fiberCLM fun x ↦ by
    rw [fiberCLM_mapAtlasHom, fiberCLM_comp, fiberCLM_comp, fiberCLM_mapAtlasHom,
      fiberCLM_mapAtlasHom]
    exact Φ.map_comp _ _

/-- The image of a sum of bundle maps is the sum of the images, when the action of `Φ` on maps is
additive. -/
theorem mapAtlasHom_add (h : ∀ {m n : ℕ} (f g : (Fin m → 𝕜) →L[𝕜] (Fin n → 𝕜)),
    Φ.map (f + g) = Φ.map f + Φ.map g) (f g : A ⟶ D) :
    Φ.mapAtlasHom (f + g) = Φ.mapAtlasHom f + Φ.mapAtlasHom g :=
  hom_ext_fiberCLM fun x ↦ by
    rw [fiberCLM_add, fiberCLM_mapAtlasHom, fiberCLM_mapAtlasHom, fiberCLM_mapAtlasHom,
      fiberCLM_add]
    exact h _ _

variable (X) in
/-- The bundle operation induced by a continuous coordinate functor, as a functor between the
categories of variable-rank atlases. -/
-- Expose the object and morphism assignments for the generated projection lemmas.
@[expose, simps]
noncomputable def atlasFunctor : FiniteRankAtlas 𝕜 X ⥤ FiniteRankAtlas 𝕜' X where
  obj := Φ.mapAtlas
  map := Φ.mapAtlasHom
  map_id := Φ.mapAtlasHom_id
  map_comp := Φ.mapAtlasHom_comp

/-- The bundle operation of a coordinate functor whose action on maps is additive is an additive
functor on variable-rank atlases; in particular it preserves Whitney sums. -/
theorem atlasFunctor_additive (h : ∀ {m n : ℕ} (f g : (Fin m → 𝕜) →L[𝕜] (Fin n → 𝕜)),
    Φ.map (f + g) = Φ.map f + Φ.map g) : (Φ.atlasFunctor X).Additive where
  map_add {_ _ f g} := Φ.mapAtlasHom_add h f g

end MapAtlasHom

section Pullback

variable {Y : Type w'} [TopologicalSpace Y]

/-- The operation of `Φ` commutes with pullback: the pullback of `Φ.mapAtlas A` is `Φ.mapAtlas` of
the pullback, by the identity on every fibre. -/
noncomputable def pullbackMapAtlasIso (f : C(X, Y)) (A : FiniteRankAtlas 𝕜 Y) :
    Φ.mapAtlas (A.pullback f) ≅ (Φ.mapAtlas A).pullback f :=
  isoOfChart (fun x ↦ ContinuousLinearEquiv.refl 𝕜' _) fun z ↦ by
    filter_upwards [(A.pullback f).rank.isLocallyConstant.eventually_eq z] with x hA
    rw [chartCLM_pullback, chartCLM_mapAtlas Φ A hA, chartCLM_mapAtlas Φ _ hA, chartCLM_pullback]
    -- The identities cancel between fibre types that agree after unfolding `pullback`.
    exact (ContinuousLinearMap.comp_id _).trans (ContinuousLinearMap.id_comp _).symm

/-- The comparison `pullbackMapAtlasIso` is the identity on every fibre. -/
@[simp] theorem fiberCLM_pullbackMapAtlasIso_hom (f : C(X, Y)) (A : FiniteRankAtlas 𝕜 Y) (x : X) :
    (Φ.pullbackMapAtlasIso f A).hom.fiberCLM x = ContinuousLinearMap.id 𝕜' _ :=
  fiberCLM_isoOfChart_hom _ _ x

/-- The inverse comparison `pullbackMapAtlasIso` is the identity on every fibre. -/
@[simp] theorem fiberCLM_pullbackMapAtlasIso_inv (f : C(X, Y)) (A : FiniteRankAtlas 𝕜 Y) (x : X) :
    (Φ.pullbackMapAtlasIso f A).inv.fiberCLM x = ContinuousLinearMap.id 𝕜' _ :=
  fiberCLM_isoOfChart_inv _ _ x

end Pullback

section Trivial

/-- `Φ` sends the trivial atlas of rank `r` to the trivial atlas of rank `Φ.rank ∘ r`, by the
identity on every fibre. -/
noncomputable def mapAtlasTrivialIso (r : LocallyConstant X ℕ) :
    Φ.mapAtlas (trivial 𝕜 X r) ≅ trivial 𝕜' X (r.map Φ.rank) :=
  isoOfChart (fun x ↦ ContinuousLinearEquiv.refl 𝕜' _) fun z ↦ by
    filter_upwards [r.isLocallyConstant.eventually_eq z] with x (hr : r x = r z)
    rw [chartCLM_mapAtlas Φ _ hr, chartCLM_trivial r hr,
      chartCLM_trivial (r.map Φ.rank) (congrArg Φ.rank hr)]
    -- Both sides are the reindexing of coordinates along `Φ.rank (r x) = Φ.rank (r z)`.
    have h₁ := congrArg ContinuousLinearEquiv.toContinuousLinearMap
      (stratumFiberEquiv_def (trivial 𝕜 X r) hr)
    have h₂ := congrArg ContinuousLinearEquiv.toContinuousLinearMap
      (stratumFiberEquiv_def (trivial 𝕜' X (r.map Φ.rank)) (x := x) (n := Φ.rank (r z))
        (congrArg Φ.rank hr))
    exact ((ContinuousLinearMap.comp_id _).trans
      (h₂.trans ((congrArg Φ.map h₁).trans (Φ.map_piCongrLeft_finCongr hr)).symm)).trans
      (ContinuousLinearMap.id_comp _).symm

/-- The isomorphism `mapAtlasTrivialIso` is the identity on every fibre. -/
@[simp] theorem fiberCLM_mapAtlasTrivialIso_hom (r : LocallyConstant X ℕ) (x : X) :
    (Φ.mapAtlasTrivialIso r).hom.fiberCLM x = ContinuousLinearMap.id 𝕜' _ :=
  fiberCLM_isoOfChart_hom _ _ x

/-- The inverse of `mapAtlasTrivialIso` is the identity on every fibre. -/
@[simp] theorem fiberCLM_mapAtlasTrivialIso_inv (r : LocallyConstant X ℕ) (x : X) :
    (Φ.mapAtlasTrivialIso r).inv.fiberCLM x = ContinuousLinearMap.id 𝕜' _ :=
  fiberCLM_isoOfChart_inv _ _ x

end Trivial

end TauCeti.CoordinateFunctor
