/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.HomotopyInvariance

import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.VectorBundle.Extension
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Chart

/-!
# Extending bundle morphisms and isomorphisms from a closed subspace

Let `X` be a paracompact Hausdorff space and `Y` a closed subspace. A morphism between the
restrictions to `Y` of two real or complex bundles over `X` extends to `X`: the restriction functor
is full (`TauCeti.FiniteRankAtlas.full_pullbackFunctor_of_isClosedEmbedding`). For bundles of
constant rank such a morphism is a section over `Y` of the bundle of homomorphisms, which extends by
`TauCeti.exists_continuous_section_extension`
(`TauCeti.FiniteRankBundleCore.full_pullbackFunctor_of_isClosedEmbedding`); in general this applies
on each of the clopen subspaces where both ranks are constant.

An isomorphism over `Y` need not extend to an isomorphism over `X`, but whether it does depends only
on its homotopy class through isomorphisms. If `σ₀, σ₁ : A|_Y ≅ D|_Y` are homotopic, then
`σ₁ = σ₀ ∘ γ|_Y` for an automorphism `γ` of `A`
(`TauCeti.FiniteRankAtlas.exists_mapIso_trans_eq_of_finiteRankAtlasHomotopic`). Extend the homotopy
from `σ₀⁻¹ ∘ σ₀ = id` to `σ₀⁻¹ ∘ σ₁` to an endomorphism over `X × [0, 1]` that is the identity over
`X × {0}`. It is invertible over `V × [0, 1]` for a neighbourhood `V` of `Y`, by compactness of the
interval. Then `γ` is its value at a parameter `u(x)` depending on `x`, for a function `u` that is
`1` on `Y` and `0` outside `V`.

## Main results

* `TauCeti.FiniteRankBundleCore.full_pullbackFunctor_of_isClosedEmbedding`,
  `TauCeti.FiniteRankAtlas.full_pullbackFunctor_of_isClosedEmbedding`: pullback along a closed
  embedding into a paracompact normal space is full.
* `TauCeti.FiniteRankAtlas.exists_iso_fiberMap_eq_of_bijective`: a morphism over `X × [0, 1]`
  between pullbacks of bundles over `X` that is invertible over `X × {0}` and over `Y × [0, 1]`
  gives an isomorphism over `X` with the same values over `Y` as at the parameter `1`.
* `TauCeti.FiniteRankAtlas.exists_mapIso_trans_eq_of_finiteRankAtlasHomotopic`: homotopic
  isomorphisms over `Y` differ by an automorphism over `X`.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter I, §1.4, for the extension of sections
  and of isomorphisms from a closed subspace.
* M. Karoubi, *K-Theory: An Introduction*, Grundlehren **226**, Springer (1978), Chapter II, §2.
-/

public section

open Bundle CategoryTheory Topology

namespace TauCeti

universe u v

/-- Pullback of real or complex bundles of constant rank along a closed embedding `i : Y → X` into a
paracompact normal space is full: a morphism `i* A ⟶ i* D` is a section over `i(Y)` of the bundle of
homomorphisms from `A` to `D`, and extends to a section over `X`. -/
theorem FiniteRankBundleCore.full_pullbackFunctor_of_isClosedEmbedding {𝕜 : Type v} [RCLike 𝕜]
    {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [NormalSpace X] {Y : Type*}
    [TopologicalSpace Y] {i : C(Y, X)} (hi : IsClosedEmbedding i) :
    (pullbackFunctor (𝕜 := 𝕜) i).Full where
  map_surjective {A D} c := by
    let σ : X → (Fin A.rank → 𝕜) →L[𝕜] (Fin D.rank → 𝕜) := Function.extend i c.fiberMap 0
    have hσi (y : Y) : σ (i y) = c.fiberMap y := hi.injective.extend_apply _ _ y
    have hσ : ContinuousOn (fun x ↦ TotalSpace.mk' ((Fin A.rank → 𝕜) →L[𝕜] (Fin D.rank → 𝕜))
        (E := fun x ↦ A.core.Fiber x →L[𝕜] D.core.Fiber x) x (σ x)) (Set.range i) := by
      rintro _ ⟨y, rfl⟩
      refine (continuousWithinAt_hom_bundle _ _).2 ⟨continuousWithinAt_id, ?_⟩
      -- In the charts centred at `i y`, the section is read by the chart expression of `c`.
      have hU := (((A.pullback i).core.isOpen_baseSet y).inter
        ((D.pullback i).core.isOpen_baseSet y)).mem_nhds
          ⟨(A.pullback i).mem_baseSet_self y, (D.pullback i).mem_baseSet_self y⟩
      have hc := (VectorBundleCore.continuousOn_inChartCoordinates (i := y) (j := y)
        (VectorBundleCore.CoordinateHom.continuous_fiberMap c).continuousOn).continuousAt hU
      rw [ContinuousWithinAt, ← hi.isInducing.map_nhds_eq, Filter.tendsto_map'_iff]
      refine hc.congr ?_
      filter_upwards [hU] with z hz
      have hA : i z ∈ A.core.baseSet (A.core.indexAt (i y)) := (A.indexAt_eq _).symm ▸ hz.1
      have hD : i z ∈ D.core.baseSet (D.core.indexAt (i y)) := (D.indexAt_eq _).symm ▸ hz.2
      rw [inChartCoordinates_pullback, VectorBundleCore.inChartCoordinates_def, ← hσi]
      refine Eq.trans ?_ (A.core.inCoordinates_eq D.core (σ (i z)) hA hD).symm
      rw [A.indexAt_eq (i y), D.indexAt_eq (i y)]
    obtain ⟨τ, hτ, hτσ⟩ := exists_continuous_section_extension 𝕜 hi.isClosed_range hσ
    refine ⟨.ofContinuous τ hτ, hom_ext fun y ↦ ?_⟩
    exact (fiberMap_pullbackMap _ i y).trans <|
      (congrFun (VectorBundleCore.CoordinateHom.fiberMap_ofContinuous τ hτ) (i y)).trans <|
        (hτσ _ ⟨y, rfl⟩).trans (hσi y)

namespace FiniteRankAtlas

section Field

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]

/-- Let `ψ` be a morphism over `X × [0, 1]` between the pullbacks of two bundles `A` and `D` over a
normal space `X`. If `ψ` is bijective on the fibres over `X × {0}` and over `Y × [0, 1]` for a
closed subspace `Y`, then some isomorphism `A ≅ D` agrees over `Y` with `ψ` at the parameter
`1`. -/
theorem exists_iso_fiberMap_eq_of_bijective [NormalSpace X] {Y : Set X} (hY : IsClosed Y)
    {A D : FiniteRankAtlas 𝕜 X}
    (ψ : A.pullback (ContinuousMap.fst : C(X × unitInterval, X)) ⟶ D.pullback ContinuousMap.fst)
    (h₀ : ∀ x, Function.Bijective (ψ.fiberMap (x, 0)))
    (hψY : ∀ y ∈ Y, ∀ t, Function.Bijective (ψ.fiberMap (y, t))) :
    ∃ γ : A ≅ D, ∀ y ∈ Y, γ.hom.fiberMap y = ψ.fiberMap (y, 1) := by
  -- By compactness of the interval, `ψ` is bijective over `V × [0, 1]` for a neighbourhood `V`.
  let V : Set X := {x | ∀ t, Function.Bijective (ψ.fiberMap (x, t))}
  have hV : IsOpen V := isOpen_forall_prodMk_mem continuous_id (isOpen_setOf_bijective_fiberMap ψ)
  -- Evaluate `ψ` at a parameter that is `1` on `Y` and `0` outside `V`.
  obtain ⟨u, hu₀, hu₁, hu⟩ := exists_continuous_zero_one_of_isClosed hV.isClosed_compl hY
    (Set.disjoint_compl_left_iff_subset.2 hψY)
  let s : C(X, X × unitInterval) := (ContinuousMap.id X).prodMk ⟨fun x ↦ ⟨u x, hu x⟩, by fun_prop⟩
  have hs (x : X) : Function.Bijective (ψ.fiberMap (s x)) := by
    by_cases hx : x ∈ V
    · exact hx _
    · have : s x = (x, 0) := Prod.ext rfl (Subtype.ext (hu₀ hx))
      exact this ▸ h₀ x
  -- The pullbacks along `s` are literally the pullbacks of `A` and `D` along the identity.
  let κ : A.pullback (.id X) ≅ D.pullback (.id X) := pullbackIsoOfBijective s ψ hs
  refine ⟨(pullbackIdIso A).symm ≪≫ κ ≪≫ pullbackIdIso D, fun y hy ↦ ?_⟩
  have h₁ : (⟨u y, hu y⟩ : unitInterval) = 1 := Subtype.ext (hu₁ hy)
  refine (fiberMap_comp (pullbackIdIso A).inv (κ.hom ≫ (pullbackIdIso D).hom) y).trans ?_
  rw [fiberMap_comp, fiberMap_pullbackIdIso_inv, fiberMap_pullbackIdIso_hom]
  -- The fibres of the pullbacks over `(y, t)` are literally the fibres of `A` and `D` over `y`.
  let ρ (t : unitInterval) : A.Fiber y →ₗ[𝕜] D.Fiber y := ψ.fiberMap (y, t)
  -- As the fibres agree only up to unfolding `pullback`, the identity laws are applied by
  -- unification.
  exact (LinearMap.id_comp _).trans <| (LinearMap.comp_id _).trans <|
    (fiberMap_pullbackIsoOfBijective_hom s ψ hs y).trans (congrArg ρ h₁)

end Field

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X] [ParacompactSpace X]

/-- The restriction of a morphism `i* A ⟶ i* D` to the subspace of `Y` where the ranks are `m` and
`n` extends to the subspace of `X` where the ranks of `A` and `D` are `m` and `n`. -/
private theorem exists_stratumCoordinateHom_fiberMap_eq [NormalSpace X] {Y : Type*}
    [TopologicalSpace Y] {i : C(Y, X)} (hi : IsClosedEmbedding i) {A D : FiniteRankAtlas 𝕜 X}
    (g : A.pullback i ⟶ D.pullback i) (m n : ℕ) :
    ∃ d : StratumCoordinateHom A D m n, ∀ y : StratumPair (A.pullback i) (D.pullback i) m n,
      d.fiberMap ⟨i y.val, y.property⟩ = stratumFiberCLM g y := by
  have hS : IsClosed {x : X | A.rank x = m ∧ D.rank x = n} :=
    (A.rank.isLocallyConstant.isClopen_fiber m).isClosed.inter
      (D.rank.isLocallyConstant.isClopen_fiber n).isClosed
  have : NormalSpace (StratumPair A D m n) := hS.isClosedEmbedding_subtypeVal.normalSpace
  have : ParacompactSpace (StratumPair A D m n) :=
    hS.isClosedEmbedding_subtypeVal.paracompactSpace
  let j : C(StratumPair (A.pullback i) (D.pullback i) m n, StratumPair A D m n) :=
    i.restrictPreimage {x | A.rank x = m ∧ D.rank x = n}
  have := FiniteRankBundleCore.full_pullbackFunctor_of_isClosedEmbedding (𝕜 := 𝕜) (i := j)
    (hi.restrictPreimage {x | A.rank x = m ∧ D.rank x = n})
  -- The cores of the pullbacks on the strata are the pullbacks along `j` of those of `A` and `D`.
  have hA : (stratumPairFst A D m n).comp j = (i.restrictPreimage {x | A.rank x = m}).comp
      (stratumPairFst (A.pullback i) (D.pullback i) m n) := ContinuousMap.ext fun y ↦
    Subtype.ext <| (congrArg Subtype.val (stratumPairFst_apply A D m n (j y))).trans
      (congrArg (i ∘ Subtype.val) (stratumPairFst_apply (A.pullback i) (D.pullback i) m n y)).symm
  have hD : (stratumPairSnd A D m n).comp j = (i.restrictPreimage {x | D.rank x = n}).comp
      (stratumPairSnd (A.pullback i) (D.pullback i) m n) := ContinuousMap.ext fun y ↦
    Subtype.ext <| (congrArg Subtype.val (stratumPairSnd_apply A D m n (j y))).trans
      (congrArg (i ∘ Subtype.val) (stratumPairSnd_apply (A.pullback i) (D.pullback i) m n y)).symm
  obtain ⟨c, hc⟩ : ∃ c : (A.stratumCore m).pullback ((stratumPairFst A D m n).comp j) ⟶
      (D.stratumCore n).pullback ((stratumPairSnd A D m n).comp j),
        ∀ y, c.fiberMap y = stratumFiberCLM g y := by
    rw [hA, hD]
    exact ⟨toStratumCoordinateHom g m n, fiberMap_toStratumCoordinateHom g m n⟩
  obtain ⟨d, rfl⟩ := (FiniteRankBundleCore.pullbackFunctor (𝕜 := 𝕜) j).map_surjective
    (X := (A.stratumCore m).pullback (stratumPairFst A D m n))
    (Y := (D.stratumCore n).pullback (stratumPairSnd A D m n)) c
  exact ⟨d, fun y ↦ (FiniteRankBundleCore.fiberMap_pullbackMap d j y).symm.trans (hc y)⟩

/-- **Bundle morphisms extend from closed subspaces.** Pullback of real or complex bundles along a
closed embedding `i : Y → X` into a paracompact normal space is full: every morphism `i* A ⟶ i* D`
is the pullback of a morphism `A ⟶ D`. -/
theorem full_pullbackFunctor_of_isClosedEmbedding [NormalSpace X] {Y : Type*} [TopologicalSpace Y]
    {i : C(Y, X)} (hi : IsClosedEmbedding i) : (pullbackFunctor 𝕜 i).Full where
  map_surjective {A D} g := by
    choose d hd using exists_stratumCoordinateHom_fiberMap_eq hi g
    refine ⟨ofStratumCoordinateHom d, hom_ext_fiberCLM fun y ↦ ?_⟩
    exact (fiberCLM_pullbackMap i _ y).trans <| (fiberCLM_ofStratumCoordinateHom d (i y)).trans <|
      (hd _ _ ⟨y, rfl, rfl⟩).trans (stratumFiberCLM_self g y)

/-- **Homotopic isomorphisms over a closed subspace differ by an automorphism.** Let `Y` be a closed
subspace of a paracompact Hausdorff space `X`, and let `σ₀, σ₁ : A|_Y ≅ D|_Y` be isomorphisms that
are homotopic through isomorphisms. Then `σ₁` is `σ₀` after the restriction of an automorphism of
`A` over `X`. In particular `σ₁` extends to an isomorphism over `X` if `σ₀` does. -/
theorem exists_mapIso_trans_eq_of_finiteRankAtlasHomotopic [T2Space X] {Y : Set X}
    (hY : IsClosed Y) {A D : FiniteRankAtlas 𝕜 X}
    {σ₀ σ₁ : (restrictFunctor 𝕜 X Y).obj A ≅ (restrictFunctor 𝕜 X Y).obj D}
    (h : σ₀.FiniteRankAtlasHomotopic σ₁) :
    ∃ γ : A ≅ A, (restrictFunctor 𝕜 X Y).mapIso γ ≪≫ σ₀ = σ₁ := by
  obtain ⟨σ, hσ⟩ := h
  let P : FiniteRankAtlas 𝕜 (X × unitInterval) := A.pullback .fst
  let j : C(Y × unitInterval, X × unitInterval) := (ContinuousMap.subtypeVal Y).prodMap (.id _)
  have := full_pullbackFunctor_of_isClosedEmbedding (𝕜 := 𝕜) (i := j)
    (hY.isClosedEmbedding_subtypeVal.prodMap .id)
  -- Extend `σ₀⁻¹ ∘ σ` to `E`, and correct the extension to be the identity over `X × {0}`.
  obtain ⟨E, hE⟩ := (pullbackFunctor 𝕜 j).map_surjective (X := P) (Y := P)
    (σ.hom ≫ pullbackMap .fst σ₀.inv)
  let c : C(X × unitInterval, X × unitInterval) := ContinuousMap.fst.prodMk (.const _ 0)
  let E₀ : P ⟶ P := pullbackMap c E
  let ψ : P ⟶ P := 𝟙 P + E - E₀
  -- The fibre of `P` over `(x, t)` is literally the fibre of `A` over `x`.
  let ε (x : X) (t : unitInterval) : A.Fiber x →ₗ[𝕜] A.Fiber x := E.fiberMap (x, t)
  let τ (y : Y) (t : unitInterval) : A.Fiber y →ₗ[𝕜] A.Fiber y :=
    σ₀.inv.fiberMap y ∘ₗ σ.hom.fiberMap (y, t)
  have hψ (x : X) (t : unitInterval) : ψ.fiberMap (x, t) = LinearMap.id + ε x t - ε x 0 :=
    (fiberMap_sub (𝟙 P + E) E₀ (x, t)).trans <| congrArg₂ (· - ·)
      ((fiberMap_add (𝟙 P) E (x, t)).trans (congrArg (· + _) (fiberMap_id P (x, t))))
      (fiberMap_pullbackMap c E (x, t))
  have hε (y : Y) (t : unitInterval) : ε y t = τ y t :=
    (fiberMap_pullbackMap j E (y, t)).symm.trans <|
      (congrArg (fun k ↦ Hom.fiberMap k (y, t)) hE).trans <|
        (fiberMap_comp _ _ (y, t)).trans <|
          congrArg (· ∘ₗ _) (fiberMap_pullbackMap .fst σ₀.inv (y, t))
  have hτ₀ (y : Y) : τ y 0 = LinearMap.id :=
    (congrArg (σ₀.inv.fiberMap y ∘ₗ ·) (hσ y).1).trans
      (σ₀.finiteRankAtlas_fiberMap_hom_inv_id y)
  have hψY (y : Y) (t : unitInterval) : ψ.fiberMap (y.val, t) = τ y t := by
    rw [hψ, hε, hε, hτ₀]
    exact add_sub_cancel_left _ _
  obtain ⟨γ, hγ⟩ := exists_iso_fiberMap_eq_of_bijective hY ψ
    (fun x ↦ ((hψ x 0).trans (add_sub_cancel_right _ (ε x 0))) ▸ Function.bijective_id)
    fun y hy t ↦ hψY ⟨y, hy⟩ t ▸ ((isIso_iff_bijective σ₀.inv).1 inferInstance _).comp
      ((isIso_iff_bijective σ.hom).1 inferInstance _)
  refine ⟨γ, Iso.ext (hom_ext fun y ↦ ?_)⟩
  -- Over `y ∈ Y` both sides are `σ₀ ∘ (σ₀⁻¹ ∘ σ₁)`. The fibres of the restrictions of `A` and `D`
  -- are those of `A` and `D` only up to unfolding `pullback`, so the lemmas are applied by
  -- unification.
  refine (fiberMap_comp _ σ₀.hom y).trans <| (congrArg (σ₀.hom.fiberMap y ∘ₗ ·)
    ((fiberMap_pullbackMap _ γ.hom y).trans <| (hγ y y.property).trans <| (hψY y 1).trans
      (congrArg (σ₀.inv.fiberMap y ∘ₗ ·) (hσ y).2))).trans ?_
  refine (LinearMap.comp_assoc _ _ _).symm.trans <| Eq.trans ?_ (LinearMap.id_comp _)
  exact congrArg (· ∘ₗ σ₁.hom.fiberMap y) (σ₀.finiteRankAtlas_fiberMap_inv_hom_id y)

end FiniteRankAtlas

end TauCeti
