/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Chart
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Combine
public import TauCeti.Topology.VectorBundle.FiniteRank.Tensor
public import TauCeti.Analysis.Normed.Operator.Kronecker

/-!
# Tensor products of variable-rank bundle atlases

The tensor product `FiniteRankAtlas.tensor A D` of two variable-rank bundle atlases has the
locally constant rank `A.rank * D.rank` and the fibre `Fin (A.rank x * D.rank x) → 𝕜` over `x`,
the coordinate pair `(i, j)` sitting at index `finProdFinEquiv (i, j)`. On a rank stratum of the
product the ranks of the two factors may still vary between clopen pieces. On each piece it is the
constant-rank tensor product `TauCeti.FiniteRankBundleCore.tensor` of the pulled-back stratum
cores, and `FiniteRankAtlas.combineStratumCore` glues the pieces, as for the Whitney sum.

Near every point the chart coordinates of the tensor product are the Kronecker products of those
of the factors (`FiniteRankAtlas.chartCLM_tensor`). By the local matrix criterion for bundle maps,
the Kronecker products of the fibre maps of two bundle maps therefore form a bundle map
`FiniteRankAtlas.tensorHom`, which is functorial and additive in each variable, and the pullback of
a tensor product is the tensor product of the pullbacks (`FiniteRankAtlas.pullbackTensorIso`).
Ranks need not be bounded, the base is an arbitrary topological space, and the scalar field need
not be complete.

## Main definitions

* `FiniteRankAtlas.tensor`: the tensor product of two atlases.
* `FiniteRankAtlas.tensorHom`: the tensor product of two bundle maps.
* `FiniteRankAtlas.pullbackTensorIso`: pullback commutes with tensor products.

## Main results

* `FiniteRankAtlas.chartCLM_tensor`: the chart coordinates of a tensor product.
* `FiniteRankAtlas.id_tensorHom_id`, `FiniteRankAtlas.tensorHom_comp_tensorHom`: functoriality.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.2.
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Princeton (1974), §3.
-/

public section

open Bundle CategoryTheory Filter Topology

namespace TauCeti.FiniteRankAtlas

universe u v w

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]

section Construction

/-- The tensor product of two variable-rank bundle atlases, with locally constant rank
`A.rank * D.rank` and fibre `Fin (A.rank x * D.rank x) → 𝕜` over `x`, the coordinate pair
`(i, j)` sitting at index `finProdFinEquiv (i, j)`. -/
-- Expose the rank so that `(tensor A D).Fiber x` reduces to `Fin (A.rank x * D.rank x) → 𝕜`, also
-- during implicit matching of Kronecker products of fibre maps.
@[expose, implicit_reducible]
noncomputable def tensor (A D : FiniteRankAtlas 𝕜 X) : FiniteRankAtlas 𝕜 X where
  rank := A.rank * D.rank
  charts := combineStratumCore (LocallyConstant.mul_apply A.rank D.rank)
    FiniteRankBundleCore.tensor FiniteRankBundleCore.rank_tensor
  indexAt_eq := indexAt_combineStratumCore _ _ _

/-- The rank of a tensor product is the product of the ranks. -/
@[simp] theorem rank_tensor (A D : FiniteRankAtlas 𝕜 X) :
    (tensor A D).rank = A.rank * D.rank := (rfl)

/-- Over a point where both factors have the ranks they have at `z`, the transition of the
tensor core from the chart at `x` to the chart at `z` is the Kronecker product of the transitions
of the factors. -/
private theorem coordChange_tensor_charts (A D : FiniteRankAtlas 𝕜 X) {z x : X}
    (hA : A.rank x = A.rank z) (hD : D.rank x = D.rank z) :
    ((tensor A D).charts ((tensor A D).rank z)).coordChange ⟨x, congrArg₂ (· * ·) hA hD⟩
        ⟨z, rfl⟩ ⟨x, congrArg₂ (· * ·) hA hD⟩ =
      ((A.charts (A.rank z)).coordChange ⟨x, hA⟩ ⟨z, rfl⟩ ⟨x, hA⟩).kronecker
        ((D.charts (D.rank z)).coordChange ⟨x, hD⟩ ⟨z, rfl⟩ ⟨x, hD⟩) := by
  have hr := LocallyConstant.mul_apply A.rank D.rank
  have hx : rankSplit hr ((tensor A D).rank z) ⟨x, congrArg₂ (· * ·) hA hD⟩ =
      ⟨(A.rank z, D.rank z), rfl⟩ :=
    Subtype.ext ((coe_rankSplit _ _ _).trans (Prod.ext hA hD))
  have hz : rankSplit hr ((tensor A D).rank z) ⟨z, rfl⟩ = ⟨(A.rank z, D.rank z), rfl⟩ :=
    Subtype.ext (coe_rankSplit _ _ _)
  have hxA : rankInclusionLeft hr _ _ ⟨_, hx⟩ = ⟨x, hA⟩ :=
    Subtype.ext (coe_rankInclusionLeft_apply _ _ _ _)
  have hzA : rankInclusionLeft hr _ _ ⟨_, hz⟩ = ⟨z, rfl⟩ :=
    Subtype.ext (coe_rankInclusionLeft_apply _ _ _ _)
  have hxD : rankInclusionRight hr _ _ ⟨_, hx⟩ = ⟨x, hD⟩ :=
    Subtype.ext (coe_rankInclusionRight_apply _ _ _ _)
  have hzD : rankInclusionRight hr _ _ ⟨_, hz⟩ = ⟨z, rfl⟩ :=
    Subtype.ext (coe_rankInclusionRight_apply _ _ _ _)
  refine (coordChange_combineStratumCore hr FiniteRankBundleCore.tensor
    FiniteRankBundleCore.rank_tensor _ _ ⟨_, hx⟩ ⟨_, hz⟩ ⟨_, hx⟩).trans ?_
  rw [FiniteRankBundleCore.coordChange_tensor, FiniteRankBundleCore.coordChange_pullback,
    FiniteRankBundleCore.coordChange_pullback, hxA, hzA, hxD, hzD]
  -- On the piece of `z` the model is transported along `rfl`, and the stratum cores of the factors
  -- are their charts.
  exact ContinuousLinearMap.ext fun v ↦ rfl

end Construction

/-- **Charts of a tensor product.** Over a point where both factors have the ranks they have at
`z`, the coordinates in the chart of `tensor A D` centred at `z` are the Kronecker products of the
coordinates of the factors. -/
theorem chartCLM_tensor (A D : FiniteRankAtlas 𝕜 X) {z x : X} (hA : A.rank x = A.rank z)
    (hD : D.rank x = D.rank z) :
    (tensor A D).chartCLM z x = (A.chartCLM z x).kronecker (D.chartCLM z x) := by
  rw [chartCLM_of_rank_eq (A := tensor A D) (congrArg₂ (· * ·) hA hD), chartCLM_of_rank_eq hA,
    chartCLM_of_rank_eq hD, ← ContinuousLinearMap.kronecker_comp_kronecker,
    coordChange_tensor_charts A D hA hD]
  refine congrArg _ (ContinuousLinearMap.ext fun v ↦ funext fun k ↦ ?_)
  obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv (m := A.rank z) (n := D.rank z)).surjective k
  refine (((tensor A D).stratumFiberEquiv_apply _ v _).trans ?_).trans
    (ContinuousLinearMap.kronecker_apply _ _ v i j).symm
  simp only [ContinuousLinearEquiv.coe_coe, stratumFiberEquiv_apply]
  -- Both sides read `v` at the index of the pair `(i, j)`.
  exact congrArg v (Fin.ext (by simp [hD]))

section TensorHom

variable {A A' A'' D D' D'' : FiniteRankAtlas 𝕜 X}

/-- The tensor product of two bundle maps, the Kronecker product of the fibre maps. Near every
point it is given in charts by the Kronecker product of the local matrices of the two maps, so it
is continuous. -/
def tensorHom (f : A ⟶ A') (g : D ⟶ D') : tensor A D ⟶ tensor A' D' where
  fiberMap x := ((f.fiberCLM x).kronecker (g.fiberCLM x)).toLinearMap
  continuous_totalSpaceMap := by
    refine (continuous_totalSpaceMap_iff (A := tensor A D) (D := tensor A' D')
      (φ := fun x ↦ (f.fiberCLM x).kronecker (g.fiberCLM x))).2 fun z ↦ ?_
    obtain ⟨Tf, hTf, hf⟩ := f.exists_continuousAt_chartCLM_comp z
    obtain ⟨Tg, hTg, hg⟩ := g.exists_continuousAt_chartCLM_comp z
    refine ⟨fun x ↦ (Tf x).kronecker (Tg x), hTf.clm_kronecker hTg, ?_⟩
    filter_upwards [hf, hg, A.rank.isLocallyConstant.eventually_eq z,
      D.rank.isLocallyConstant.eventually_eq z, A'.rank.isLocallyConstant.eventually_eq z,
      D'.rank.isLocallyConstant.eventually_eq z] with x hfx hgx hA hD hA' hD'
    rw [chartCLM_tensor A D hA hD, chartCLM_tensor A' D' hA' hD',
      ContinuousLinearMap.kronecker_comp_kronecker, ContinuousLinearMap.kronecker_comp_kronecker,
      hfx, hgx]

/-- On every fibre, the tensor product of two bundle maps is the Kronecker product of their fibre
maps. -/
@[simp] theorem fiberCLM_tensorHom (f : A ⟶ A') (g : D ⟶ D') (x : X) :
    (tensorHom f g).fiberCLM x = (f.fiberCLM x).kronecker (g.fiberCLM x) :=
  ContinuousLinearMap.ext fun v ↦ Hom.fiberCLM_apply _ x v

/-- The tensor product of two identity morphisms is the identity. -/
@[simp] theorem id_tensorHom_id (A D : FiniteRankAtlas 𝕜 X) :
    tensorHom (𝟙 A) (𝟙 D) = 𝟙 (tensor A D) :=
  hom_ext_fiberCLM fun x ↦ by
    rw [fiberCLM_tensorHom, fiberCLM_id, fiberCLM_id, fiberCLM_id]
    exact ContinuousLinearMap.id_kronecker_id

/-- Tensor products of bundle maps compose factorwise. -/
@[reassoc (attr := simp)] theorem tensorHom_comp_tensorHom (f : A ⟶ A') (f' : A' ⟶ A'')
    (g : D ⟶ D') (g' : D' ⟶ D'') :
    tensorHom f g ≫ tensorHom f' g' = tensorHom (f ≫ f') (g ≫ g') :=
  hom_ext_fiberCLM fun x ↦ by
    rw [fiberCLM_comp, fiberCLM_tensorHom, fiberCLM_tensorHom, fiberCLM_tensorHom, fiberCLM_comp,
      fiberCLM_comp]
    exact ContinuousLinearMap.kronecker_comp_kronecker _ _ _ _

/-- The tensor product of bundle maps is additive in the first variable. -/
@[simp] theorem add_tensorHom (f f' : A ⟶ A') (g : D ⟶ D') :
    tensorHom (f + f') g = tensorHom f g + tensorHom f' g :=
  hom_ext_fiberCLM fun x ↦ by
    rw [fiberCLM_add, fiberCLM_tensorHom, fiberCLM_tensorHom, fiberCLM_tensorHom, fiberCLM_add]
    exact ContinuousLinearMap.add_kronecker _ _ _

/-- The tensor product of bundle maps is additive in the second variable. -/
@[simp] theorem tensorHom_add (f : A ⟶ A') (g g' : D ⟶ D') :
    tensorHom f (g + g') = tensorHom f g + tensorHom f g' :=
  hom_ext_fiberCLM fun x ↦ by
    rw [fiberCLM_add, fiberCLM_tensorHom, fiberCLM_tensorHom, fiberCLM_tensorHom, fiberCLM_add]
    exact ContinuousLinearMap.kronecker_add _ _ _

/-- The tensor product with the zero map on the left is zero. -/
@[simp] theorem zero_tensorHom (g : D ⟶ D') : tensorHom (0 : A ⟶ A') g = 0 :=
  hom_ext_fiberCLM fun x ↦ by
    rw [fiberCLM_tensorHom, fiberCLM_zero, fiberCLM_zero]
    exact ContinuousLinearMap.zero_kronecker _

/-- The tensor product with the zero map on the right is zero. -/
@[simp] theorem tensorHom_zero (f : A ⟶ A') : tensorHom f (0 : D ⟶ D') = 0 :=
  hom_ext_fiberCLM fun x ↦ by
    rw [fiberCLM_tensorHom, fiberCLM_zero, fiberCLM_zero]
    exact ContinuousLinearMap.kronecker_zero _

end TensorHom

section Pullback

variable {Y : Type w} [TopologicalSpace Y]

/-- Pullback commutes with tensor products: the pullback of `tensor A D` is the tensor product of
the pullbacks, by the identity on every fibre. -/
noncomputable def pullbackTensorIso (f : C(X, Y)) (A D : FiniteRankAtlas 𝕜 Y) :
    tensor (A.pullback f) (D.pullback f) ≅ (tensor A D).pullback f :=
  isoOfChart (fun x ↦ ContinuousLinearEquiv.refl 𝕜 _) fun z ↦ by
    filter_upwards [(A.pullback f).rank.isLocallyConstant.eventually_eq z,
      (D.pullback f).rank.isLocallyConstant.eventually_eq z] with x hA hD
    rw [chartCLM_pullback, chartCLM_tensor A D hA hD, chartCLM_tensor _ _ hA hD, chartCLM_pullback,
      chartCLM_pullback]
    -- Both sides are the same Kronecker product composed with the identity, between fibre types
    -- that agree only after unfolding `pullback` and `tensor`, so the identities cancel by `rfl`.
    rfl

/-- The comparison `pullbackTensorIso` is the identity on every fibre. -/
@[simp] theorem fiberCLM_pullbackTensorIso_hom (f : C(X, Y)) (A D : FiniteRankAtlas 𝕜 Y)
    (x : X) : (pullbackTensorIso f A D).hom.fiberCLM x = ContinuousLinearMap.id 𝕜 _ :=
  fiberCLM_isoOfChart_hom _ _ x

/-- The inverse comparison `pullbackTensorIso` is the identity on every fibre. -/
@[simp] theorem fiberCLM_pullbackTensorIso_inv (f : C(X, Y)) (A D : FiniteRankAtlas 𝕜 Y)
    (x : X) : (pullbackTensorIso f A D).inv.fiberCLM x = ContinuousLinearMap.id 𝕜 _ :=
  fiberCLM_isoOfChart_inv _ _ x

end Pullback

end TauCeti.FiniteRankAtlas
