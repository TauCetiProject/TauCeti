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
a tensor product is the tensor product of the pullbacks (`FiniteRankAtlas.pullbackTensorIso`), and
trivial bundles multiply their ranks (`FiniteRankAtlas.tensorTrivialIso`).
Ranks need not be bounded, the base is an arbitrary topological space, and the scalar field need
not be complete.

## Main definitions

* `FiniteRankAtlas.tensor`: the tensor product of two atlases.
* `FiniteRankAtlas.tensorHom`: the tensor product of two bundle maps.
* `FiniteRankAtlas.pullbackTensorIso`: pullback commutes with tensor products.
* `FiniteRankAtlas.tensorTrivialIso`: the tensor product of the trivial atlases of ranks `r` and
  `s` is the trivial atlas of rank `r * s`.

## Main results

* `FiniteRankAtlas.chartCLM_tensor`, `FiniteRankAtlas.chartSymmCLM_tensor` and
  `FiniteRankAtlas.chartBaseSet_tensor`: the charts of a tensor product.
* `FiniteRankAtlas.pullbackTensorIso_hom_comp_pullbackMap_tensorTrivialIso`: the identification of a
  tensor product of trivial atlases with a trivial atlas is compatible with pullbacks.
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
  charts := combineStratumCore (mul_apply A.rank D.rank)
    FiniteRankBundleCore.tensor FiniteRankBundleCore.rank_tensor
  indexAt_eq := indexAt_combineStratumCore _ _ _

/-- The rank of a tensor product is the product of the ranks. -/
@[simp] theorem rank_tensor (A D : FiniteRankAtlas 𝕜 X) :
    (tensor A D).rank = A.rank * D.rank := (rfl)

/-- The chart domains of a tensor product are the intersections of the chart domains of the
factors. -/
@[simp] theorem chartBaseSet_tensor (A D : FiniteRankAtlas 𝕜 X) (z : X) :
    (tensor A D).chartBaseSet z = A.chartBaseSet z ∩ D.chartBaseSet z :=
  (chartBaseSet_def _ z).trans (image_baseSet_combineStratumCore
    (mul_apply A.rank D.rank) FiniteRankBundleCore.tensor
    FiniteRankBundleCore.rank_tensor (fun _ _ _ ↦ rfl) z)

/-- Over points where both factors have the ranks they have at `z`, the transitions of the tensor
core are the Kronecker products of the transitions of the factors. -/
private theorem coordChange_tensor_charts (A D : FiniteRankAtlas 𝕜 X) {z i j y : X}
    (hi : A.rank i = A.rank z ∧ D.rank i = D.rank z)
    (hj : A.rank j = A.rank z ∧ D.rank j = D.rank z)
    (hy : A.rank y = A.rank z ∧ D.rank y = D.rank z) :
    ((tensor A D).charts ((tensor A D).rank z)).coordChange ⟨i, congrArg₂ (· * ·) hi.1 hi.2⟩
        ⟨j, congrArg₂ (· * ·) hj.1 hj.2⟩ ⟨y, congrArg₂ (· * ·) hy.1 hy.2⟩ =
      ((A.charts (A.rank z)).coordChange ⟨i, hi.1⟩ ⟨j, hj.1⟩ ⟨y, hy.1⟩).kronecker
        ((D.charts (D.rank z)).coordChange ⟨i, hi.2⟩ ⟨j, hj.2⟩ ⟨y, hy.2⟩) := by
  have hr := mul_apply A.rank D.rank
  have hw {w : X} (h : A.rank w = A.rank z ∧ D.rank w = D.rank z) :
      rankSplit hr ((tensor A D).rank z) ⟨w, congrArg₂ (· * ·) h.1 h.2⟩ =
        ⟨(A.rank z, D.rank z), rfl⟩ :=
    Subtype.ext ((coe_rankSplit _ _ _).trans (Prod.ext h.1 h.2))
  have hincl {w : X} (h : A.rank w = A.rank z ∧ D.rank w = D.rank z) :
      rankInclusion hr _ _ ⟨_, hw h⟩ = ⟨w, h⟩ :=
    Subtype.ext (coe_rankInclusion_apply _ _ _ _)
  refine (coordChange_combineStratumCore hr FiniteRankBundleCore.tensor
    FiniteRankBundleCore.rank_tensor _ _ ⟨_, hw hi⟩ ⟨_, hw hj⟩ ⟨_, hw hy⟩).trans ?_
  rw [FiniteRankBundleCore.coordChange_tensor, FiniteRankBundleCore.coordChange_pullback,
    FiniteRankBundleCore.coordChange_pullback]
  refine ContinuousLinearMap.ext fun v ↦ funext fun k ↦ ?_
  simp only [ContinuousMap.comp_apply, hincl hi, hincl hj, hincl hy, stratumPairFst_apply,
    stratumPairSnd_apply, core_stratumCore]
  -- On the piece of `z` the model is transported along `finCongr` of an equation between two
  -- ranks that agree only after unfolding the rank of `FiniteRankBundleCore.tensor`, so `rw` and
  -- `simp` cannot rewrite inside the transport. Read pointwise, it reindexes along `Fin.cast`,
  -- which is the identity.
  refine (congrFun (ContinuousLinearEquiv.arrowCongr_apply _ _ _ v) k).trans ?_
  refine (ContinuousLinearEquiv.piCongrLeft_finCongr_apply _ _ k).trans ?_
  exact (congrFun (congrArg _ (funext fun i ↦ congrArg v (Fin.cast_eq_self i))) _).trans
    (congrArg _ (Fin.cast_eq_self k))

end Construction

/-- Reindexing the fibre of a tensor product along ranks `m * n` is the Kronecker product of the
reindexings of the fibres of the factors along `m` and `n`. -/
theorem coe_stratumFiberEquiv_tensor (A D : FiniteRankAtlas 𝕜 X) {x : X} {m n : ℕ}
    (hA : A.rank x = m) (hD : D.rank x = n) :
    ((tensor A D).stratumFiberEquiv (congrArg₂ (· * ·) hA hD) :
        (tensor A D).Fiber x →L[𝕜] (Fin (m * n) → 𝕜)) =
      (A.stratumFiberEquiv hA : A.Fiber x →L[𝕜] (Fin m → 𝕜)).kronecker
        (D.stratumFiberEquiv hD : D.Fiber x →L[𝕜] (Fin n → 𝕜)) := by
  refine ContinuousLinearMap.ext fun v ↦ funext fun k ↦ ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv (m := m) (n := n)).surjective k
  refine (((tensor A D).stratumFiberEquiv_apply _ v _).trans ?_).trans
    (ContinuousLinearMap.kronecker_apply _ _ v i j).symm
  simp only [ContinuousLinearEquiv.coe_coe, stratumFiberEquiv_apply]
  -- Both sides read `v` at the index of the pair `(i, j)`.
  exact congrArg v (Fin.ext (by simp [hD]))

/-- Reindexing coordinates back to the fibre of a tensor product is the Kronecker product of the
reindexings back to the fibres of the factors. -/
theorem coe_stratumFiberEquiv_symm_tensor (A D : FiniteRankAtlas 𝕜 X) {x : X} {m n : ℕ}
    (hA : A.rank x = m) (hD : D.rank x = n) :
    (((tensor A D).stratumFiberEquiv (congrArg₂ (· * ·) hA hD)).symm :
        (Fin (m * n) → 𝕜) →L[𝕜] (tensor A D).Fiber x) =
      ((A.stratumFiberEquiv hA).symm : (Fin m → 𝕜) →L[𝕜] A.Fiber x).kronecker
        ((D.stratumFiberEquiv hD).symm : (Fin n → 𝕜) →L[𝕜] D.Fiber x) := by
  refine ContinuousLinearMap.ext fun v ↦ funext fun k ↦ ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv (m := A.rank x) (n := D.rank x)).surjective k
  refine (((tensor A D).stratumFiberEquiv_symm_apply _ v _).trans ?_).trans
    (ContinuousLinearMap.kronecker_apply _ _ v i j).symm
  simp only [ContinuousLinearEquiv.coe_coe, stratumFiberEquiv_symm_apply]
  -- Both sides read `v` at the index of the pair `(i, j)`.
  exact congrArg v (Fin.ext (by simp [hD]))

/-- **Charts of a tensor product.** Over a point where both factors have the ranks they have at
`z`, the coordinates in the chart of `tensor A D` centred at `z` are the Kronecker products of the
coordinates of the factors. -/
theorem chartCLM_tensor (A D : FiniteRankAtlas 𝕜 X) {z x : X} (hA : A.rank x = A.rank z)
    (hD : D.rank x = D.rank z) :
    (tensor A D).chartCLM z x = (A.chartCLM z x).kronecker (D.chartCLM z x) := by
  rw [chartCLM_of_rank_eq (A := tensor A D) (congrArg₂ (· * ·) hA hD), chartCLM_of_rank_eq hA,
    chartCLM_of_rank_eq hD, ← ContinuousLinearMap.kronecker_comp_kronecker,
    coordChange_tensor_charts A D ⟨hA, hD⟩ ⟨rfl, rfl⟩ ⟨hA, hD⟩, coe_stratumFiberEquiv_tensor]

/-- **Inverse charts of a tensor product.** Over a point where both factors have the ranks they
have at `z`, the inverse chart coordinates of `tensor A D` centred at `z` are the Kronecker
products of the inverse chart coordinates of the factors. -/
theorem chartSymmCLM_tensor (A D : FiniteRankAtlas 𝕜 X) {z x : X} (hA : A.rank x = A.rank z)
    (hD : D.rank x = D.rank z) :
    (tensor A D).chartSymmCLM z x = (A.chartSymmCLM z x).kronecker (D.chartSymmCLM z x) := by
  rw [chartSymmCLM_of_rank_eq (A := tensor A D) (congrArg₂ (· * ·) hA hD),
    chartSymmCLM_of_rank_eq hA, chartSymmCLM_of_rank_eq hD,
    ← ContinuousLinearMap.kronecker_comp_kronecker,
    coordChange_tensor_charts A D ⟨rfl, rfl⟩ ⟨hA, hD⟩ ⟨hA, hD⟩, coe_stratumFiberEquiv_symm_tensor]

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
    -- The identities cancel between fibre types that agree after unfolding `pullback`.
    exact (ContinuousLinearMap.comp_id _).trans (ContinuousLinearMap.id_comp _).symm

/-- The comparison `pullbackTensorIso` is the identity on every fibre. -/
@[simp] theorem fiberCLM_pullbackTensorIso_hom (f : C(X, Y)) (A D : FiniteRankAtlas 𝕜 Y)
    (x : X) : (pullbackTensorIso f A D).hom.fiberCLM x = ContinuousLinearMap.id 𝕜 _ :=
  fiberCLM_isoOfChart_hom _ _ x

/-- The inverse comparison `pullbackTensorIso` is the identity on every fibre. -/
@[simp] theorem fiberCLM_pullbackTensorIso_inv (f : C(X, Y)) (A D : FiniteRankAtlas 𝕜 Y)
    (x : X) : (pullbackTensorIso f A D).inv.fiberCLM x = ContinuousLinearMap.id 𝕜 _ :=
  fiberCLM_isoOfChart_inv _ _ x

end Pullback

section Trivial

/-- The tensor product of the trivial atlases of ranks `r` and `s` is the trivial atlas of rank
`r * s`, by the identity on every fibre: both fibres over `x` are `Fin (r x * s x) → 𝕜`. -/
noncomputable def tensorTrivialIso (r s : LocallyConstant X ℕ) :
    tensor (trivial 𝕜 X r) (trivial 𝕜 X s) ≅ trivial 𝕜 X (r * s) :=
  -- The two fibres over `x` agree after unfolding `(r * s) x` to `r x * s x`.
  isoOfChart (fun x ↦ ContinuousLinearEquiv.refl 𝕜 _) fun z ↦ by
    filter_upwards [r.isLocallyConstant.eventually_eq z, s.isLocallyConstant.eventually_eq z]
      with x (hr : r x = r z) (hs : s x = s z)
    have hrs : (r * s) x = (r * s) z := congrArg₂ (· * ·) hr hs
    -- Both charts only reindex the common fibre `Fin (r x * s x) → 𝕜` along `Fin.cast`.
    have hT : (tensor (trivial 𝕜 X r) (trivial 𝕜 X s)).chartCLM z x =
        ((tensor (trivial 𝕜 X r) (trivial 𝕜 X s)).stratumFiberEquiv hrs :
          (tensor (trivial 𝕜 X r) (trivial 𝕜 X s)).Fiber x →L[𝕜] (Fin (r z * s z) → 𝕜)) := by
      rw [chartCLM_tensor _ _ hr hs, chartCLM_trivial r hr, chartCLM_trivial s hs]
      exact (coe_stratumFiberEquiv_tensor _ _ hr hs).symm
    exact ContinuousLinearMap.ext fun v ↦ funext fun k ↦
      ((congrArg (fun T ↦ T v k) (chartCLM_trivial (r * s) hrs)).trans
        (stratumFiberEquiv_apply (trivial 𝕜 X (r * s)) hrs v k)).trans
      ((congrArg (fun T ↦ T v k) hT).trans (stratumFiberEquiv_apply _ hrs v k)).symm

/-- The comparison `tensorTrivialIso` is the identity on every fibre. -/
@[simp] theorem fiberCLM_tensorTrivialIso_hom (r s : LocallyConstant X ℕ) (x : X) :
    (tensorTrivialIso (𝕜 := 𝕜) r s).hom.fiberCLM x = ContinuousLinearMap.id 𝕜 _ :=
  fiberCLM_isoOfChart_hom _ _ x

/-- The inverse comparison `tensorTrivialIso` is the identity on every fibre. -/
@[simp] theorem fiberCLM_tensorTrivialIso_inv (r s : LocallyConstant X ℕ) (x : X) :
    (tensorTrivialIso (𝕜 := 𝕜) r s).inv.fiberCLM x = ContinuousLinearMap.id 𝕜 _ :=
  fiberCLM_isoOfChart_inv _ _ x

/-- The identification of a tensor product of trivial bundles with a trivial bundle is compatible
with pullbacks. -/
theorem pullbackTensorIso_hom_comp_pullbackMap_tensorTrivialIso {Y : Type w}
    [TopologicalSpace Y] (f : C(X, Y)) (r s : LocallyConstant Y ℕ) :
    (pullbackTensorIso (𝕜 := 𝕜) f (trivial 𝕜 Y r) (trivial 𝕜 Y s)).hom ≫
        pullbackMap f (tensorTrivialIso r s).hom =
      (tensorTrivialIso (r.comap f) (s.comap f)).hom := by
  refine hom_ext_fiberCLM fun x ↦ (fiberCLM_comp _ _ x).trans ?_
  -- All three maps are identities, on fibres that agree after unfolding `pullback` and `trivial`.
  refine (congrArg₂ ContinuousLinearMap.comp ((fiberCLM_pullbackMap f _ x).trans
    (fiberCLM_tensorTrivialIso_hom r s (f x))) (fiberCLM_pullbackTensorIso_hom f _ _ x)).trans ?_
  exact (ContinuousLinearMap.id_comp _).trans (fiberCLM_tensorTrivialIso_hom _ _ x).symm

end Trivial

end TauCeti.FiniteRankAtlas
