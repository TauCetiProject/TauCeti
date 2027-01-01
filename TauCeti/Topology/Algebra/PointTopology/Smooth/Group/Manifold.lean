/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Topology.Algebra.WithConv
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Topology.Algebra.PointTopology.AnalyticChart
public import TauCeti.Topology.Algebra.PointTopology.Group
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Algebra.AlgebraicGroup.Tangent.BaseChange
import TauCeti.Algebra.Coalgebra.Convolution.Points
import TauCeti.Topology.Algebra.PointTopology.Smooth.Chart

/-!
# The analytic Lie group of points of a smooth affine group

Let `k` be a field, `G = Spec H` a smooth affine group over `k`, and `K` a complete nontrivially
normed field that is a `k`-algebra, for instance a completion of a number field `k`. The group
`G(K) = WithConv (H →ₐ[k] K)`, with its point topology, is an analytic Lie group over `K` of
dimension `d`, the dimension of the cotangent space of `G` at the identity.

The atlas consists of all analytic charts in the sense of `TauCeti.PointTopology.IsAnalyticChart`
with values in `K^d`, so it involves no choice, neither of coordinates nor of an embedding of `G`
in a general linear group. At the identity such a chart is given by smooth local parameters, and
left translations carry it to the other points.

The manifold structure is determined by the evaluations `x ↦ x h`, for `h ∈ H`: a map from a
manifold to `G(K)` is `C^r` exactly when its composite with every evaluation is
(`TauCeti.PointTopology.contMDiffAt_iff_ofConv`). This is stated over every field of scalars `𝕜`
over which `K` is a normed algebra. For `𝕜 = ℝ` it describes the smooth maps to the real Lie group
underlying `G(K)`, for `K = ℝ` or `ℂ`.

## Main definitions

* `TauCeti.PointTopology.ModelSpace`: the model space `K^d`.
* `TauCeti.PointTopology.instChartedSpaceWithConv`: the atlas of analytic charts on `G(K)`.

## Main results

* `TauCeti.PointTopology.exists_isAnalyticChart`: every point of `G(K)` has an analytic chart with
  values in `K^d`.
* `TauCeti.PointTopology.contMDiffAt_iff_ofConv`, `TauCeti.PointTopology.contMDiff_iff_ofConv`:
  smoothness of a map to `G(K)` is tested on evaluations.
* `TauCeti.PointTopology.instLieGroupWithConv`: `G(K)` is an analytic Lie group over `K`. Over a
  nontrivially normed field over which `K` is a normed algebra, it is an analytic Lie group by
  `LieGroup.restrictScalars_self`.
* `TauCeti.PointTopology.eventually_continuousAt_of_analyticAt_ofConv`: a family of points with
  analytic evaluations at a parameter is continuous near it.
* `BialgHom.contMDiff_mapDomain`: homomorphisms of smooth affine groups are analytic on points.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  §4, p. 11.
* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, §3.1.
-/

public section

open Coalgebra Filter Topology WithConv

open scoped ContDiff Manifold TensorProduct TauCeti.PointTopology

namespace TauCeti.PointTopology

/-! ### Translates of analytic charts -/

section Translation

variable {k H K E : Type*} [CommSemiring k] [CommRing H] [HopfAlgebra k H]
  [NontriviallyNormedField K] [Algebra k K] [NormedAddCommGroup E] [NormedSpace K E]

/-- A left translate of an analytic chart on the points of an affine group is an analytic chart. -/
theorem IsAnalyticChart.mulLeft_trans {e : OpenPartialHomeomorph (WithConv (H →ₐ[k] K)) E}
    (he : IsAnalyticChart ((WithConv.homeomorph _).symm.toOpenPartialHomeomorph.trans e))
    (g : WithConv (H →ₐ[k] K)) :
    IsAnalyticChart ((WithConv.homeomorph _).symm.toOpenPartialHomeomorph.trans
      ((Homeomorph.mulLeft g).toOpenPartialHomeomorph.trans e)) := by
  -- the value of `g * x` at `h` is a linear combination of values of `x`, with coefficients
  -- the values of `g`
  have key (g : WithConv (H →ₐ[k] K)) (h : H) : ∃ c : H →₀ K, ∀ x : WithConv (H →ₐ[k] K),
      (g * x).ofConv h = Finsupp.linearCombination K x.ofConv c := by
    refine ⟨∑ i ∈ (ℛ k h).index, .single ((ℛ k h).right i) (g.ofConv ((ℛ k h).left i)),
      fun x ↦ ?_⟩
    simp [AlgHom.convMul_apply_eq_sum _ _ (ℛ k h)]
  let c : WithConv (H →ₐ[k] K) ≃ₜ (H →ₐ[k] K) := WithConv.homeomorph _
  convert he.homeomorph_trans ((c.symm.trans (Homeomorph.mulLeft g)).trans c)
    (fun h ↦ (key g h).imp fun _ hc x ↦ by simpa [c] using hc (toConv x))
    (fun h ↦ (key g⁻¹ h).imp fun _ hc x ↦ by
      simpa [c, Homeomorph.mulLeft_symm] using hc (toConv x)) using 1
  ext x <;> simp [c]

end Translation

/-! ### Analytic charts at every point -/

variable (k H K : Type*) [Field k] [CommRing H] [HopfAlgebra k H]

/-- The space `K^d` on which the group of `K`-points of the affine group `Spec H` over `k` is
modelled, for `d` the dimension of the cotangent space of `Spec H` at the identity. -/
abbrev ModelSpace : Type _ :=
  Fin (Module.finrank k (Bialgebra.CotangentSpace k H)) → K

variable {k H K} [NontriviallyNormedField K] [CompleteSpace K] [Algebra k K] [Algebra.Smooth k H]

/-- **Every point of a smooth affine group has an analytic chart** with values in `K^d`, for `d` the
dimension of the cotangent space at the identity. -/
theorem exists_isAnalyticChart (x : WithConv (H →ₐ[k] K)) :
    ∃ e : OpenPartialHomeomorph (WithConv (H →ₐ[k] K)) (ModelSpace k H K), x ∈ e.source ∧
      IsAnalyticChart ((WithConv.homeomorph _).symm.toOpenPartialHomeomorph.trans e) := by
  -- a chart at the identity of the base change to `K`
  obtain ⟨e, -, -, he, -, -, -, hea⟩ :=
    Algebra.Smooth.exists_openPartialHomeomorph_points (_root_.Bialgebra.counitAlgHom K (K ⊗[k] H))
  have hd : Module.finrank K (Bialgebra.CotangentSpace K (K ⊗[k] H)) =
      Module.finrank k (Bialgebra.CotangentSpace k H) := by
    rw [← (Bialgebra.cotangentSpaceBaseChangeEquiv k K H).finrank_eq, Module.finrank_baseChange]
  let c : WithConv (H →ₐ[k] K) ≃ₜ (H →ₐ[k] K) := WithConv.homeomorph _
  let e₁ := c.toOpenPartialHomeomorph.trans
    ((baseChangeHomeomorph k K H K).symm.toOpenPartialHomeomorph.trans
      (e.transHomeomorph (ContinuousLinearEquiv.piCongrLeft K (fun _ ↦ K)
        (finCongr hd)).toHomeomorph))
  have he₁ : IsAnalyticChart (c.symm.toOpenPartialHomeomorph.trans e₁) := by
    convert (hea.transHomeomorph_continuousLinearEquiv
      (.piCongrLeft K (fun _ ↦ K) (finCongr hd))).baseChangeHomeomorph_symm_trans using 1
    ext y <;> simp [e₁]
  refine ⟨_, ?_, he₁.mulLeft_trans x⁻¹⟩
  have h1 : (baseChangeHomeomorph k K H K).symm (1 : WithConv (H →ₐ[k] K)).ofConv =
      _root_.Bialgebra.counitAlgHom K (K ⊗[k] H) := by
    rw [Homeomorph.symm_apply_eq]
    ext h
    simp [Algebra.algebraMap_eq_smul_one]
  simpa [e₁, c, h1] using he

/-! ### The manifold structure -/

/-- **The atlas of analytic charts.** The `K`-points of a smooth affine group over `k` are a charted
space modelled on `K^d`, whose atlas consists of all analytic charts. -/
noncomputable instance instChartedSpaceWithConv :
    ChartedSpace (ModelSpace k H K) (WithConv (H →ₐ[k] K)) where
  atlas := {e | IsAnalyticChart
    ((WithConv.homeomorph _).symm.toOpenPartialHomeomorph.trans e)}
  chartAt x := (exists_isAnalyticChart x).choose
  mem_chart_source x := (exists_isAnalyticChart x).choose_spec.1
  chart_mem_atlas x := (exists_isAnalyticChart x).choose_spec.2

/-- The atlas on the points of a smooth affine group consists of the analytic charts. -/
theorem mem_atlas_withConv_iff
    {e : OpenPartialHomeomorph (WithConv (H →ₐ[k] K)) (ModelSpace k H K)} :
    e ∈ atlas (ModelSpace k H K) (WithConv (H →ₐ[k] K)) ↔
      IsAnalyticChart ((WithConv.homeomorph _).symm.toOpenPartialHomeomorph.trans e) :=
  Iff.rfl

/-- The inverse of a chart in the atlas has analytic evaluations. -/
theorem analyticAt_symm_ofConv_apply
    {e : OpenPartialHomeomorph (WithConv (H →ₐ[k] K)) (ModelSpace k H K)}
    (he : e ∈ atlas (ModelSpace k H K) (WithConv (H →ₐ[k] K))) {w : ModelSpace k H K}
    (hw : w ∈ e.target) (h : H) : AnalyticAt K (fun z ↦ (e.symm z).ofConv h) w := by
  simpa using (mem_atlas_withConv_iff.1 he).analyticAt_symm_apply (w := w) (by simpa using hw) h

section Evaluation

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 K]

variable {E P M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace P]
  {I : ModelWithCorners 𝕜 E P} [TopologicalSpace M] [ChartedSpace P M] {r : ℕ∞ω}
  {f : M → WithConv (H →ₐ[k] K)} {x : M}

/-- Evaluation of points at an element of `H` is analytic. -/
theorem contMDiff_ofConv_apply (h : H) :
    ContMDiff 𝓘(𝕜, ModelSpace k H K) 𝓘(𝕜, K) r fun x : WithConv (H →ₐ[k] K) ↦ x.ofConv h := by
  intro x
  rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ,
    contMDiffAt_iff_contDiffAt]
  have he := mem_atlas_withConv_iff.1 (chart_mem_atlas (ModelSpace k H K) x)
  refine (((he.analyticAt_symm_apply (w := chartAt (ModelSpace k H K) x x) (by simp) h
    ).restrictScalars (𝕜 := 𝕜)).contDiffAt.congr_of_eventuallyEq (.of_forall fun w ↦ ?_))
  simp

variable {𝕜}

/-- **Smoothness is tested on evaluations.** A map from a manifold to the points of a smooth affine
group is `C^r` at `x` if and only if its composite with the evaluation at every `h ∈ H` is. -/
theorem contMDiffAt_iff_ofConv :
    ContMDiffAt I 𝓘(𝕜, ModelSpace k H K) r f x ↔
      ∀ h, ContMDiffAt I 𝓘(𝕜, K) r (fun y ↦ (f y).ofConv h) x := by
  refine ⟨fun hf h ↦ (contMDiff_ofConv_apply 𝕜 h _).comp x hf, fun hf ↦ ?_⟩
  have hc : ContinuousAt f x := (isHomeomorph_ofConv (k := k)).isInducing.continuousAt_iff.2
    (continuousAt_iff.2 fun h ↦ (hf h).continuousAt)
  refine contMDiffAt_iff_target.2 ⟨hc, ?_⟩
  -- the chart at `f x` is an analytic function `Φ` of finitely many evaluations
  obtain ⟨ι, _, a, Φ, hΦ, he⟩ := (mem_atlas_withConv_iff.1
    (chart_mem_atlas (ModelSpace k H K) (f x))).exists_eventually_eq (x := (f x).ofConv) (by simp)
  refine ((hΦ.restrictScalars (𝕜 := 𝕜)).contDiffAt.contMDiffAt.comp x
    (contMDiffAt_pi_module_iff.2 fun i ↦ hf (a i))).congr_of_eventuallyEq ?_
  filter_upwards [((isHomeomorph_ofConv (k := k)).continuous.continuousAt.comp hc).eventually he]
    with y hy
  simpa using hy

/-- **Smoothness is tested on evaluations.** A map from a manifold to the points of a smooth affine
group is `C^r` if and only if its composite with the evaluation at every `h ∈ H` is. -/
theorem contMDiff_iff_ofConv :
    ContMDiff I 𝓘(𝕜, ModelSpace k H K) r f ↔
      ∀ h, ContMDiff I 𝓘(𝕜, K) r fun y ↦ (f y).ofConv h :=
  ⟨fun hf h x ↦ contMDiffAt_iff_ofConv.1 (hf x) h,
    fun hf x ↦ contMDiffAt_iff_ofConv.2 fun h ↦ hf h x⟩

end Evaluation

/-! ### The Lie group structure -/

/-- **The analytic Lie group of points.** The `K`-points of a smooth affine group over `k` are an
analytic Lie group over `K`, modelled on `K^d`. For a nontrivially normed field `𝕜` over which `K`
is a normed algebra, they are a Lie group over `𝕜` by `LieGroup.restrictScalars_self`; for example,
the complex points are a real Lie group. -/
instance instLieGroupWithConv :
    LieGroup 𝓘(K, ModelSpace k H K) ω (WithConv (H →ₐ[k] K)) where
  toIsManifold := by
    refine isManifold_of_contDiffOn _ ω _ fun e e' he he' ↦ ?_
    simp only [mfld_simps]
    refine fun w hw ↦ (((mem_atlas_withConv_iff.1 he).analyticAt_symm_trans
      (mem_atlas_withConv_iff.1 he') (w := w) ?_).contDiffAt.congr_of_eventuallyEq
        (.of_forall fun w ↦ ?_)).contDiffWithinAt <;>
      simp_all
  contMDiff_mul := contMDiff_iff_ofConv.2 fun h ↦ by
    simp_rw [AlgHom.convMul_apply_eq_sum _ _ (ℛ k h)]
    exact contMDiff_finsetSum fun i _ ↦ ((contMDiff_ofConv_apply K _).comp contMDiff_fst).mul
      ((contMDiff_ofConv_apply K _).comp contMDiff_snd)
  contMDiff_inv := contMDiff_iff_ofConv.2 fun h ↦ by
    simp_rw [WithConv.algHom_inv_apply]
    exact contMDiff_ofConv_apply K _

/-- A map from a normed space to the points of a smooth affine group whose evaluations are analytic
at `x` is continuous near `x`. Each evaluation is continuous on a neighbourhood of `x`, but there
may be infinitely many of them; the charts reduce the statement to finitely many. -/
theorem eventually_continuousAt_of_analyticAt_ofConv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace K E] {ψ : E → WithConv (H →ₐ[k] K)} {x : E}
    (hψ : ∀ h, AnalyticAt K (fun z ↦ (ψ z).ofConv h) x) : ∀ᶠ z in 𝓝 x, ContinuousAt ψ z := by
  have h : ContMDiffAt 𝓘(K, E) 𝓘(K, ModelSpace k H K) ω ψ x :=
    contMDiffAt_iff_ofConv.2 fun h ↦ (hψ h).contDiffAt.contMDiffAt
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h] with z hz using hz.continuousAt

end TauCeti.PointTopology

open TauCeti.PointTopology in
/-- **Homomorphisms of smooth affine groups are analytic on points**, over every field of scalars
over which `K` is a normed algebra. -/
theorem BialgHom.contMDiff_mapDomain (𝕜 : Type*) {k K H₁ H₂ : Type*} [Field k]
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField K] [NormedAlgebra 𝕜 K] [CompleteSpace K]
    [Algebra k K] [CommRing H₁] [HopfAlgebra k H₁] [Algebra.Smooth k H₁] [CommRing H₂]
    [HopfAlgebra k H₂] [Algebra.Smooth k H₂] {r : ℕ∞ω} (φ : H₁ →ₐc[k] H₂) :
    ContMDiff 𝓘(𝕜, ModelSpace k H₂ K) 𝓘(𝕜, ModelSpace k H₁ K) r (mapDomain (A := K) φ) :=
  contMDiff_iff_ofConv.2 fun h ↦ by
    simpa using contMDiff_ofConv_apply 𝕜 (φ h)
