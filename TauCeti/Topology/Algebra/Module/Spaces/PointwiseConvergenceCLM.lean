/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

import Mathlib.Analysis.LocallyConvex.ContinuousOfBounded
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Basic facts on the topology of pointwise convergence

Scalar multiplication on `E →SLₚₜ[σ] F` is jointly continuous whenever it is on `F`, since it is
computed pointwise (`PointwiseConvergenceCLM.continuousSMul`). Post-composition evaluates pointwise
as `postcomp E L f x = L (f x)` (`PointwiseConvergenceCLM.postcomp_apply_apply`), and
post-composition by the identity is the identity (`PointwiseConvergenceCLM.postcomp_id`). For a
basis `(e_j)` of a finite-dimensional codomain with coordinate functionals `(c_j)`, every map is
`∑ⱼ e_j (c_j u)` (`PointwiseConvergenceCLM.sum_postcomp_toSpanSingleton_coord`), so it is
determined by its coordinates `c_j ∘ u` (`PointwiseConvergenceCLM.ext_postcomp_coord`), and for
scalar values post-composition by `z ↦ z • c` is multiplication by `c`
(`PointwiseConvergenceCLM.postcomp_toSpanSingleton_eq_smul`). A series `∑ᵢ Tᵢ` of maps into a Banach
space converges in this topology if `‖Tᵢ x‖ ≤ cᵢ q x` with `∑ᵢ cᵢ < ∞` and `q` continuous at `0`
(`PointwiseConvergenceCLM.exists_hasSum_of_norm_apply_le`). For
seminormed codomains, closure in the topology of pointwise convergence is characterized by
simultaneous norm approximation on finite sets of vectors
(`PointwiseConvergenceCLM.mem_closure_iff`,
`ContinuousLinearMap.toPointwiseConvergenceCLM_mem_closure_image_iff_norm`). The canonical map
`ContinuousLinearMap.toPointwiseConvergenceCLM` is bijective
(`ContinuousLinearMap.toPointwiseConvergenceCLM_injective`,
`ContinuousLinearMap.toPointwiseConvergenceCLM_surjective`).
A map lies in the closure of a set of maps in this topology exactly when it is the pointwise limit
along some filter of maps eventually in the set
(`ContinuousLinearMap.toPointwiseConvergenceCLM_mem_closure_image_iff`); since this topology need
not be first countable, nets or filters cannot in general be replaced by sequences here.
Closure membership yields finite-vector approximation witnesses in the set (via
`exists_mem_forall_norm_sub_apply_lt_of_toPointwiseConvergenceCLM_mem_closure_image` in
`ContinuousLinearMap`). Every closed operator-norm ball is closed in the topology of pointwise
convergence (`ContinuousLinearMap.isClosed_image_toPointwiseConvergenceCLM_closedBall`). An
intertwining relation `a ∘L v i = v i ∘L b` passes to a pointwise limit of the maps `v i`
(`ContinuousLinearMap.comp_eq_comp_of_tendsto`); in particular, so do the absorption relations
`v i * b = v i` and `a * v i = v i` (`ContinuousLinearMap.mul_eq_left_of_tendsto`,
`ContinuousLinearMap.mul_eq_right_of_tendsto`).
-/

public section

open Filter Topology

namespace PointwiseConvergenceCLM

/-- Evaluating `PointwiseConvergenceCLM.postcomp` on a map and a vector applies the outer map to
the value. -/
theorem postcomp_apply_apply {𝕜₁ 𝕜₂ 𝕜₃ E F G : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂]
    [NormedField 𝕜₃] {σ : 𝕜₁ →+* 𝕜₂} {τ : 𝕜₂ →+* 𝕜₃} {ρ : 𝕜₁ →+* 𝕜₃} [RingHomCompTriple σ τ ρ]
    [AddCommGroup E] [TopologicalSpace E] [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [Module 𝕜₁ E] [Module 𝕜₂ F] [Module 𝕜₃ G] [ContinuousConstSMul 𝕜₂ F]
    [ContinuousConstSMul 𝕜₃ G] (L : F →SL[τ] G) (f : E →SLₚₜ[σ] F) (x : E) :
    postcomp E L f x = L (f x) :=
  DFunLike.congr_fun (postcomp_apply E L f) x

/-- Post-composition by the identity is the identity. -/
@[simp]
theorem postcomp_id {𝕜₁ 𝕜₂ E F : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂}
    [AddCommGroup E] [TopologicalSpace E] [Module 𝕜₁ E] [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [Module 𝕜₂ F] [ContinuousConstSMul 𝕜₂ F] :
    postcomp E (ContinuousLinearMap.id 𝕜₂ F) = ContinuousLinearMap.id 𝕜₂ (E →SLₚₜ[σ] F) :=
  rfl

variable {𝕜₁ 𝕜₂ M E F : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂}
    [AddCommGroup E] [TopologicalSpace E] [Module 𝕜₁ E] [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [Module 𝕜₂ F] [Monoid M] [TopologicalSpace M]
    [DistribMulAction M F] [SMulCommClass 𝕜₂ M F] [ContinuousSMul M F]

/-- Scalar multiplication is jointly continuous for the topology of pointwise convergence, since
it is computed pointwise. -/
instance continuousSMul : ContinuousSMul M (E →SLₚₜ[σ] F) where
  continuous_smul := continuous_of_continuous_eval fun x ↦
    continuous_fst.smul (((continuous_apply x).comp
      (PointwiseConvergenceCLM.isEmbedding_coeFn σ E F).continuous).comp continuous_snd :
        Continuous fun p : M × (E →SLₚₜ[σ] F) ↦ p.2 x)

/-- An operator `T : E →SLₚₜ[σ] F` lies in the closure of `s` for the topology of pointwise
convergence if and only if for every finite set of vectors `F₀` and every `ε > 0`, some `a ∈ s`
satisfies `‖T v - a v‖ < ε` for all `v ∈ F₀`. -/
theorem mem_closure_iff {𝕜₁ 𝕜₂ E F : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂}
    [AddCommGroup E] [TopologicalSpace E] [Module 𝕜₁ E] [SeminormedAddCommGroup F] [Module 𝕜₂ F]
    {s : Set (E →SLₚₜ[σ] F)} {T : E →SLₚₜ[σ] F} :
    T ∈ closure s ↔ ∀ (F₀ : Finset E) {ε : ℝ}, 0 < ε → ∃ a ∈ s, ∀ v ∈ F₀, ‖T v - a v‖ < ε := by
  rw [mem_closure_iff_nhds_basis
    ((PointwiseConvergenceCLM.hasBasis_nhds_zero_of_basis
      (σ := σ) (E := E) Metric.nhds_basis_ball).nhds_of_zero T)]
  constructor
  · intro h F₀ ε hε
    obtain ⟨a, ha, hball⟩ := h ⟨(F₀ : Set E), ε⟩ ⟨F₀.finite_toSet, hε⟩
    refine ⟨a, ha, fun v hv => ?_⟩
    simpa only [Metric.mem_ball, dist_zero_right, _root_.sub_apply, norm_sub_rev] using hball v hv
  · rintro h ⟨F₀, ε⟩ ⟨hF₀, hε⟩
    classical
    have hF : F₀.Finite := hF₀
    obtain ⟨a, ha, happrox⟩ := h hF.toFinset hε
    refine ⟨a, ha, fun v hv => ?_⟩
    simpa only [Metric.mem_ball, dist_zero_right, _root_.sub_apply, norm_sub_rev] using
      happrox v (hF.mem_toFinset.2 hv)

/-- **Expansion in a basis of the values.** For a basis `(e_j)` of a finite-dimensional `F` with
coordinate functionals `(c_j)`, every `u : E →Lₚₜ[𝕜] F` is the sum `∑ⱼ e_j (c_j u)` of its scalar
coordinates `c_j ∘ u` times the basis vectors. -/
theorem sum_postcomp_toSpanSingleton_coord {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] [Fintype ι] (b : Module.Basis ι 𝕜 F)
    (u : E →Lₚₜ[𝕜] F) :
    ∑ j, postcomp E (ContinuousLinearMap.toSpanSingleton 𝕜 (b j))
      (postcomp E (b.coord j).toContinuousLinearMap u) = u := by
  ext x
  simp only [_root_.sum_apply, postcomp_apply_apply, ContinuousLinearMap.toSpanSingleton_apply]
  exact b.sum_repr (u x)

/-- A map `u : E →Lₚₜ[𝕜] F` into a finite-dimensional space is determined by its scalar coordinates
`c_j ∘ u` in a basis of `F`. -/
theorem ext_postcomp_coord {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [FiniteDimensional 𝕜 F] (b : Module.Basis ι 𝕜 F) {u v : E →Lₚₜ[𝕜] F}
    (h : ∀ j, postcomp E (b.coord j).toContinuousLinearMap u =
      postcomp E (b.coord j).toContinuousLinearMap v) : u = v := by
  have := FiniteDimensional.fintypeBasisIndex b
  rw [← sum_postcomp_toSpanSingleton_coord b u, ← sum_postcomp_toSpanSingleton_coord b v]
  simp only [h]

/-- For scalar-valued maps, post-composition with `z ↦ z • c` is multiplication by `c`. -/
theorem postcomp_toSpanSingleton_eq_smul {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [TopologicalSpace E] [Module 𝕜 E] (c : 𝕜) (u : E →Lₚₜ[𝕜] 𝕜) :
    postcomp E (ContinuousLinearMap.toSpanSingleton 𝕜 c) u = c • u := by
  ext x
  rw [postcomp_apply_apply, ContinuousLinearMap.toSpanSingleton_apply, _root_.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_comm]

/-- **A Weierstrass test for the topology of pointwise convergence.** If `‖Tᵢ x‖ ≤ cᵢ q x` for every
`x`, where `∑ᵢ cᵢ < ∞` and `q` is continuous at `0`, then the series `∑ᵢ Tᵢ` of continuous linear
maps into a Banach space converges pointwise to a continuous linear map. -/
theorem exists_hasSum_of_norm_apply_le {𝕜₁ 𝕜₂ E F ι : Type*} [NontriviallyNormedField 𝕜₁]
    [NormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂} [RingHomIsometric σ] [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Module 𝕜₁ E] [ContinuousSMul 𝕜₁ E] [NormedAddCommGroup F]
    [NormedSpace 𝕜₂ F] [CompleteSpace F] {T : ι → E →SLₚₜ[σ] F} {c : ι → ℝ} (hc : Summable c)
    {q : E → ℝ} (hq : ContinuousAt q 0) (hT : ∀ i x, ‖T i x‖ ≤ c i * q x) :
    ∃ v : E →SLₚₜ[σ] F, HasSum T v := by
  have hsum (x : E) : Summable fun i ↦ T i x := .of_norm_bounded (hc.mul_right _) (hT · x)
  let L : E →ₛₗ[σ] F :=
    { toFun x := ∑' i, T i x
      map_add' x y := by simp only [map_add, (hsum x).tsum_add (hsum y)]
      map_smul' a x := by simp only [map_smulₛₗ, (hsum x).tsum_const_smul] }
  -- `L` is bounded on a neighbourhood of `0`, hence continuous.
  have hLb (x : E) : ‖L x‖ ≤ (∑' i, c i) * q x :=
    tsum_of_norm_bounded (hc.hasSum.mul_right _) (hT · x)
  let v : E →SLₚₜ[σ] F := L.clmOfExistsBoundedImage
    ⟨{x | (∑' i, c i) * q x < (∑' i, c i) * q 0 + 1},
      (continuousAt_const.mul hq).eventually_lt_const (lt_add_one _),
      NormedSpace.isVonNBounded_of_isBounded 𝕜₂ <| isBounded_iff_forall_norm_le.2
        ⟨(∑' i, c i) * q 0 + 1, by rintro _ ⟨x, hx, rfl⟩; exact (hLb x).trans hx.le⟩⟩
  refine ⟨v, tendsto_iff_forall_tendsto.2 fun x ↦ ?_⟩
  have hv : v x = ∑' i, T i x := L.clmOfExistsBoundedImage_apply
  simpa [HasSum, hv] using (hsum x).hasSum

end PointwiseConvergenceCLM

/-- Evaluating `toPointwiseConvergenceCLM 𝕜₂ σ E F f` at a vector `x` gives `f x`. -/
theorem ContinuousLinearMap.toPointwiseConvergenceCLM_apply_apply {𝕜₁ 𝕜₂ E F : Type*}
    [NormedField 𝕜₁] [NormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂} [AddCommGroup E] [TopologicalSpace E]
    [Module 𝕜₁ E] [ContinuousSMul 𝕜₁ E] [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [Module 𝕜₂ F] [ContinuousConstSMul 𝕜₂ F]
    (f : E →SL[σ] F) (x : E) :
    toPointwiseConvergenceCLM 𝕜₂ σ E F f x = f x :=
  DFunLike.congr_fun (toPointwiseConvergenceCLM_apply 𝕜₂ σ E F f) x

/-- Passing to the topology of pointwise convergence does not identify distinct maps. -/
theorem ContinuousLinearMap.toPointwiseConvergenceCLM_injective {𝕜₁ 𝕜₂ E F : Type*}
    [NormedField 𝕜₁] [NormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂} [AddCommGroup E] [TopologicalSpace E]
    [Module 𝕜₁ E] [ContinuousSMul 𝕜₁ E] [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [Module 𝕜₂ F] [ContinuousConstSMul 𝕜₂ F] :
    Function.Injective (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜₂ σ E F) :=
  fun _ _ h ↦ ContinuousLinearMap.ext fun v ↦ congrArg (fun T : E →SLₚₜ[σ] F ↦ T v) h

/-- Passing to the topology of pointwise convergence is surjective. -/
theorem ContinuousLinearMap.toPointwiseConvergenceCLM_surjective {𝕜₁ 𝕜₂ E F : Type*}
    [NormedField 𝕜₁] [NormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂} [AddCommGroup E] [TopologicalSpace E]
    [Module 𝕜₁ E] [ContinuousSMul 𝕜₁ E] [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [Module 𝕜₂ F] [ContinuousConstSMul 𝕜₂ F] :
    Function.Surjective (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜₂ σ E F) :=
  -- `toPointwiseConvergenceCLM` is `LinearMap.id` on `ContinuousLinearMap`, and
  -- `UniformConvergenceCLM` is definitionally `ContinuousLinearMap`.
  fun T ↦ ⟨(UniformConvergenceCLM.ofFun σ F {s : Set E | Finite s}).symm T, rfl⟩

/-- A map lies in the closure of a set `s` of maps for the topology of pointwise convergence
exactly when it is the pointwise limit, along some nontrivial filter, of maps eventually in `s`. -/
theorem ContinuousLinearMap.toPointwiseConvergenceCLM_mem_closure_image_iff {𝕜₁ 𝕜₂ E F : Type*}
    [NormedField 𝕜₁] [NormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂} [AddCommGroup E] [TopologicalSpace E]
    [Module 𝕜₁ E] [ContinuousSMul 𝕜₁ E] [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [Module 𝕜₂ F] [ContinuousConstSMul 𝕜₂ F] {s : Set (E →SL[σ] F)}
    {T : E →SL[σ] F} :
    toPointwiseConvergenceCLM 𝕜₂ σ E F T ∈ closure (toPointwiseConvergenceCLM 𝕜₂ σ E F '' s) ↔
      ∃ l : Filter (E →SL[σ] F), l.NeBot ∧ (∀ᶠ A in l, A ∈ s) ∧
        ∀ x, Tendsto (fun A => A x) l (𝓝 (T x)) := by
  set q := toPointwiseConvergenceCLM 𝕜₂ σ E F
  constructor
  · intro h
    -- Pull the neighbourhood filter within `q '' s` back along the bijection `q`.
    refine ⟨comap q (𝓝[q '' s] (q T)),
      (mem_closure_iff_nhdsWithin_neBot.mp h).comap_of_surj fun p => ⟨p, rfl⟩,
      mem_comap.mpr ⟨_, self_mem_nhdsWithin, ?_⟩, fun x => ?_⟩
    · rintro A ⟨B, hB, hBA⟩
      exact toPointwiseConvergenceCLM_injective hBA ▸ hB
    · exact PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp
        (tendsto_comap.mono_right nhdsWithin_le_nhds) x
  · rintro ⟨l, hl, hs, hT⟩
    exact mem_closure_of_tendsto (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr hT)
      (hs.mono fun A hA => ⟨A, hA, rfl⟩)

/-- An operator `T` lies in the pointwise-convergence (strong operator) closure of `s` if and only
if for every finite set of vectors `F₀` and every `ε > 0`, some `a ∈ s` satisfies
`‖T v - a v‖ < ε` for all `v ∈ F₀`. -/
theorem ContinuousLinearMap.toPointwiseConvergenceCLM_mem_closure_image_iff_norm
    {𝕜₁ 𝕜₂ E F : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂} [AddCommGroup E]
    [TopologicalSpace E] [Module 𝕜₁ E] [ContinuousSMul 𝕜₁ E] [SeminormedAddCommGroup F]
    [Module 𝕜₂ F] [ContinuousConstSMul 𝕜₂ F] {s : Set (E →SL[σ] F)} {T : E →SL[σ] F} :
    toPointwiseConvergenceCLM 𝕜₂ σ E F T ∈ closure (toPointwiseConvergenceCLM 𝕜₂ σ E F '' s) ↔
      ∀ (F₀ : Finset E) {ε : ℝ}, 0 < ε → ∃ a ∈ s, ∀ v ∈ F₀, ‖T v - a v‖ < ε := by
  rw [PointwiseConvergenceCLM.mem_closure_iff]
  simp only [Set.exists_mem_image, toPointwiseConvergenceCLM_apply]
  -- `UniformConvergenceCLM.instFunLike` is definitionally `ContinuousLinearMap.funLike`.
  exact Iff.rfl

namespace ContinuousLinearMap

/-- If `x` lies in the strong operator closure of `A`, then for every finite family of vectors `v`
and `ε > 0` there is `a ∈ A` approximating `x` within `ε` on `v`. -/
theorem exists_mem_forall_norm_sub_apply_lt_of_toPointwiseConvergenceCLM_mem_closure_image
    {𝕜₁ 𝕜₂ E F : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂} [AddCommGroup E]
    [TopologicalSpace E] [Module 𝕜₁ E] [ContinuousSMul 𝕜₁ E] [SeminormedAddCommGroup F]
    [Module 𝕜₂ F] [ContinuousConstSMul 𝕜₂ F] {A : Set (E →SL[σ] F)} {x : E →SL[σ] F}
    (hx : toPointwiseConvergenceCLM 𝕜₂ σ E F x ∈
      closure (toPointwiseConvergenceCLM 𝕜₂ σ E F '' A))
    {ι : Type*} [Finite ι] (v : ι → E) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ A, ∀ i, ‖x (v i) - a (v i)‖ < ε := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨a, ha, hlt⟩ :=
    (toPointwiseConvergenceCLM_mem_closure_image_iff_norm.mp hx) (Finset.univ.image v) hε
  exact ⟨a, ha, fun i ↦ hlt (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))⟩

section ClosedBall

variable {𝕜₁ 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂]
  {σ : 𝕜₁ →+* 𝕜₂} [RingHomIsometric σ] [NormedAddCommGroup E] [NormedSpace 𝕜₁ E]
  [NormedAddCommGroup F] [NormedSpace 𝕜₂ F]

/-- Every closed operator-norm ball is closed in the topology of pointwise convergence (the strong
operator topology). Neither space needs completeness. -/
theorem isClosed_image_toPointwiseConvergenceCLM_closedBall (f₀ : E →SL[σ] F) (r : ℝ) :
    IsClosed (toPointwiseConvergenceCLM 𝕜₂ σ E F '' Metric.closedBall f₀ r) := by
  convert (isClosed_image_coe_closedBall f₀ r).preimage
    (PointwiseConvergenceCLM.isEmbedding_coeFn σ E F).continuous using 1
  ext T
  simp only [Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, funext fun x ↦ toPointwiseConvergenceCLM_apply_apply f x⟩
  · rintro ⟨f, hf, hT⟩
    obtain ⟨g, rfl⟩ := toPointwiseConvergenceCLM_surjective T
    refine ⟨f, hf, congrArg (toPointwiseConvergenceCLM 𝕜₂ σ E F) (ext fun x ↦ ?_)⟩
    exact (congrFun hT x).trans (toPointwiseConvergenceCLM_apply_apply g x)

end ClosedBall

/-- An intertwining relation `a ∘L v i = v i ∘L b` along a filter passes to a pointwise limit `w`
of the maps `v i`: `a ∘L w = w ∘L b`. -/
theorem comp_eq_comp_of_tendsto {R E F ι : Type*} [Semiring R] [TopologicalSpace E]
    [AddCommMonoid E] [Module R E] [TopologicalSpace F] [T2Space F] [AddCommMonoid F]
    [Module R F] {l : Filter ι} [l.NeBot] {v : ι → E →L[R] F} {w : E →L[R] F} {a : F →L[R] F}
    {b : E →L[R] E} (hw : ∀ x, Tendsto (fun i ↦ v i x) l (𝓝 (w x)))
    (h : ∀ i, a ∘L v i = v i ∘L b) : a ∘L w = w ∘L b := by
  ext x
  refine tendsto_nhds_unique ((a.continuous.tendsto _).comp (hw x)) ?_
  simpa only [Function.comp_def, ← comp_apply, h] using hw (b x)

section Absorption

variable {R E ι : Type*} [Semiring R] [TopologicalSpace E] [T2Space E] [AddCommMonoid E]
  [Module R E] {l : Filter ι} [l.NeBot] {v : ι → E →L[R] E} {w : E →L[R] E}

/-- If `v i * b = v i` for every `i`, then a pointwise limit `w` of the maps `v i` satisfies
`w * b = w`. -/
theorem mul_eq_left_of_tendsto {b : E →L[R] E} (hw : ∀ x, Tendsto (fun i ↦ v i x) l (𝓝 (w x)))
    (h : ∀ i, v i * b = v i) : w * b = w := by
  have := comp_eq_comp_of_tendsto hw (a := .id R E) (b := b) fun i ↦ by rw [id_comp, ← mul_def, h]
  rw [id_comp, ← mul_def] at this
  exact this.symm

/-- If `a * v i = v i` for every `i`, then a pointwise limit `w` of the maps `v i` satisfies
`a * w = w`. -/
theorem mul_eq_right_of_tendsto {a : E →L[R] E} (hw : ∀ x, Tendsto (fun i ↦ v i x) l (𝓝 (w x)))
    (h : ∀ i, a * v i = v i) : a * w = w := by
  have := comp_eq_comp_of_tendsto hw (a := a) (b := .id R E) fun i ↦ by rw [comp_id, ← mul_def, h]
  rwa [comp_id, ← mul_def] at this

end Absorption

end ContinuousLinearMap
