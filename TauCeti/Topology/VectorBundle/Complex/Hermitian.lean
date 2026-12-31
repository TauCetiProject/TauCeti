/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.Structure
public import Mathlib.Topology.VectorBundle.Riemannian
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace

/-!
# The Hermitian fibre metric of the complex bundle of a complex structure

Let `V` be a real vector bundle whose fibres carry inner products, and let `J` be a continuous
complex structure on `V` (`TauCeti.Bundle.ContinuousComplexStructure`), so that the fibres of `V`
with `J` as multiplication by `i` form the complex vector bundle `J.Fiber`. The inner product of
`V` need not make `J` orthogonal, but its average over `J`,

`⟪u, v⟫_J = (⟪u, v⟫ + ⟪J u, J v⟫) / 2`,

does: since `J² = -1`, `⟪J u, J v⟫_J = ⟪u, v⟫_J`. This file makes `⟪·, ·⟫_J` the fibre metric of
`J.Fiber` (`TauCeti.Bundle.ContinuousComplexStructure.riemannianMetric`, registered as a
`RiemannianBundle` instance), so that multiplication by `i` is orthogonal on every fibre
(`TauCeti.Bundle.ContinuousComplexStructure.inner_I_smul_I_smul`). When `J` is already orthogonal
for the inner product of `V`, as for a structure compatible with a symplectic form and its metric,
the average is that inner product
(`TauCeti.Bundle.ContinuousComplexStructure.inner_eq_inner_fiberEquiv`).

This is the form in which a complex vector bundle built from a real one, such as the pullback
`f^*(TN, J)` of the tangent bundle of an almost complex manifold along a pseudoholomorphic curve,
meets the analysis of real Cauchy–Riemann operators on Hermitian bundles: their adjoints, `L²`
duality and the unique continuation of their cokernels are stated for complex bundles whose fibre
metric makes multiplication by `i` orthogonal.

The metric depends continuously on the base point when the inner products of `V` do
(`TauCeti.Bundle.ContinuousComplexStructure.isContinuousRiemannianBundle_fiber`). Read in the
trivialization of `J.Fiber` at `b₀`, it is the pullback along `A b ∘ M` of the average
`(g + J'^* g) / 2`, where `g` and `J'` are the inner product and `J` read in the trivialization
of `V` at `b₀`, `A b = (1 - J' b ∘ J' b₀) / 2` is the complex linear part of the identity, and
`M` identifies the model fibre with `F`
(`TauCeti.Bundle.ContinuousComplexStructure.inCoordinates_riemannianMetric_inner`). Its regularity
on a manifold is in `TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure.Hermitian`.

On a manifold, the same average of a `C^n` metric is
`Bundle.ContMDiffRiemannianMetric.hermitianAverage` (an instance of
`Bundle.ContMDiffRiemannianMetric.pullbackAverage`), through which the regularity is proved. Those
constructions take a `C^n` metric and a `C^n` field of automorphisms, so they cannot define the
metric here, where `V` and `J` are only continuous and the metric is needed as a
`RiemannianBundle` instance.

## Main definitions

* `TauCeti.Bundle.ContinuousComplexStructure.riemannianMetric`: the average
  `(⟪u, v⟫ + ⟪J u, J v⟫) / 2` of the inner products of `V`, as a fibre metric of `J.Fiber`.
* `TauCeti.Bundle.ContinuousComplexStructure.fiberIsometryOfIntertwines`: real linear isometries
  that intertwine two complex structures, as complex linear isometries of the complex bundles.

## Main results

* `TauCeti.Bundle.ContinuousComplexStructure.inner_almostComplexStructureAt_apply`: agreement
  with a linear isometry on a fibre gives orthogonality for its original inner product.
* `TauCeti.Bundle.ContinuousComplexStructure.inner_def`: the inner product of `J.Fiber`.
* `TauCeti.Bundle.ContinuousComplexStructure.inner_I_smul_I_smul`: multiplication by `i` is
  orthogonal.
* `TauCeti.Bundle.ContinuousComplexStructure.inner_eq_inner_fiberEquiv`: if `J` is
  orthogonal for the inner product of `V`, the inner product of `J.Fiber` is that of `V`.
* `TauCeti.Bundle.ContinuousComplexStructure.instNormedSpaceFiber`: the fibres of `J.Fiber` are
  complex normed spaces.
* `TauCeti.Bundle.ContinuousComplexStructure.inCoordinates_riemannianMetric_inner`: the metric
  read in the trivializations of `J.Fiber`.
* `TauCeti.Bundle.ContinuousComplexStructure.isContinuousRiemannianBundle_fiber`: `J.Fiber` is a
  continuous Riemannian bundle when `V` is.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford (2017),
  Section 2.6 (complex structures and Hermitian metrics on symplectic vector bundles).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  (2012), Appendix C.1 (real Cauchy–Riemann operators on Hermitian bundles).
-/

public section

noncomputable section

open Bundle (TotalSpace Trivialization)
open Module Set Filter
open scoped Topology

namespace TauCeti.Bundle.ContinuousComplexStructure

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If the complex structure agrees with a linear isometry on one fibre, its almost complex
structure preserves the original real inner product on that fibre. -/
theorem inner_almostComplexStructureAt_apply {V : B → Type*}
    [∀ b, SeminormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    (J : ContinuousComplexStructure F V) {b : B} {A : Type*}
    [FunLike A (V b) (V b)] [LinearIsometryClass A ℝ (V b) (V b)] {T : A}
    (hJ : ∀ v, J b v = T v) (u v : V b) :
    inner ℝ (J.almostComplexStructureAt b u) (J.almostComplexStructureAt b v) = inner ℝ u v :=
  AlmostComplexStructure.inner_apply_apply_of_norm_apply (fun w ↦ by
    rw [almostComplexStructureAt_apply, hJ, SemilinearIsometryClass.norm_map]) u v

variable {V : B → Type*} [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  (J : ContinuousComplexStructure F V)

/-! ### The averaged inner product -/

/-- The inner product of `V b` averaged over `J b`, `(u, v) ↦ (⟪u, v⟫ + ⟪J u, J v⟫) / 2`. -/
private def averageInner (b : B) : V b →L[ℝ] V b →L[ℝ] ℝ :=
  let g : V b →L[ℝ] V b →L[ℝ] ℝ := innerSL ℝ
  (2⁻¹ : ℝ) • (g + g.bilinearComp (J b) (J b))

private theorem averageInner_apply (b : B) (u v : V b) :
    J.averageInner b u v = 2⁻¹ * (inner ℝ u v + inner ℝ (J b u) (J b v)) := by
  simp only [averageInner, smul_apply, add_apply, ContinuousLinearMap.bilinearComp_apply,
    smul_eq_mul]
  rw [innerSL_apply_apply, innerSL_apply_apply]

/-- The **fibre metric of the complex bundle** `J.Fiber`: the inner product of `V` averaged over
`J`, `⟪u, v⟫_J = (⟪u, v⟫ + ⟪J u, J v⟫) / 2`, for which `J`, multiplication by `i`, is orthogonal. -/
def riemannianMetric : _root_.Bundle.RiemannianMetric J.Fiber where
  inner b := (ContinuousLinearMap.precomp ℝ (J.fiberEquiv b : J.Fiber b →L[ℝ] V b)).comp
    ((J.averageInner b).comp (J.fiberEquiv b : J.Fiber b →L[ℝ] V b))
  symm b u v := by
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.precomp_apply, ContinuousLinearEquiv.coe_coe, averageInner_apply,
      real_inner_comm]
  pos b v hv := by
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.precomp_apply, ContinuousLinearEquiv.coe_coe, averageInner_apply]
    have h₁ : 0 < inner ℝ (J.fiberEquiv b v) (J.fiberEquiv b v) :=
      real_inner_self_pos.2 ((J.fiberEquiv b).map_ne_zero_iff.2 hv)
    have h₂ := real_inner_self_nonneg (x := J b (J.fiberEquiv b v))
    exact mul_pos (by norm_num) (by linarith)
  continuousAt b := by
    -- The quadratic form is that of `J.averageInner b` on `V b`, read through the identification.
    have he := (J.fiberEquiv b).continuous
    exact ((J.averageInner b).continuous₂.comp (he.prodMk he)).continuousAt
  isVonNBounded b := by
    -- The set lies in the image of the ball of radius `√2` of `V b` under the identification.
    have hball : Bornology.IsVonNBounded ℝ (Metric.ball (0 : V b) (Real.sqrt 2)) :=
      (NormedSpace.isVonNBounded_iff ℝ).2 Metric.isBounded_ball
    refine (hball.image ((J.fiberEquiv b).symm : V b →L[ℝ] J.Fiber b)).subset fun v hv ↦ ?_
    simp only [Set.mem_ofPred_eq, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.precomp_apply, ContinuousLinearEquiv.coe_coe, averageInner_apply] at hv
    refine ⟨J.fiberEquiv b v, ?_, (J.fiberEquiv b).symm_apply_apply v⟩
    rw [mem_ball_zero_iff, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]
    have h₂ := real_inner_self_nonneg (x := J b (J.fiberEquiv b v))
    exact Real.sqrt_lt_sqrt real_inner_self_nonneg (by linarith)

/-- The complex bundle `J.Fiber` carries the fibre metric
`TauCeti.Bundle.ContinuousComplexStructure.riemannianMetric`, the average of the inner products of
`V` over `J`. -/
instance instRiemannianBundleFiber : _root_.Bundle.RiemannianBundle J.Fiber :=
  ⟨J.riemannianMetric⟩

/-- The fibre metric of `J.Fiber` is `(⟪u, v⟫ + ⟪J u, J v⟫) / 2`, read in `V`. -/
@[simp]
theorem riemannianMetric_inner_apply (b : B) (u v : J.Fiber b) :
    J.riemannianMetric.inner b u v =
      2⁻¹ * (inner ℝ (J.fiberEquiv b u) (J.fiberEquiv b v) +
        inner ℝ (J b (J.fiberEquiv b u)) (J b (J.fiberEquiv b v))) :=
  J.averageInner_apply b _ _

/-! ### The inner product of the complex bundle -/

section Inner

open scoped _root_.Bundle

/-- The inner product of `J.Fiber` is its fibre metric
`TauCeti.Bundle.ContinuousComplexStructure.riemannianMetric`. -/
theorem inner_eq_riemannianMetric_inner (b : B) (u v : J.Fiber b) :
    inner ℝ u v = J.riemannianMetric.inner b u v :=
  -- The inner product of a `RiemannianBundle` is its metric by definition.
  (rfl)

/-- **The inner product of `J.Fiber`** is the inner product of `V` averaged over `J`:
`⟪u, v⟫_J = (⟪u, v⟫ + ⟪J u, J v⟫) / 2`. -/
theorem inner_def (b : B) (u v : J.Fiber b) :
    inner ℝ u v = 2⁻¹ * (inner ℝ (J.fiberEquiv b u) (J.fiberEquiv b v) +
      inner ℝ (J b (J.fiberEquiv b u)) (J b (J.fiberEquiv b v))) :=
  (J.inner_eq_riemannianMetric_inner b u v).trans (J.riemannianMetric_inner_apply b u v)

/-- **Multiplication by `i` is orthogonal** for the inner product of `J.Fiber`. -/
@[simp]
theorem inner_I_smul_I_smul (b : B) (u v : J.Fiber b) :
    inner ℝ (Complex.I • u) (Complex.I • v) = inner ℝ u v := by
  rw [inner_def, inner_def, fiberEquiv_I_smul, fiberEquiv_I_smul, apply_apply, apply_apply,
    inner_neg_neg, add_comm]

/-- If `J` is orthogonal for the inner product of `V` at `b`, the inner product of `J.Fiber b` is
that of `V b`. -/
theorem inner_eq_inner_fiberEquiv {b : B}
    (hJ : ∀ u v : V b, inner ℝ (J b u) (J b v) = inner ℝ u v) (u v : J.Fiber b) :
    inner ℝ u v = inner ℝ (J.fiberEquiv b u) (J.fiberEquiv b v) := by
  rw [inner_def, hJ]
  ring

/-- If `J` is orthogonal for the inner product of `V` at `b`, the identification of `J.Fiber b` with
`V b` preserves the norm. -/
theorem norm_fiberEquiv {b : B} (hJ : ∀ u v : V b, inner ℝ (J b u) (J b v) = inner ℝ u v)
    (v : J.Fiber b) : ‖J.fiberEquiv b v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, J.inner_eq_inner_fiberEquiv hJ]

private theorem inner_ofComplexModule_fiber (b : B) (u v : J.Fiber b) :
    inner ℝ (AlmostComplexStructure.ofComplexModule (J.Fiber b) u)
      (AlmostComplexStructure.ofComplexModule (J.Fiber b) v) = inner ℝ u v := by
  simp only [AlmostComplexStructure.ofComplexModule_apply, inner_I_smul_I_smul]

/-- The norm of `J.Fiber` is homogeneous for the complex scalar multiplication: the fibres of the
complex bundle `J.Fiber` are complex normed spaces. -/
instance instNormedSpaceFiber (b : B) : NormedSpace ℂ (J.Fiber b) where
  norm_smul_le z v := by
    have h := ((AlmostComplexStructure.ofComplexModule (J.Fiber b)).complexInnerProductSpace
      (AlmostComplexStructure.norm_apply
        (J.inner_ofComplexModule_fiber b))).toNormedSpace.norm_smul_le z v
    rwa [AlmostComplexStructure.complexInnerProductSpace_toModule,
      AlmostComplexStructure.complexModule_ofComplexModule] at h

/-! ### Isometries intertwining complex structures -/

section Isometry

variable {B' : Type*} [TopologicalSpace B'] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : B' → Type*} [∀ b, NormedAddCommGroup (W b)] [∀ b, InnerProductSpace ℝ (W b)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  (K : ContinuousComplexStructure F' W) {f : B → B'}
  (L : ∀ b, V b →ₗᵢ[ℝ] W (f b)) (hL : ∀ b v, L b (J b v) = K (f b) (L b v))

/-- The complex linear maps induced by real linear isometries intertwining the complex structures
preserve the averaged inner products. -/
private theorem inner_fiberMapOfIntertwines (b : B) (u v : J.Fiber b) :
    inner ℝ (J.fiberMapOfIntertwines K (fun b ↦ (L b).toContinuousLinearMap) hL b u)
      (J.fiberMapOfIntertwines K (fun b ↦ (L b).toContinuousLinearMap) hL b v) = inner ℝ u v := by
  rw [K.inner_def, J.inner_def, J.fiberEquiv_fiberMapOfIntertwines K _ hL,
    J.fiberEquiv_fiberMapOfIntertwines K _ hL]
  simp only [LinearIsometry.coe_toContinuousLinearMap, ← hL, LinearIsometry.inner_map_map]

/-- A family of real linear isometries `L b : V b → W (f b)` intertwining the complex structures
`J b` and `K (f b)`, as complex linear isometries `J.Fiber b → K.Fiber (f b)` for the averaged
metrics. The underlying complex linear maps are
`TauCeti.Bundle.ContinuousComplexStructure.fiberMapOfIntertwines`; the hypothesis `hL` is passed to
it for the maps `(L b).toContinuousLinearMap`, which apply as `L b` by definition. -/
def fiberIsometryOfIntertwines (b : B) : J.Fiber b →ₗᵢ[ℂ] K.Fiber (f b) where
  __ := J.fiberMapOfIntertwines K (fun b ↦ (L b).toContinuousLinearMap) hL b
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    -- the underlying linear map of the structure applies as `fiberMapOfIntertwines` by definition
    exact J.inner_fiberMapOfIntertwines K L hL b v v

/-- The continuous complex linear map underlying `fiberIsometryOfIntertwines` is
`fiberMapOfIntertwines`. -/
@[simp]
theorem coe_fiberIsometryOfIntertwines (b : B) :
    (J.fiberIsometryOfIntertwines K L hL b).toContinuousLinearMap =
      J.fiberMapOfIntertwines K (fun b ↦ (L b).toContinuousLinearMap) hL b :=
  (rfl)

/-- The complex linear map underlying `fiberIsometryOfIntertwines` applies as
`fiberMapOfIntertwines`. -/
theorem fiberIsometryOfIntertwines_apply (b : B) (v : J.Fiber b) :
    J.fiberIsometryOfIntertwines K L hL b v =
      J.fiberMapOfIntertwines K (fun b ↦ (L b).toContinuousLinearMap) hL b v :=
  (rfl)

@[simp]
theorem fiberEquiv_fiberIsometryOfIntertwines (b : B) (v : J.Fiber b) :
    K.fiberEquiv (f b) (J.fiberIsometryOfIntertwines K L hL b v) = L b (J.fiberEquiv b v) :=
  -- the isometry applies as `fiberMapOfIntertwines`, and `(L b).toContinuousLinearMap` as `L b`, by
  -- definition
  J.fiberEquiv_fiberMapOfIntertwines K (fun b ↦ (L b).toContinuousLinearMap) hL b v

end Isometry

end Inner

/-! ### The metric in the trivializations of the complex bundle -/

section Coordinates

variable [FiniteDimensional ℝ F]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ F = 2 * finrank ℂ G)]

/-- **The metric of `J.Fiber` in its trivialization at `b₀`.** Over `J.unitSet b₀`, the fibre
metric of `J.Fiber` read in its trivialization at `b₀` is the pullback, along
`A b ∘ M = J.complexLinearPart b₀ b ∘ J.modelEquiv G b₀`, of the average
`(g b + J' b^* (g b)) / 2` of the inner product `g b` of `V` read in the trivialization of `V` at
`b₀`, where `J' b = J.coord b₀ b` is `J` read in that trivialization. -/
theorem inCoordinates_riemannianMetric_inner {b₀ b : B} (hb : b ∈ J.unitSet b₀) :
    letI := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
    ContinuousLinearMap.inCoordinates G J.Fiber (G →L[ℝ] ℝ) (fun b ↦ J.Fiber b →L[ℝ] ℝ)
        b₀ b b₀ b (J.riemannianMetric.inner b) =
      ((2⁻¹ : ℝ) • (ContinuousLinearMap.inCoordinates (σ := RingHom.id ℝ) F V (F →L[ℝ] ℝ)
          (fun b ↦ V b →L[ℝ] ℝ) b₀ b b₀ b (innerSL ℝ) +
        (ContinuousLinearMap.inCoordinates (σ := RingHom.id ℝ) F V (F →L[ℝ] ℝ)
          (fun b ↦ V b →L[ℝ] ℝ) b₀ b b₀ b (innerSL ℝ)).bilinearComp (J.coord b₀ b)
            (J.coord b₀ b))).bilinearComp
        ((J.complexLinearPart b₀ b).comp (J.modelEquiv G b₀ : G →L[ℝ] F))
        ((J.complexLinearPart b₀ b).comp (J.modelEquiv G b₀ : G →L[ℝ] F)) := by
  let := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
  have hbV := J.unitSet_subset b₀ hb
  ext z w
  have hbG : b ∈ (trivializationAt G J.Fiber b₀).baseSet := by
    rw [J.baseSet_trivializationAt G]
    exact hb
  rw [_root_.inCoordinates_apply_eq₂ (E₃ := fun _ : B ↦ ℝ) hbG hbG (by simp)]
  simp only [Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq, riemannianMetric_inner_apply, J.trivializationAt_symm_apply G hb,
    ContinuousLinearMap.bilinearComp_apply, smul_apply, add_apply, smul_eq_mul,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [_root_.inCoordinates_apply_eq₂ (E₃ := fun _ : B ↦ ℝ) hbV hbV (by simp),
    _root_.inCoordinates_apply_eq₂ (E₃ := fun _ : B ↦ ℝ) hbV hbV (by simp)]
  simp only [Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq, J.apply_symm_trivializationAt hbV]
  rw [innerSL_apply_apply, innerSL_apply_apply]

open scoped _root_.Bundle in
/-- **The complex bundle `J.Fiber` is a continuous Riemannian bundle** when the inner products of
`V` depend continuously on the base point: its fibre metric, the average of the inner product of
`V` over `J`, does too. -/
theorem isContinuousRiemannianBundle_fiber [IsContinuousRiemannianBundle F V] :
    letI := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
    IsContinuousRiemannianBundle G J.Fiber := by
  let := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
  have := FiniteDimensional.completeSpace ℝ F
  obtain ⟨g, hg, hgi⟩ := (inferInstance : IsContinuousRiemannianBundle F V).exists_continuous
  refine ⟨⟨J.riemannianMetric.inner, continuous_iff_continuousAt.2 fun b₀ ↦ ?_,
    J.inner_eq_riemannianMetric_inner⟩⟩
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, ?_⟩
  have hV : (trivializationAt F V b₀).baseSet ∈ 𝓝 b₀ :=
    (trivializationAt F V b₀).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' b₀)
  have hJ' : ContinuousAt (J.coord b₀) b₀ := (J.continuousOn_coord b₀).continuousAt hV
  have hA : ContinuousAt (J.complexLinearPart b₀) b₀ :=
    (J.continuousOn_complexLinearPart b₀).continuousAt hV
  -- The inner product of `V` read in its trivialization at `b₀`; `g` is the inner product.
  set gc := fun b ↦ ContinuousLinearMap.inCoordinates (σ := RingHom.id ℝ) F V (F →L[ℝ] ℝ)
    (fun b ↦ V b →L[ℝ] ℝ) b₀ b b₀ b (innerSL ℝ) with hgc
  have hg₀ : ContinuousAt gc b₀ := by
    have h := ((continuousAt_hom_bundle (RingHom.id ℝ) _).1 (hg.continuousAt (x := b₀))).2
    refine h.congr (Eventually.of_forall fun b ↦ ?_)
    simp only [hgc]
    congr 1
    ext u v
    exact (hgi b u v).symm
  have hT : ContinuousAt (fun b ↦ (J.complexLinearPart b₀ b).comp
      (J.modelEquiv G b₀ : G →L[ℝ] F)) b₀ :=
    hA.clm_comp continuousAt_const
  clear_value gc
  have hJg : ContinuousAt (fun b ↦ (gc b).bilinearComp (J.coord b₀ b) (J.coord b₀ b)) b₀ :=
    hg₀.clm_bilinearComp hJ' hJ'
  have hG : ContinuousAt (fun b ↦ (2⁻¹ : ℝ) •
      (gc b + (gc b).bilinearComp (J.coord b₀ b) (J.coord b₀ b))) b₀ := by
    fun_prop
  refine (hG.clm_bilinearComp hT hT).congr ?_
  filter_upwards [(J.isOpen_unitSet b₀).mem_nhds (J.mem_unitSet_self b₀)] with b hb
  rw [J.inCoordinates_riemannianMetric_inner G hb, hgc]

end Coordinates

end TauCeti.Bundle.ContinuousComplexStructure
