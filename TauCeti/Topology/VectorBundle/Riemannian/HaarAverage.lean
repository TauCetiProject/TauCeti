/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.Compactness.Paracompact
public import TauCeti.Topology.VectorBundle.IsometricAction
public import TauCeti.Topology.VectorBundle.LinearAction
public import TauCeti.Topology.VectorBundle.Riemannian.WithFiberMetric

import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.VectorBundle.FiniteDimensional
import TauCeti.Topology.VectorBundle.Riemannian.Basic
import TauCeti.Topology.VectorBundle.Riemannian.Existence
import TauCeti.Topology.VectorBundle.Riemannian.FiniteDimensional
import TauCeti.Topology.VectorBundle.Section

/-!
# Invariant Riemannian metrics by Haar averaging

Let a compact group `G` act continuously on a real vector bundle `E → M` with finite-dimensional
fibres, by linear isomorphisms of the fibres covering an action on `M`
(`TauCeti.LinearBundleAction`), and let `μ` be a nonzero finite left-invariant measure on `G`, such
as its Haar measure. Averaging a continuous Riemannian metric `h` over `G`,
`h_G y (u, v) = ∫ h (g⁻¹ • y) (g⁻¹ • u, g⁻¹ • v) dμ(g)`, gives a continuous Riemannian metric
(`TauCeti.LinearBundleAction.averageMetric`) for which every element of `G` acts isometrically
(`TauCeti.LinearBundleAction.inner_averageMetric_apply_apply`). Read with the fibres carrying this
metric, the action is an isometric bundle action
(`TauCeti.LinearBundleAction.toIsometricBundleAction`). Over a normal paracompact base some
continuous Riemannian metric exists, so every such action preserves a continuous Riemannian metric
(`TauCeti.LinearBundleAction.exists_inner_apply_apply_eq`).

Continuity of the averaged metric is checked in charts: read in a trivialization, the averaged form
is a parametric integral, over the compact group, of a function continuous in the base point and
the group element jointly.

## Main definitions

* `TauCeti.LinearBundleAction.averageMetric`: the `μ`-average of a continuous Riemannian metric
  over the action.
* `TauCeti.LinearBundleAction.toIsometricBundleAction`: the action, isometric for the averaged
  metric.

## Main results

* `TauCeti.LinearBundleAction.averageMetric_inner_apply`: the averaged metric is the integral of
  the metrics moved by the group.
* `TauCeti.LinearBundleAction.inner_averageMetric_apply_apply`: the averaged metric is invariant.
* `TauCeti.LinearBundleAction.averageMetric_inner_of_forall`: averaging with a probability measure
  fixes an invariant metric.
* `TauCeti.LinearBundleAction.averageMetric_inner_smul_I`: for an action by complex-linear maps on
  a complex bundle, averaging keeps invariance under multiplication by `i`.
* `TauCeti.LinearBundleAction.exists_inner_apply_apply_eq`: a continuous linear action of a compact
  group on a vector bundle of finite rank over a normal paracompact space preserves a continuous
  Riemannian metric.

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §1 (invariant metrics on
  `G`-vector bundles over compact groups).
* M. F. Atiyah, *K-theory*, Benjamin, 1967, §1.6.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped InnerProductSpace

namespace TauCeti

namespace LinearBundleAction

variable {M F : Type*} [TopologicalSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MulAction G M]
  [MeasurableSpace G] [OpensMeasurableSpace G]
  (Φ : LinearBundleAction ℝ F E G) (μ : Measure G) [IsFiniteMeasure μ]
  (h : ContinuousRiemannianMetric F E)

omit [FiniteDimensional ℝ F] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- The metric `h` on two vectors over `y`, moved back by `g`, depends continuously on `g`. -/
private theorem continuous_inner_symm (y : M) (u v : E y) :
    Continuous fun g : G ↦ h.inner (g⁻¹ • y) ((Φ g y).symm u) ((Φ g y).symm v) := by
  have hmove (w : E y) : Continuous fun g : G ↦ TotalSpace.mk' F (g⁻¹ • y) ((Φ g y).symm w) :=
    Φ.continuous_symm.comp (continuous_id.prodMk (continuous_const (y := TotalSpace.mk' F y w)))
  exact h.continuous_inner (hmove u) (hmove v)

omit [FiniteDimensional ℝ F] in
private theorem integrable_inner_symm (y : M) (u v : E y) :
    Integrable (fun g : G ↦ h.inner (g⁻¹ • y) ((Φ g y).symm u) ((Φ g y).symm v)) μ :=
  (continuous_inner_symm Φ h y u v).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The averaged form on the fibre over `y`, `(u, v) ↦ ∫ h (g⁻¹ • y) ((Φ g y)⁻¹ u, (Φ g y)⁻¹ v)`,
as a continuous bilinear map on the finite-dimensional fibre. -/
private def averageForm (y : M) : E y →L[ℝ] E y →L[ℝ] ℝ :=
  have := VectorBundle.finiteDimensional ℝ F E y
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun u v ↦ ∫ g, h.inner (g⁻¹ • y) ((Φ g y).symm u) ((Φ g y).symm v) ∂μ)
    (fun u u' v ↦ by
      simp only [map_add, add_apply]
      exact integral_add (integrable_inner_symm Φ μ h y u v)
        (integrable_inner_symm Φ μ h y u' v))
    (fun c u v ↦ by simp [integral_const_mul])
    (fun u v v' ↦ by
      simp only [map_add]
      exact integral_add (integrable_inner_symm Φ μ h y u v)
        (integrable_inner_symm Φ μ h y u v'))
    (fun c u v ↦ by simp [integral_const_mul])

private theorem averageForm_apply (y : M) (u v : E y) :
    averageForm Φ μ h y u v = ∫ g, h.inner (g⁻¹ • y) ((Φ g y).symm u) ((Φ g y).symm v) ∂μ :=
  (rfl)

/-- The averaged form is positive definite. -/
private theorem averageForm_pos [NeZero μ] (y : M) (u : E y) (hu : u ≠ 0) :
    0 < averageForm Φ μ h y u u := by
  -- The integrand is a positive function on the group, and `μ` is nonzero.
  have hpos (g : G) : 0 < h.inner (g⁻¹ • y) ((Φ g y).symm u) ((Φ g y).symm u) :=
    h.pos _ _ (by simpa using hu)
  rw [averageForm_apply, integral_pos_iff_support_of_nonneg (fun g ↦ (hpos g).le)
    (integrable_inner_symm Φ μ h y u u), Function.support_eq_univ fun g ↦ (hpos g).ne']
  exact Measure.measure_univ_pos.2 (NeZero.ne μ)

/-- The averaged forms vary continuously with the base point, as a section of the bundle of
bilinear forms. -/
private theorem continuous_averageForm :
    Continuous fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
      (E := fun y ↦ E y →L[ℝ] E y →L[ℝ] ℝ) y (averageForm Φ μ h y) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  set e := trivializationAt F E x₀
  -- Read in the chart `e` at `x₀`, the averaged form at `y` is `(v, w) ↦ A y (e⁻¹ v) (e⁻¹ w)`.
  have hU : ContinuousOn (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
      (E := fun y ↦ E y →L[ℝ] E y →L[ℝ] ℝ) y (averageForm Φ μ h y)) e.baseSet := by
    rw [Trivialization.continuousOn_section_iff (F := F →L[ℝ] F →L[ℝ] ℝ)
      (E := fun y ↦ E y →L[ℝ] E y →L[ℝ] ℝ) (trivializationAt _ _ x₀)
      (by simp [hom_trivializationAt_baseSet, e])]
    refine ContinuousOn.congr
      (f := fun y ↦ (averageForm Φ μ h y).bilinearComp (e.symmL ℝ y) (e.symmL ℝ y))
      (continuousOn_clm_apply.2 fun v ↦ continuousOn_clm_apply.2 fun w ↦ ?_) fun y hy ↦ ?_
    · -- Each chart entry is a parametric integral over the compact group of a function
      -- continuous jointly in the base point and the group element.
      have hmove (v : F) : ContinuousOn (fun p : M × G ↦ TotalSpace.mk' F (p.2⁻¹ • p.1)
          ((Φ p.2 p.1).symm (e.symm p.1 v))) (e.baseSet ×ˢ univ) :=
        Φ.continuous_symm.comp_continuousOn (continuousOn_snd.prodMk
          (e.continuousOn_symm.comp (continuousOn_fst.prodMk continuousOn_const)
            fun p (hp : p ∈ e.baseSet ×ˢ (univ : Set G)) ↦ ⟨hp.1, mem_univ _⟩))
      refine (continuousOn_integral_of_compact_support (μ := μ) (f := fun (y : M) (g : G) ↦
        h.inner (g⁻¹ • y) ((Φ g y).symm (e.symm y v)) ((Φ g y).symm (e.symm y w))) isCompact_univ
        (h.continuousOn_inner (hmove v) (hmove w)) fun _ _ _ hg ↦ absurd (mem_univ _) hg).congr
        fun y hy ↦ ?_
      simp only [ContinuousLinearMap.bilinearComp_apply, averageForm_apply, e.symmL_apply hy]
    · ext v w
      simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, hy, e]
  exact hU.continuousAt (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E x₀))

variable [NeZero μ]

/-- **The Haar average of a continuous Riemannian metric.** For a continuous linear action `Φ` of a
compact group `G` on a vector bundle of finite rank, a nonzero finite measure `μ` on `G` and a
continuous Riemannian metric `h`, the continuous Riemannian metric
`h_G y (u, v) = ∫ h (g⁻¹ • y) ((Φ g y)⁻¹ u, (Φ g y)⁻¹ v) dμ(g)`. When `μ` is left-invariant, the
action is isometric for `h_G` (`TauCeti.LinearBundleAction.inner_averageMetric_apply_apply`). -/
def averageMetric : ContinuousRiemannianMetric F E where
  inner := averageForm Φ μ h
  symm y u v := by simp_rw [averageForm_apply, h.symm]
  pos := averageForm_pos Φ μ h
  isVonNBounded y := by
    -- The fibres are finite-dimensional, so a positive definite form defines their topology.
    have := fun x ↦ VectorBundle.finiteDimensional ℝ F E x
    let R := RiemannianMetric.ofFiniteDimensional (fun x ↦ (averageForm Φ μ h x).toBilinForm)
      (fun x ↦ LinearMap.BilinForm.isSymm_def.mpr fun u v ↦ by
        simp_rw [ContinuousLinearMap.toBilinForm_apply, averageForm_apply, h.symm])
      fun x u hu ↦ averageForm_pos Φ μ h x u hu
    have hR (v : E y) : R.inner y v v = averageForm Φ μ h y v v :=
      RiemannianMetric.ofFiniteDimensional_inner _ _ _ y v v
    simpa [hR] using R.isVonNBounded y
  continuous := continuous_averageForm Φ μ h

/-- The averaged metric is the integral of the metric `h` on the vectors moved back by the group. -/
theorem averageMetric_inner_apply (y : M) (u v : E y) :
    (Φ.averageMetric μ h).inner y u v =
      ∫ g, h.inner (g⁻¹ • y) ((Φ g y).symm u) ((Φ g y).symm v) ∂μ :=
  averageForm_apply Φ μ h y u v

/-- **The averaged metric is invariant.** For a left-invariant measure `μ`, every element `k` of
the group acts isometrically for the averaged metric. -/
theorem inner_averageMetric_apply_apply [MeasurableMul G] [μ.IsMulLeftInvariant] (k : G) (y : M)
    (u v : E (k⁻¹ • y)) :
    (Φ.averageMetric μ h).inner y (Φ k y u) (Φ k y v) =
      (Φ.averageMetric μ h).inner (k⁻¹ • y) u v := by
  rw [averageMetric_inner_apply, averageMetric_inner_apply]
  -- Substitute `k * g` for `g`, and move back by `k * g` in two steps.
  refine (integral_mul_left_eq_self _ k).symm.trans (integral_congr_ae (ae_of_all _ fun g ↦ ?_))
  have hu := Φ.totalSpaceMk_symm_mul k g y (Φ k y u)
  have hv := Φ.totalSpaceMk_symm_mul k g y (Φ k y v)
  rw [ContinuousLinearEquiv.symm_apply_apply] at hu hv
  -- Read the metric `h` as the inner product of the copy of `E` carrying it.
  have huv := inner_eq_of_totalSpaceMk_eq (𝕜 := ℝ) (V := WithFiberMetric h) hu hv
  exact (WithFiberMetric.inner_eq h _ _ _).symm.trans
    (huv.trans (WithFiberMetric.inner_eq h _ _ _))

/-- **Averaging fixes invariant metrics.** If the action is isometric for `h`, then averaging `h`
with a probability measure gives back `h`. -/
theorem averageMetric_inner_of_forall [IsProbabilityMeasure μ]
    (hh : ∀ (k : G) (y : M) (u v : E (k⁻¹ • y)), h.inner y (Φ k y u) (Φ k y v) =
      h.inner (k⁻¹ • y) u v) :
    (Φ.averageMetric μ h).inner = h.inner := by
  ext y u v
  rw [averageMetric_inner_apply]
  -- The integrand is constant, equal to `h_y(u, v)`.
  have hconst (g : G) : h.inner (g⁻¹ • y) ((Φ g y).symm u) ((Φ g y).symm v) = h.inner y u v := by
    rw [← hh g y, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  simp [hconst]

/-- **Averaging over complex-linear actions keeps `i`-invariance.** If the fibre maps of the action
commute with multiplication by `i` and `h` is invariant under multiplication by `i`, so is the
averaged metric. -/
theorem averageMetric_inner_smul_I [∀ x, Module ℂ (E x)]
    (hI : ∀ (k : G) (y : M) (u : E (k⁻¹ • y)), Φ k y (Complex.I • u) = Complex.I • Φ k y u)
    (hh : ∀ (y : M) (u v : E y), h.inner y (Complex.I • u) (Complex.I • v) = h.inner y u v)
    (y : M) (u v : E y) :
    (Φ.averageMetric μ h).inner y (Complex.I • u) (Complex.I • v) =
      (Φ.averageMetric μ h).inner y u v := by
  simp only [averageMetric_inner_apply]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  -- The inverse fibre maps commute with multiplication by `i` as well.
  have hsymm (w : E y) : (Φ g y).symm (Complex.I • w) = Complex.I • (Φ g y).symm w :=
    (Φ g y).symm_apply_eq.2 (by rw [hI, ContinuousLinearEquiv.apply_symm_apply])
  simp only [hsymm, hh]

section Isometric

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- The fibre maps of `Φ`, read between the copies of the fibres carrying the averaged metric, as
linear isometries. -/
private def averageIsometry (g : G) (y : M) :
    WithFiberMetric (Φ.averageMetric μ h) (g⁻¹ • y) →ₗᵢ[ℝ]
      WithFiberMetric (Φ.averageMetric μ h) y :=
  LinearMap.isometryOfInner
    ((WithFiberMetric.toWithFiberMetric (Φ.averageMetric μ h) y).toLinearMap ∘ₗ
      (Φ g y).toLinearMap ∘ₗ
        (WithFiberMetric.toWithFiberMetric (Φ.averageMetric μ h) (g⁻¹ • y)).symm.toLinearMap)
    fun u v ↦ by
      rw [WithFiberMetric.inner_eq, WithFiberMetric.inner_eq]
      simpa [WithFiberMetric.toWithFiberMetric_apply,
        WithFiberMetric.toWithFiberMetric_symm_apply] using
        Φ.inner_averageMetric_apply_apply μ h g y u v

private theorem averageIsometry_apply (g : G) (y : M)
    (u : WithFiberMetric (Φ.averageMetric μ h) (g⁻¹ • y)) :
    averageIsometry Φ μ h g y u = Φ g y u := by
  simp only [averageIsometry, LinearMap.coe_isometryOfInner, LinearMap.coe_comp,
    Function.comp_apply, LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv]
  rw [WithFiberMetric.toWithFiberMetric_symm_apply, WithFiberMetric.toWithFiberMetric_apply]

/-- **The action is isometric for the averaged metric.** For a left-invariant measure `μ`, the
action `Φ` read on the fibres of `E` carrying the averaged metric
(`TauCeti.WithFiberMetric (Φ.averageMetric μ h)`) is an isometric bundle action. -/
def toIsometricBundleAction :
    IsometricBundleAction ℝ F (WithFiberMetric (Φ.averageMetric μ h)) G where
  toFun := averageIsometry Φ μ h
  map_one' s y := by
    rw [averageIsometry_apply]
    exact Φ.map_one s y
  map_mul' g k s y := by
    rw [averageIsometry_apply Φ μ h (g * k) y, averageIsometry_apply Φ μ h g y,
      averageIsometry_apply Φ μ h k (g⁻¹ • y)]
    exact Φ.map_mul g k s y
  isContinuousBundleMap' g := by
    have key := isContinuousBundleMap_iff.1 (Φ.isContinuousBundleMap g)
    refine isContinuousBundleMap_iff.2 fun e he e' he' v ↦ (@key e he e' he' v).congr fun y _ ↦ ?_
    simp only [LinearIsometry.coe_toContinuousLinearMap, averageIsometry_apply]
    -- The copy `WithFiberMetric` takes its `FiberBundle` and `VectorBundle` instances from `E`
    -- by `inferInstanceAs`, so `e` and `e'` are trivializations of `E`, with the same
    -- `continuousLinearMapAt` and `symmL`.
    rfl

/-- The isometric action applies the fibre maps of `Φ`. -/
@[simp]
theorem toIsometricBundleAction_apply (g : G) (y : M) (u : E (g⁻¹ • y)) :
    Φ.toIsometricBundleAction μ h g y
        (WithFiberMetric.toWithFiberMetric (Φ.averageMetric μ h) (g⁻¹ • y) u) =
      WithFiberMetric.toWithFiberMetric (Φ.averageMetric μ h) y (Φ g y u) := by
  rw [WithFiberMetric.toWithFiberMetric_apply, WithFiberMetric.toWithFiberMetric_apply]
  exact averageIsometry_apply Φ μ h g y u

end Isometric

omit [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- **Invariant metrics exist.** A continuous linear action of a compact group on a real vector
bundle of finite rank over a normal paracompact space preserves some continuous Riemannian
metric. -/
theorem exists_inner_apply_apply_eq [IsTopologicalGroup G] [NormalSpace M]
    [ParacompactSpace M] :
    ∃ h : ContinuousRiemannianMetric F E, ∀ (k : G) (y : M) (u v : E (k⁻¹ • y)),
      h.inner y (Φ k y u) (Φ k y v) = h.inner (k⁻¹ • y) u v := by
  obtain ⟨h₀⟩ := nonempty_continuousRiemannianMetric (F := F) (E := E)
  borelize G
  exact ⟨Φ.averageMetric Measure.haar h₀, Φ.inner_averageMetric_apply_apply Measure.haar h₀⟩

end LinearBundleAction

end TauCeti
