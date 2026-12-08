/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.VectorBundle.Riemannian
import TauCeti.Topology.VectorBundle.Section

/-!
# Metrics induced along isomorphisms of vector bundles

Let `E' → B` and `E → B` be real vector bundles over the same base, the fibres of `E` carrying
inner products that vary continuously, and let `Φ b : E' b ≃L E b` be linear isomorphisms of the
fibres, continuous as a map of total spaces. Pulling the inner products of `E` back along `Φ`,
`(u, v) ↦ ⟪Φ u, Φ v⟫`, gives a continuous Riemannian metric on `E'`
(`Bundle.ContinuousRiemannianMetric.induced`), for which every `Φ b` is an isometry. This is how a
bundle isomorphism that is not isometric is turned into an isometric one, by changing the metric
of its source.

## Main definitions

* `Bundle.ContinuousRiemannianMetric.induced Φ hΦ`: the continuous Riemannian metric on `E'`
  induced by the inner products of `E` along `Φ`.

## Main results

* `Bundle.ContinuousRiemannianMetric.induced_inner`: it is `(u, v) ↦ ⟪Φ u, Φ v⟫`.
-/

public section

noncomputable section

open Bundle Set
open scoped InnerProductSpace

namespace Bundle.ContinuousRiemannianMetric

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
  [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {E' : B → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ b, NormedAddCommGroup (E' b)]
  [∀ b, NormedSpace ℝ (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  (Φ : ∀ b, E' b ≃L[ℝ] E b)

/-- The bilinear forms `(u, v) ↦ ⟪Φ u, Φ v⟫` on the fibres of `E'` vary continuously with the base
point, as a section of the bundle of bilinear forms, when `Φ` is continuous on total spaces. -/
private theorem continuous_innerSL_bilinearComp
    (hΦ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (Φ v.proj v.snd)) :
    Continuous fun b ↦ TotalSpace.mk' (F' →L[ℝ] F' →L[ℝ] ℝ)
      (E := fun b ↦ E' b →L[ℝ] E' b →L[ℝ] ℝ) b
      ((innerSL ℝ : E b →L[ℝ] E b →L[ℝ] ℝ).bilinearComp (Φ b : E' b →L[ℝ] E b)
        (Φ b : E' b →L[ℝ] E b)) := by
  refine continuous_iff_continuousAt.2 fun b₀ ↦ ?_
  set e := trivializationAt F' E' b₀
  -- Read in the chart `e` at `b₀`, the form at `b` is `(v, w) ↦ ⟪Φ (e⁻¹ v), Φ (e⁻¹ w)⟫`.
  have hU : ContinuousOn (fun b ↦ TotalSpace.mk' (F' →L[ℝ] F' →L[ℝ] ℝ)
      (E := fun b ↦ E' b →L[ℝ] E' b →L[ℝ] ℝ) b
      ((innerSL ℝ : E b →L[ℝ] E b →L[ℝ] ℝ).bilinearComp (Φ b : E' b →L[ℝ] E b)
        (Φ b : E' b →L[ℝ] E b))) e.baseSet := by
    rw [Trivialization.continuousOn_section_iff (F := F' →L[ℝ] F' →L[ℝ] ℝ)
      (E := fun b ↦ E' b →L[ℝ] E' b →L[ℝ] ℝ) (trivializationAt _ _ b₀)
      (by simp [hom_trivializationAt_baseSet, e])]
    refine ContinuousOn.congr
      (f := fun b ↦ ((innerSL ℝ : E b →L[ℝ] E b →L[ℝ] ℝ).bilinearComp
        (Φ b : E' b →L[ℝ] E b) (Φ b : E' b →L[ℝ] E b)).bilinearComp (e.symmL ℝ b) (e.symmL ℝ b))
      (continuousOn_clm_apply.2 fun v ↦ continuousOn_clm_apply.2 fun w ↦ ?_) fun b hb ↦ ?_
    · -- Each chart entry is the inner product of two maps into `E`, continuous on the base set.
      have hmove (u : F') : ContinuousOn (fun b ↦ TotalSpace.mk' F b (Φ b (e.symm b u)))
          e.baseSet := by
        have h : ContinuousOn (fun b ↦ TotalSpace.mk' F' b (e.symm b u)) e.baseSet :=
          e.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
            fun b hb ↦ ⟨hb, mem_univ _⟩
        exact hΦ.comp_continuousOn h
      refine ((hmove v).inner_bundle (hmove w)).congr fun b hb ↦ ?_
      simp [e.symmL_apply hb]
    · ext v w
      simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, hb, e]
  exact hU.continuousAt (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F' E' b₀))

/-- The **metric induced along a bundle isomorphism**. For linear isomorphisms
`Φ b : E' b ≃L E b` of the fibres, continuous as a map of total spaces, into a bundle whose fibre
inner products vary continuously, the continuous Riemannian metric `(u, v) ↦ ⟪Φ u, Φ v⟫` on `E'`
(`Bundle.ContinuousRiemannianMetric.induced_inner`). Every `Φ b` is an isometry from it to the
inner product of `E b`. -/
def induced
    (hΦ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (Φ v.proj v.snd)) :
    ContinuousRiemannianMetric F' E' where
  inner b := (innerSL ℝ : E b →L[ℝ] E b →L[ℝ] ℝ).bilinearComp (Φ b : E' b →L[ℝ] E b)
    (Φ b : E' b →L[ℝ] E b)
  symm b u v := real_inner_comm _ _
  pos b v hv := real_inner_self_pos.2 ((Φ b).map_ne_zero_iff.2 hv)
  isVonNBounded b := by
    -- The unit set of the induced form is the image under `Φ⁻¹` of the unit ball of `E b`.
    convert (NormedSpace.isVonNBounded_ball ℝ (E b) 1).image
      ((Φ b).symm : E b →L[ℝ] E' b) using 1
    ext v
    simp only [mem_ofPred_eq, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearEquiv.coe_coe, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      ContinuousLinearEquiv.image_symm_eq_preimage, mem_preimage, mem_ball_zero_iff]
    rw [sq_lt_one_iff_abs_lt_one, abs_norm]
  continuous := continuous_innerSL_bilinearComp Φ hΦ

/-- The metric induced along `Φ` is `(u, v) ↦ ⟪Φ u, Φ v⟫`. -/
@[simp]
theorem induced_inner
    (hΦ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (Φ v.proj v.snd))
    (b : B) (u v : E' b) : (induced Φ hΦ).inner b u v = ⟪Φ b u, Φ b v⟫_ℝ :=
  (rfl)

end Bundle.ContinuousRiemannianMetric
