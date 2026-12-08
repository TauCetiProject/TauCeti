/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import TauCeti.Topology.VectorBundle.Bilinear

/-!
# Metrics induced along isomorphisms of vector bundles

Let `E' → B` and `E → B` be real vector bundles over the same base, the fibres of `E` carrying
inner products whose norms vary continuously (`TauCeti.ContinuousFiberNorm`), and let
`Φ b : E' b ≃L E b` be linear isomorphisms of the fibres, continuous as a map of total spaces.
Pulling the inner products of `E` back along `Φ`, `(u, v) ↦ ⟪Φ u, Φ v⟫`, gives a continuous
Riemannian metric on `E'` (`Bundle.ContinuousRiemannianMetric.induced`), for which every `Φ b` is
an isometry. This is how a bundle isomorphism that is not isometric is turned into an isometric
one, by changing the metric of its source.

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
  [TauCeti.ContinuousFiberNorm F E]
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
        (Φ b : E' b →L[ℝ] E b)) :=
  TauCeti.continuous_totalSpaceMk_bilinear_of_continuousOn fun b₀ v w ↦ by
    set e := trivializationAt F' E' b₀
    -- Read in the chart `e` at `b₀`, each entry is the inner product `⟪Φ (e⁻¹ v), Φ (e⁻¹ w)⟫` of
    -- two maps into `E`, continuous on the base set.
    have hmove (u : F') : ContinuousOn (fun b ↦ TotalSpace.mk' F b (Φ b (e.symm b u)))
        e.baseSet :=
      hΦ.comp_continuousOn (e.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
        fun b hb ↦ ⟨hb, mem_univ _⟩)
    exact ((hmove v).inner_bundle_of_continuousFiberNorm (𝕜 := ℝ) (b := id) (hmove w)).congr
      fun b _ ↦ by simp

/-- The **metric induced along a bundle isomorphism**. For linear isomorphisms
`Φ b : E' b ≃L E b` of the fibres, continuous as a map of total spaces, into a bundle whose fibre
inner products have continuously varying norms, the continuous Riemannian metric
`(u, v) ↦ ⟪Φ u, Φ v⟫` on `E'` (`Bundle.ContinuousRiemannianMetric.induced_inner`). Every `Φ b`
is an isometry from it to the inner product of `E b`. -/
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
