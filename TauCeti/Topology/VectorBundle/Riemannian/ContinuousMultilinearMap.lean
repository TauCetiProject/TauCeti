/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.ContinuousMultilinearMap
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import TauCeti.Analysis.Normed.Module.Multilinear.Basic
import TauCeti.Topology.Algebra.Order.Field

/-!
# Continuity of the operator norm on the bundle of continuous multilinear maps

Let `E₁` and `E₂` be real vector bundles over `B` whose fibre norms vary continuously, uniformly on
the unit balls of the model fibres (`TauCeti.IsContinuousFiberNorm`), and let `ι` be a finite index
type. This file shows that the operator norms of the fibres
`ContinuousMultilinearMap ℝ (fun _ : ι ↦ E₁ x) (E₂ x)` then vary continuously, so that the bundle of
continuous multilinear maps is again a bundle with a continuous fibre norm
(`TauCeti.ContinuousFiberNorm`). This is the multilinear counterpart of
`TauCeti.IsContinuousFiberNorm.continuousFiberNorm_hom`.

The trivializations at `x₀` identify the fibres over a nearby point `x` with those over `x₀` by
linear maps which, together with their inverses, have norm at most `r`, for any prescribed `r > 1`
(`TauCeti.IsContinuousFiberNorm.eventually_le_mul_of_mem`). So the operator norm of a multilinear
map over `x` is, up to a factor `r ^ (card ι + 1)`, the operator norm of the multilinear map over
`x₀` with the same coordinates, which depends continuously on the coordinates.

## Main results

* `TauCeti.IsContinuousFiberNorm.eventually_norm_le_and_norm_multilinear_inCoordinates_comp_le`:
  the comparison of operator norms over nearby points.
* `TauCeti.IsContinuousFiberNorm.continuousFiberNorm_continuousMultilinearMap`: the operator norms
  vary continuously.
* the instance of `TauCeti.ContinuousFiberNorm` for the bundle of continuous multilinear maps, for
  finite-dimensional model fibres.
-/

public section

open Bundle Filter FiberBundle
open ContinuousMultilinearMap (inCoordinates)
open scoped Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] {B : Type*} [TopologicalSpace B]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {E₁ : B → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, NormedSpace ℝ (E₁ x)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {E₂ : B → Type*} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, NormedSpace ℝ (E₂ x)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]

/-- Near `x₀`, the operator norm of a multilinear map `L` between the fibres over `x` and that of
the multilinear map between the fibres over `x₀` with the same coordinates in the trivializations at
`x₀` agree up to a factor `r ^ (card ι + 1)`, for any prescribed `r > 1`. The bound holds in both
directions. -/
theorem IsContinuousFiberNorm.eventually_norm_le_and_norm_multilinear_inCoordinates_comp_le
    (h₁ : IsContinuousFiberNorm F₁ E₁ fun b ↦ normSeminorm ℝ (E₁ b))
    (h₂ : IsContinuousFiberNorm F₂ E₂ fun b ↦ normSeminorm ℝ (E₂ b)) (x₀ : B) {r : ℝ}
    (hr : 1 < r) :
    ∀ᶠ x in 𝓝 x₀, ∀ L : ContinuousMultilinearMap ℝ (fun _ : ι ↦ E₁ x) (E₂ x),
      ‖L‖ ≤ r ^ (Fintype.card ι + 1) *
        ‖(((trivializationAt F₂ E₂ x₀).symmL ℝ x₀).compContinuousMultilinearMap
          (inCoordinates (E₁ := E₁) (E₂ := E₂) F₁ F₂ x₀ x x₀ x L)).compContinuousLinearMap
            fun _ ↦ (trivializationAt F₁ E₁ x₀).continuousLinearMapAt ℝ x₀‖ ∧
      ‖(((trivializationAt F₂ E₂ x₀).symmL ℝ x₀).compContinuousMultilinearMap
          (inCoordinates (E₁ := E₁) (E₂ := E₂) F₁ F₂ x₀ x x₀ x L)).compContinuousLinearMap
            fun _ ↦ (trivializationAt F₁ E₁ x₀).continuousLinearMapAt ℝ x₀‖ ≤
        r ^ (Fintype.card ι + 1) * ‖L‖ := by
  set e₁ := trivializationAt F₁ E₁ x₀
  set e₂ := trivializationAt F₂ E₂ x₀
  have hx₁₀ : x₀ ∈ e₁.baseSet := mem_baseSet_trivializationAt F₁ E₁ x₀
  have hx₂₀ : x₀ ∈ e₂.baseSet := mem_baseSet_trivializationAt F₂ E₂ x₀
  -- The identifications of the fibres over `x` and `x₀` have norm at most `r`.
  filter_upwards [h₁.eventually_norm_symmL_comp_continuousLinearMapAt_le e₁ hx₁₀ hr,
    h₂.eventually_norm_symmL_comp_continuousLinearMapAt_le e₂ hx₂₀ hr]
    with x ⟨hx₁, hb₁, ha₁⟩ ⟨hx₂, hb₂, ha₂⟩ L
  set L' := ((e₂.symmL ℝ x₀).compContinuousMultilinearMap
    (inCoordinates (E₁ := E₁) (E₂ := E₂) F₁ F₂ x₀ x x₀ x L)).compContinuousLinearMap
      fun _ ↦ e₁.continuousLinearMapAt ℝ x₀
  have hL' : L' = ((e₂.symmL ℝ x₀ ∘L e₂.continuousLinearMapAt ℝ x).compContinuousMultilinearMap
      L).compContinuousLinearMap fun _ ↦ e₁.symmL ℝ x ∘L e₁.continuousLinearMapAt ℝ x₀ := by
    ext v
    simp [L', ContinuousMultilinearMap.inCoordinates_apply, e₁, e₂]
  have hL : L = ((e₂.symmL ℝ x ∘L e₂.continuousLinearMapAt ℝ x₀).compContinuousMultilinearMap
      L').compContinuousLinearMap fun _ ↦ e₁.symmL ℝ x₀ ∘L e₁.continuousLinearMapAt ℝ x := by
    ext v
    simp only [hL', ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearMap.comp_apply, e₁.continuousLinearMapAt_symmL hx₁₀,
      e₁.symmL_continuousLinearMapAt hx₁, e₂.continuousLinearMapAt_symmL hx₂₀,
      e₂.symmL_continuousLinearMapAt hx₂]
  refine ⟨(congrArg norm hL).trans_le ?_, hL' ▸ ?_⟩
  · exact ContinuousLinearMap.norm_compContinuousMultilinearMap_compContinuousLinearMap_le _ _ _ hb₂
      fun _ ↦ ha₁
  · exact ContinuousLinearMap.norm_compContinuousMultilinearMap_compContinuousLinearMap_le _ _ _ ha₂
      fun _ ↦ hb₁

/-- The operator norm of the multilinear map between the fibres over `x₀` with the same coordinates
as `z` tends to the norm of `L₀` as `z` tends to `L₀` in the total space. -/
private theorem tendsto_norm_multilinear_inCoordinates_comp (x₀ : B)
    (L₀ : ContinuousMultilinearMap ℝ (fun _ : ι ↦ E₁ x₀) (E₂ x₀)) :
    Tendsto (fun z : TotalSpace (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)
        (fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ E₁ x) (E₂ x)) ↦
      ‖(((trivializationAt F₂ E₂ x₀).symmL ℝ x₀).compContinuousMultilinearMap
        (inCoordinates (E₁ := E₁) (E₂ := E₂) F₁ F₂ x₀ z.proj x₀ z.proj
          z.snd)).compContinuousLinearMap fun _ ↦
            (trivializationAt F₁ E₁ x₀).continuousLinearMapAt ℝ x₀‖)
      (𝓝 ⟨x₀, L₀⟩) (𝓝 ‖L₀‖) := by
  set e₁ := trivializationAt F₁ E₁ x₀
  set e₂ := trivializationAt F₂ E₂ x₀
  let G : TotalSpace (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)
      (fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ E₁ x) (E₂ x)) → ℝ := fun z ↦
    ‖((e₂.symmL ℝ x₀).compContinuousMultilinearMap
      (inCoordinates (E₁ := E₁) (E₂ := E₂) F₁ F₂ x₀ z.proj x₀ z.proj z.snd)).compContinuousLinearMap
        fun _ ↦ e₁.continuousLinearMapAt ℝ x₀‖
  -- `G` is the function in the statement, by definition.
  change Tendsto G _ _
  have h := (continuousAt_continuousMultilinearMap_bundle
    (fun z : TotalSpace (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)
      (fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ E₁ x) (E₂ x)) ↦ z)).1
      (continuousAt_id (x := ⟨x₀, L₀⟩))
  have hG' : ContinuousAt G ⟨x₀, L₀⟩ :=
    (((ContinuousMultilinearMap.compContinuousLinearMapL (F := E₂ x₀)
      fun _ : ι ↦ e₁.continuousLinearMapAt ℝ x₀).comp
        (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : ι ↦ F₁) F₂ (E₂ x₀)
          (e₂.symmL ℝ x₀))).continuous.continuousAt.comp h.2).norm
  have hval : G ⟨x₀, L₀⟩ = ‖L₀‖ := by
    refine congrArg norm (ContinuousMultilinearMap.ext fun v ↦ ?_)
    have hv (i : ι) : e₁.symmL ℝ x₀ (e₁.continuousLinearMapAt ℝ x₀ (v i)) = v i :=
      e₁.symmL_continuousLinearMapAt (mem_baseSet_trivializationAt F₁ E₁ x₀) _
    simp only [ContinuousMultilinearMap.inCoordinates_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
    rw [funext hv]
    exact e₂.symmL_continuousLinearMapAt (mem_baseSet_trivializationAt F₂ E₂ x₀) _
  exact hval ▸ hG'

/-- **The operator norm on the bundle of continuous multilinear maps is continuous.** If the norms
of the fibres of `E₁` and `E₂` are continuous fibre norms, the operator norms of the fibres
`ContinuousMultilinearMap ℝ (fun _ : ι ↦ E₁ x) (E₂ x)` vary continuously. -/
theorem IsContinuousFiberNorm.continuousFiberNorm_continuousMultilinearMap
    (h₁ : IsContinuousFiberNorm F₁ E₁ fun b ↦ normSeminorm ℝ (E₁ b))
    (h₂ : IsContinuousFiberNorm F₂ E₂ fun b ↦ normSeminorm ℝ (E₂ b)) :
    ContinuousFiberNorm (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)
      (fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ E₁ x) (E₂ x)) := by
  refine ⟨continuous_iff_continuousAt.2 fun ⟨x₀, L₀⟩ ↦ ?_⟩
  have hπ : Tendsto (TotalSpace.proj (F := ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)
      (E := fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ E₁ x) (E₂ x)))
      (𝓝 ⟨x₀, L₀⟩) (𝓝 x₀) :=
    (continuous_proj (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)
      (fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ E₁ x) (E₂ x))).tendsto _
  have hG := tendsto_norm_multilinear_inCoordinates_comp (F₁ := F₁) (F₂ := F₂) x₀ L₀
  exact tendsto_of_forall_eventually_le_pow_mul (Fintype.card ι + 1) hG fun r hr ↦
    (hπ.eventually (h₁.eventually_norm_le_and_norm_multilinear_inCoordinates_comp_le (ι := ι) h₂
      x₀ hr)).mono fun z hz ↦ hz z.snd

/-- For finite-dimensional model fibres and continuous fibre norms on `E₁` and `E₂`, the operator
norms of the fibres of the bundle of continuous multilinear maps vary continuously. -/
instance [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] [ContinuousFiberNorm F₁ E₁]
    [ContinuousFiberNorm F₂ E₂] :
    ContinuousFiberNorm (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)
      (fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ E₁ x) (E₂ x)) :=
  IsContinuousFiberNorm.continuousFiberNorm_continuousMultilinearMap
    (ContinuousFiberNorm.isContinuousFiberNorm_norm F₁ E₁)
    (ContinuousFiberNorm.isContinuousFiberNorm_norm F₂ E₂)

end TauCeti
