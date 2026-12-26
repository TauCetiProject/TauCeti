/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# Continuity of the operator norm on homomorphism bundles

Let `E₁` and `E₂` be continuous Riemannian vector bundles over `B`. The bundle `Hom(E₁, E₂)`, whose
fibre over `x` is the space of continuous linear maps `E₁ x →L[ℝ] E₂ x`, carries the operator norms
of the fibre metrics. This file shows that they vary continuously, as an instance of
`TauCeti.ContinuousFiberNorm`. In particular the operator norm of a continuous field of linear
maps, such as a one-form with values in a Riemannian bundle, is a continuous function.

Near a point `x₀`, the trivializations at `x₀` identify the fibres over `x` with those over `x₀` by
maps whose norms, and the norms of whose inverses, are arbitrarily close to `1`
(`eventually_norm_symmL_trivializationAt_self_comp_lt`,
`eventually_norm_symmL_trivializationAt_comp_self_lt`). So the operator norm of `L` over `x` is, up
to a factor close to `1`, that of a linear map between the fixed fibres over `x₀` which depends
continuously on `L`.

## Main results

* the instance `TauCeti.ContinuousFiberNorm (F₁ →L[ℝ] F₂) fun x ↦ E₁ x →L[ℝ] E₂ x`.

## References

* D. Husemoller, *Fibre Bundles*, third edition, Springer GTM 20 (1994), Chapter 3, for metrics on
  vector bundles.
-/

public section

open Bundle ContinuousLinearMap Filter FiberBundle
open scoped Topology

namespace TauCeti

variable {B : Type*} [TopologicalSpace B]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {E₁ : B → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℝ (E₁ x)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  [IsContinuousRiemannianBundle F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {E₂ : B → Type*} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, InnerProductSpace ℝ (E₂ x)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
  [IsContinuousRiemannianBundle F₂ E₂]

/-- Near `x₀`, the operator norm of a map `L` between the fibres over `x` is, up to a factor `r > 1`
as close to `1` as desired, the operator norm of the map between the fibres over `x₀` with the same
coordinates in the trivializations at `x₀`. -/
theorem eventually_norm_le_mul_norm_inCoordinates_comp (x₀ : B) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ x in 𝓝 x₀, ∀ L : E₁ x →L[ℝ] E₂ x,
      ‖L‖ ≤ r * ‖(trivializationAt F₂ E₂ x₀).symmL ℝ x₀ ∘L
        inCoordinates F₁ E₁ F₂ E₂ x₀ x x₀ x L ∘L
          (trivializationAt F₁ E₁ x₀).continuousLinearMapAt ℝ x₀‖ * r ∧
      ‖(trivializationAt F₂ E₂ x₀).symmL ℝ x₀ ∘L
        inCoordinates F₁ E₁ F₂ E₂ x₀ x x₀ x L ∘L
          (trivializationAt F₁ E₁ x₀).continuousLinearMapAt ℝ x₀‖ ≤ r * ‖L‖ * r := by
  set e₁ := trivializationAt F₁ E₁ x₀
  set e₂ := trivializationAt F₂ E₂ x₀
  have h₁ : x₀ ∈ e₁.baseSet := mem_baseSet_trivializationAt F₁ E₁ x₀
  have h₂ : x₀ ∈ e₂.baseSet := mem_baseSet_trivializationAt F₂ E₂ x₀
  filter_upwards [e₁.open_baseSet.mem_nhds h₁, e₂.open_baseSet.mem_nhds h₂,
    eventually_norm_symmL_trivializationAt_self_comp_lt F₁ E₁ x₀ hr,
    eventually_norm_symmL_trivializationAt_comp_self_lt F₁ E₁ x₀ hr,
    eventually_norm_symmL_trivializationAt_self_comp_lt F₂ E₂ x₀ hr,
    eventually_norm_symmL_trivializationAt_comp_self_lt F₂ E₂ x₀ hr]
    with x hx₁ hx₂ ha₁ hb₁ ha₂ hb₂ L
  have hr0 : 0 ≤ r := zero_le_one.trans hr.le
  set L' := e₂.symmL ℝ x₀ ∘L inCoordinates F₁ E₁ F₂ E₂ x₀ x x₀ x L ∘L
    e₁.continuousLinearMapAt ℝ x₀
  have hL' : L' = (e₂.symmL ℝ x₀ ∘L e₂.continuousLinearMapAt ℝ x) ∘L L ∘L
      (e₁.symmL ℝ x ∘L e₁.continuousLinearMapAt ℝ x₀) := rfl
  have hL : L = (e₂.symmL ℝ x ∘L e₂.continuousLinearMapAt ℝ x₀) ∘L L' ∘L
      (e₁.symmL ℝ x₀ ∘L e₁.continuousLinearMapAt ℝ x) := by
    ext v
    simp only [hL', ContinuousLinearMap.comp_apply, e₁.continuousLinearMapAt_symmL h₁,
      e₁.symmL_continuousLinearMapAt hx₁, e₂.continuousLinearMapAt_symmL h₂,
      e₂.symmL_continuousLinearMapAt hx₂]
  have key {G₁ G₂ G₃ G₄ : Type _} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
      [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [NormedAddCommGroup G₃] [NormedSpace ℝ G₃]
      [NormedAddCommGroup G₄] [NormedSpace ℝ G₄] (P : G₃ →L[ℝ] G₄) (Q : G₂ →L[ℝ] G₃)
      (R : G₁ →L[ℝ] G₂) (hP : ‖P‖ < r) (hR : ‖R‖ < r) : ‖P ∘L Q ∘L R‖ ≤ r * ‖Q‖ * r := by
    refine (opNorm_comp_le _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul hP.le ((opNorm_comp_le _ _).trans (by gcongr)) (norm_nonneg _) hr0
  exact ⟨(congrArg norm hL).trans_le (key _ _ _ hb₂ ha₁), hL' ▸ key _ _ _ ha₂ hb₁⟩

/-- **The operator norm on a homomorphism bundle is continuous.** For continuous Riemannian bundles
`E₁` and `E₂`, the operator norms of the fibres `E₁ x →L[ℝ] E₂ x` vary continuously. -/
instance : ContinuousFiberNorm (F₁ →L[ℝ] F₂) (fun x ↦ E₁ x →L[ℝ] E₂ x) := by
  refine ⟨continuous_iff_continuousAt.2 fun ⟨x₀, L₀⟩ ↦ ?_⟩
  set e₁ := trivializationAt F₁ E₁ x₀
  set e₂ := trivializationAt F₂ E₂ x₀
  -- The norm of the map over `x₀` with the same coordinates is continuous, with value `‖L₀‖`.
  let G : TotalSpace (F₁ →L[ℝ] F₂) (fun x ↦ E₁ x →L[ℝ] E₂ x) → ℝ := fun z ↦
    ‖e₂.symmL ℝ x₀ ∘L inCoordinates F₁ E₁ F₂ E₂ x₀ z.proj x₀ z.proj z.snd ∘L
      e₁.continuousLinearMapAt ℝ x₀‖
  have hπ : Tendsto (TotalSpace.proj (F := F₁ →L[ℝ] F₂) (E := fun x ↦ E₁ x →L[ℝ] E₂ x))
      (𝓝 ⟨x₀, L₀⟩) (𝓝 x₀) :=
    (continuous_proj (F₁ →L[ℝ] F₂) (fun x ↦ E₁ x →L[ℝ] E₂ x)).tendsto _
  have hG : Tendsto G (𝓝 ⟨x₀, L₀⟩) (𝓝 ‖L₀‖) := by
    have h := (continuousAt_hom_bundle (RingHom.id ℝ) (fun z : TotalSpace (F₁ →L[ℝ] F₂)
      (fun x ↦ E₁ x →L[ℝ] E₂ x) ↦ z)).1 (continuousAt_id (x := ⟨x₀, L₀⟩))
    have hG' : ContinuousAt G ⟨x₀, L₀⟩ :=
      (continuousAt_const.clm_comp (h.2.clm_comp continuousAt_const)).norm
    have hval : G ⟨x₀, L₀⟩ = ‖L₀‖ := by
      refine congrArg norm (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [inCoordinates, ContinuousLinearMap.comp_apply]
      rw [e₁.symmL_continuousLinearMapAt (mem_baseSet_trivializationAt F₁ E₁ x₀),
        e₂.symmL_continuousLinearMapAt (mem_baseSet_trivializationAt F₂ E₂ x₀)]
    exact hval ▸ hG'
  have hsq (c : ℝ) : Tendsto (fun r : ℝ ↦ r * c * r) (𝓝[>] 1) (𝓝 c) := by
    have : ContinuousAt (fun r : ℝ ↦ r * c * r) 1 := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨r, hra, hr⟩ := (((hsq a).eventually (eventually_lt_nhds ha)).and
      self_mem_nhdsWithin).exists
    have hr0 : 0 < r := zero_lt_one.trans hr
    filter_upwards [hG.eventually (eventually_gt_nhds hra),
      hπ.eventually (eventually_norm_le_mul_norm_inCoordinates_comp (F₁ := F₁) (F₂ := F₂) (E₁ := E₁)
        (E₂ := E₂) x₀ hr)]
      with z hz hz'
    have h := hz.trans_le (hz' z.snd).2
    exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_right h hr0.le) hr0.le
  · obtain ⟨r, hrb, hr⟩ := (((hsq ‖L₀‖).eventually (eventually_lt_nhds hb)).and
      self_mem_nhdsWithin).exists
    have hlim : Tendsto (fun z ↦ r * G z * r) (𝓝 ⟨x₀, L₀⟩) (𝓝 (r * ‖L₀‖ * r)) :=
      (hG.const_mul r).mul_const r
    filter_upwards [hlim.eventually (eventually_lt_nhds hrb),
      hπ.eventually (eventually_norm_le_mul_norm_inCoordinates_comp (F₁ := F₁) (F₂ := F₂) (E₁ := E₁)
        (E₂ := E₂) x₀ hr)]
      with z hz hz'
    exact (hz' z.snd).1.trans_lt hz

end TauCeti
