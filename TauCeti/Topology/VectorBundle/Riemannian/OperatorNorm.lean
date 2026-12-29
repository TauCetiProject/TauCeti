/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import TauCeti.Topology.Algebra.Order.Field

/-!
# Continuity of the operator norm on homomorphism bundles

Let `E₁` and `E₂` be vector bundles over `B` with continuous fibre norms. The bundle `Hom(E₁, E₂)`,
whose fibre over `x` is the space of continuous linear maps `E₁ x →L[ℝ] E₂ x`, carries the operator
norms of the fibre norms. This file shows that they vary continuously if the fibre norms of `E₁` and
`E₂` do so uniformly on the unit balls of the model fibres (`TauCeti.IsContinuousFiberNorm`). This
holds for continuous Riemannian bundles, and for finite-dimensional model fibres as soon as the
fibre norms are continuous on the total spaces (`TauCeti.ContinuousFiberNorm`); in these two cases
the continuity of the operator norm is an instance. In particular the operator norm of a continuous
field of linear maps, such as a one-form with values in a Riemannian bundle, is a continuous
function.

Near a point `x₀`, the trivializations at `x₀` identify the fibres over `x` with those over `x₀` by
maps whose norms, and the norms of whose inverses, are arbitrarily close to `1`
(`TauCeti.IsContinuousFiberNorm.eventually_le_mul_of_mem`). So the operator norm of `L` over `x` is,
up to a factor close to `1`, that of a linear map between the fixed fibres over `x₀` which depends
continuously on `L`.

## Main results

* `TauCeti.IsContinuousFiberNorm.eventually_norm_le_and_norm_inCoordinates_comp_le`: the comparison
  of the operator norms over `x` and `x₀`, in both directions.
* `TauCeti.IsContinuousFiberNorm.continuousFiberNorm_hom`: the operator norms vary continuously.
* `TauCeti.IsContinuousFiberNorm.exists_eventually_norm_continuousLinearMapAt_hom_le`: near each
  point of the base, the operator norm bounds the model norm of the coordinates in the
  trivialization at that point.
* the instances of `TauCeti.ContinuousFiberNorm (F₁ →L[ℝ] F₂) fun x ↦ E₁ x →L[ℝ] E₂ x` for
  continuous Riemannian bundles and for finite-dimensional model fibres.

## References

* D. Husemoller, *Fibre Bundles*, third edition, Springer GTM 20 (1994), Chapter 3, for metrics on
  vector bundles.
-/

public section

open Bundle ContinuousLinearMap Filter FiberBundle
open scoped Topology

namespace TauCeti

section Normed

variable {B : Type*} [TopologicalSpace B]

variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {E₁ : B → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, NormedSpace ℝ (E₁ x)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {E₂ : B → Type*} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, NormedSpace ℝ (E₂ x)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]

/-- Near `x₀`, the operator norm of a map `L` between the fibres over `x` and that of the map
between the fibres over `x₀` with the same coordinates in the trivializations at `x₀` agree up to a
factor `r ^ 2`, for any prescribed `r > 1`. The bound holds in both directions. -/
theorem IsContinuousFiberNorm.eventually_norm_le_and_norm_inCoordinates_comp_le
    (h₁ : IsContinuousFiberNorm F₁ E₁ fun b ↦ normSeminorm ℝ (E₁ b))
    (h₂ : IsContinuousFiberNorm F₂ E₂ fun b ↦ normSeminorm ℝ (E₂ b)) (x₀ : B) {r : ℝ}
    (hr : 1 < r) :
    ∀ᶠ x in 𝓝 x₀, ∀ L : E₁ x →L[ℝ] E₂ x,
      ‖L‖ ≤ r ^ 2 * ‖(trivializationAt F₂ E₂ x₀).symmL ℝ x₀ ∘L
        inCoordinates F₁ E₁ F₂ E₂ x₀ x x₀ x L ∘L
          (trivializationAt F₁ E₁ x₀).continuousLinearMapAt ℝ x₀‖ ∧
      ‖(trivializationAt F₂ E₂ x₀).symmL ℝ x₀ ∘L
        inCoordinates F₁ E₁ F₂ E₂ x₀ x x₀ x L ∘L
          (trivializationAt F₁ E₁ x₀).continuousLinearMapAt ℝ x₀‖ ≤ r ^ 2 * ‖L‖ := by
  set e₁ := trivializationAt F₁ E₁ x₀
  set e₂ := trivializationAt F₂ E₂ x₀
  have hx₁₀ : x₀ ∈ e₁.baseSet := mem_baseSet_trivializationAt F₁ E₁ x₀
  have hx₂₀ : x₀ ∈ e₂.baseSet := mem_baseSet_trivializationAt F₂ E₂ x₀
  -- The identifications of the fibres over `x` and `x₀` have norm at most `r`.
  filter_upwards [h₁.eventually_norm_symmL_comp_continuousLinearMapAt_le e₁ hx₁₀ hr,
    h₂.eventually_norm_symmL_comp_continuousLinearMapAt_le e₂ hx₂₀ hr]
    with x ⟨hx₁, hb₁, ha₁⟩ ⟨hx₂, hb₂, ha₂⟩ L
  set L' := e₂.symmL ℝ x₀ ∘L inCoordinates F₁ E₁ F₂ E₂ x₀ x x₀ x L ∘L
    e₁.continuousLinearMapAt ℝ x₀
  have hL' : L' = (e₂.symmL ℝ x₀ ∘L e₂.continuousLinearMapAt ℝ x) ∘L L ∘L
      (e₁.symmL ℝ x ∘L e₁.continuousLinearMapAt ℝ x₀) := by
    simp only [L', inCoordinates, ContinuousLinearMap.comp_assoc, e₁, e₂]
  have hL : L = (e₂.symmL ℝ x ∘L e₂.continuousLinearMapAt ℝ x₀) ∘L L' ∘L
      (e₁.symmL ℝ x₀ ∘L e₁.continuousLinearMapAt ℝ x) := by
    ext v
    simp only [hL', ContinuousLinearMap.comp_apply, e₁.continuousLinearMapAt_symmL hx₁₀,
      e₁.symmL_continuousLinearMapAt hx₁, e₂.continuousLinearMapAt_symmL hx₂₀,
      e₂.symmL_continuousLinearMapAt hx₂]
  have key {G₁ G₂ G₃ G₄ : Type _} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
      [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [NormedAddCommGroup G₃] [NormedSpace ℝ G₃]
      [NormedAddCommGroup G₄] [NormedSpace ℝ G₄] (P : G₃ →L[ℝ] G₄) (Q : G₂ →L[ℝ] G₃)
      (R : G₁ →L[ℝ] G₂) (hP : ‖P‖ ≤ r) (hR : ‖R‖ ≤ r) : ‖P ∘L Q ∘L R‖ ≤ r ^ 2 * ‖Q‖ := by
    calc ‖P ∘L Q ∘L R‖ ≤ r * (‖Q‖ * r) :=
          (opNorm_comp_le _ _).trans (by gcongr; exact (opNorm_comp_le _ _).trans (by gcongr))
      _ = r ^ 2 * ‖Q‖ := by ring
  exact ⟨(congrArg norm hL).trans_le (key _ _ _ hb₂ ha₁), hL' ▸ key _ _ _ ha₂ hb₁⟩

/-- **The operator norm on a homomorphism bundle is continuous.** If the norms of the fibres of
`E₁` and `E₂` are continuous fibre norms, the operator norms of the fibres `E₁ x →L[ℝ] E₂ x` vary
continuously. -/
theorem IsContinuousFiberNorm.continuousFiberNorm_hom
    (h₁ : IsContinuousFiberNorm F₁ E₁ fun b ↦ normSeminorm ℝ (E₁ b))
    (h₂ : IsContinuousFiberNorm F₂ E₂ fun b ↦ normSeminorm ℝ (E₂ b)) :
    ContinuousFiberNorm (F₁ →L[ℝ] F₂) (fun x ↦ E₁ x →L[ℝ] E₂ x) := by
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
  exact tendsto_of_forall_eventually_le_pow_mul 2 hG fun r hr ↦
    (hπ.eventually (h₁.eventually_norm_le_and_norm_inCoordinates_comp_le h₂ x₀ hr)).mono
      fun z hz ↦ hz z.snd

/-- **The trivializations of a homomorphism bundle are locally bounded.** If the norms of the fibres
of `E₁` and `E₂` are continuous fibre norms, there is a constant `C` such that for all `x` near `x₀`
the coordinates of every `L : E₁ x →L[ℝ] E₂ x` in the trivialization at `x₀` have norm at most
`C * ‖L‖`. -/
theorem IsContinuousFiberNorm.exists_eventually_norm_continuousLinearMapAt_hom_le
    (h₁ : IsContinuousFiberNorm F₁ E₁ fun b ↦ normSeminorm ℝ (E₁ b))
    (h₂ : IsContinuousFiberNorm F₂ E₂ fun b ↦ normSeminorm ℝ (E₂ b)) (x₀ : B) :
    ∃ C, ∀ᶠ x in 𝓝 x₀, ∀ L : E₁ x →L[ℝ] E₂ x,
      ‖(trivializationAt (F₁ →L[ℝ] F₂) (fun x ↦ E₁ x →L[ℝ] E₂ x) x₀).continuousLinearMapAt ℝ x L‖ ≤
        C * ‖L‖ := by
  set e₁ := trivializationAt F₁ E₁ x₀
  set e₂ := trivializationAt F₂ E₂ x₀
  have hx₁₀ : x₀ ∈ e₁.baseSet := mem_baseSet_trivializationAt F₁ E₁ x₀
  have hx₂₀ : x₀ ∈ e₂.baseSet := mem_baseSet_trivializationAt F₂ E₂ x₀
  obtain ⟨_, -, C₁, h₁⟩ := h₁.eventually_bounds e₁ hx₁₀
  obtain ⟨c₂, hc₂, _, h₂⟩ := h₂.eventually_bounds e₂ hx₂₀
  refine ⟨c₂⁻¹ * |C₁|, ?_⟩
  filter_upwards [e₁.open_baseSet.mem_nhds hx₁₀, e₂.open_baseSet.mem_nhds hx₂₀, h₁, h₂]
    with x hx₁ hx₂ hb₁ hb₂ L
  simp only [coe_normSeminorm] at hb₁ hb₂
  rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _
    (by simpa [e₁, e₂] using ⟨hx₁, hx₂⟩)]
  simp only [hom_trivializationAt, Trivialization.continuousLinearMap_apply]
  refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv := (hb₂ (e₂.continuousLinearMapAt ℝ x (L (e₁.symmL ℝ x v)))).1
  rw [e₂.symmL_continuousLinearMapAt hx₂, ← le_inv_mul_iff₀ hc₂] at hv
  calc
    _ ≤ c₂⁻¹ * ‖L (e₁.symmL ℝ x v)‖ := hv
    _ ≤ c₂⁻¹ * (‖L‖ * (|C₁| * ‖v‖)) := by
      gcongr
      refine (L.le_opNorm _).trans ?_
      gcongr
      exact (hb₁ v).2.trans (by gcongr; exact le_abs_self C₁)
    _ = c₂⁻¹ * |C₁| * ‖L‖ * ‖v‖ := by ring

/-- For finite-dimensional model fibres and continuous fibre norms on `E₁` and `E₂`, the operator
norms of the fibres `E₁ x →L[ℝ] E₂ x` vary continuously. -/
instance [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] [ContinuousFiberNorm F₁ E₁]
    [ContinuousFiberNorm F₂ E₂] : ContinuousFiberNorm (F₁ →L[ℝ] F₂) (fun x ↦ E₁ x →L[ℝ] E₂ x) :=
  (ContinuousFiberNorm.isContinuousFiberNorm_norm F₁ E₁).continuousFiberNorm_hom
    (ContinuousFiberNorm.isContinuousFiberNorm_norm F₂ E₂)

end Normed

section Riemannian

variable {B : Type*} [TopologicalSpace B]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {E₁ : B → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℝ (E₁ x)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  [IsContinuousRiemannianBundle F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {E₂ : B → Type*} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, InnerProductSpace ℝ (E₂ x)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
  [IsContinuousRiemannianBundle F₂ E₂]

/-- For continuous Riemannian bundles `E₁` and `E₂`, with model fibres of any dimension, the
operator norms of the fibres `E₁ x →L[ℝ] E₂ x` vary continuously. -/
instance : ContinuousFiberNorm (F₁ →L[ℝ] F₂) (fun x ↦ E₁ x →L[ℝ] E₂ x) :=
  (isContinuousFiberNorm_norm F₁ E₁).continuousFiberNorm_hom (isContinuousFiberNorm_norm F₂ E₂)

end Riemannian

end TauCeti
