/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import TauCeti.Topology.UniformSpace.HeineCantor
import TauCeti.Topology.VectorBundle.Section.Basic

/-!
# Convergence in the fibre norm of a vector bundle

Let `E → B` be a vector bundle whose fibre norm is continuous on the total space
(`TauCeti.ContinuousFiberNorm`). This file records two consequences for maps into the fibres.

A fibrewise perturbation whose fibre norm tends to `0` does not destroy continuity
(`ContinuousAt.add_totalSpace_of_tendsto_norm`), when the model fibre is finite-dimensional: in a
trivialization its coordinates are bounded by a fixed multiple of its fibre norm
(`Bundle.Trivialization.exists_eventually_norm_le_mul_norm_symm`).

A jointly continuous family `(y, x) ↦ t y x` of sections over a compact base converges uniformly
in the fibre norm, `t y → t y₀` as `y → y₀` (`Continuous.eventually_forall_norm_sub_lt`): the
fibre norm of `t y x - t y₀ x` is jointly continuous, and a jointly continuous family converges
uniformly on compact sets (`Continuous.tendstoUniformlyOn_of_tendsto`).

## Main results

* `ContinuousAt.add_totalSpace_of_tendsto_norm`: adding a map into the fibres whose fibre norm
  tends to `0` keeps a map into a vector bundle continuous.
* `Continuous.eventually_forall_norm_sub_lt`: a jointly continuous family of sections over a
  compact base converges uniformly in the fibre norm.
-/

public section

open Bundle Filter Topology

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [FiberBundle F E] [TauCeti.ContinuousFiberNorm F E]

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [∀ x, NormedSpace 𝕜 (E x)] [VectorBundle 𝕜 F E]

variable (𝕜) in
include 𝕜 in
/-- **A fibrewise perturbation with vanishing norm keeps continuity.** Let `s` and `d` be maps into
the fibres of a vector bundle with finite-dimensional model fibre and continuous fibre norm, over a
common base map `b`. If `s` is continuous at `x₀` and the fibre norm of `d` tends to `0` at `x₀`,
then `s + d` is continuous at `x₀`. -/
theorem ContinuousAt.add_totalSpace_of_tendsto_norm {X : Type*} [TopologicalSpace X] {b : X → B}
    {s d : ∀ y, E (b y)} {x₀ : X} (hs : ContinuousAt (fun y ↦ TotalSpace.mk' F (b y) (s y)) x₀)
    (hd : Tendsto (fun y ↦ ‖d y‖) (𝓝 x₀) (𝓝 0)) :
    ContinuousAt (fun y ↦ TotalSpace.mk' F (b y) (s y + d y)) x₀ := by
  obtain ⟨hb, hs'⟩ := (FiberBundle.continuousAt_totalSpace F _).1 hs
  set e := trivializationAt F E (b x₀)
  have hx₀ : b x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (b x₀)
  have hmem : ∀ᶠ y in 𝓝 x₀, b y ∈ e.baseSet := hb (e.open_baseSet.mem_nhds hx₀)
  have hd₀ : d x₀ = 0 :=
    norm_eq_zero.1 (tendsto_nhds_unique (tendsto_pure_nhds _ x₀) (hd.mono_left (pure_le_nhds x₀)))
  -- In the trivialization at `b x₀`, the coordinates of `d y` are bounded by a fixed multiple of
  -- its fibre norm, so they tend to `0`.
  obtain ⟨C, hC⟩ := e.exists_eventually_norm_le_mul_norm_symm 𝕜 hx₀
  have hcd : Tendsto (fun y ↦ e.continuousLinearMapAt 𝕜 (b y) (d y)) (𝓝 x₀) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hd.const_mul C)
    filter_upwards [hb.eventually hC, hmem] with y hy hyb
    have h := hy (e.continuousLinearMapAt 𝕜 (b y) (d y))
    rwa [← e.symmL_apply (R := 𝕜) hyb, e.symmL_continuousLinearMapAt hyb] at h
  refine (FiberBundle.continuousAt_totalSpace F _).2 ⟨hb, ?_⟩
  have hval : (e (TotalSpace.mk' F (b x₀) (s x₀ + d x₀))).2 =
      (e (TotalSpace.mk' F (b x₀) (s x₀))).2 + 0 := by
    rw [hd₀, add_zero, add_zero]
  rw [ContinuousAt, hval]
  refine (hs'.tendsto.add hcd).congr' ?_
  filter_upwards [hmem] with y hy
  rw [TotalSpace.mk', ← e.continuousLinearMapAt_apply_of_mem (R := 𝕜) hy,
    ← e.continuousLinearMapAt_apply_of_mem (R := 𝕜) hy, map_add]

end RCLike

section NontriviallyNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [∀ x, NormedSpace 𝕜 (E x)]
  [VectorBundle 𝕜 F E]

variable (𝕜) in
include 𝕜 in
/-- **Uniform convergence of a jointly continuous family of sections over a compact base.** If
`(y, x) ↦ t y x` is a jointly continuous family of sections of a vector bundle with continuous
fibre norm over a compact base, then `t y` tends to `t y₀` uniformly in the fibre norm as
`y → y₀`. -/
theorem Continuous.eventually_forall_norm_sub_lt [CompactSpace B] {X : Type*} [TopologicalSpace X]
    {t : X → ∀ x, E x} (ht : Continuous fun q : X × B ↦ TotalSpace.mk' F q.2 (t q.1 q.2))
    (y₀ : X) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y in 𝓝 y₀, ∀ x, ‖t y x - t y₀ x‖ < ε := by
  have hK : Continuous fun q : X × B ↦ ‖t q.1 q.2 - t y₀ q.2‖ :=
    (ht.sub_totalSpace 𝕜 ((ht.comp (continuous_const.prodMk continuous_id)).comp
      continuous_snd)).norm_bundle_of_continuousFiberNorm
  refine (Metric.tendstoUniformlyOn_iff.1 (hK.tendstoUniformlyOn_of_tendsto
    (Φ := fun y x ↦ ‖t y x - t y₀ x‖) isCompact_univ tendsto_id) ε hε).mono fun y hy x ↦ ?_
  simpa using hy x (Set.mem_univ x)

end NontriviallyNormedField
