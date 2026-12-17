/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.IsometricAction
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Topology.VectorBundle.Section

/-!
# Isometric actions on continuous families of sections

Let a group `G` act on a space `M`, and on a vector bundle `E → M` by linear isometries of the
fibres covering this action (`TauCeti.IsometricBundleAction`), so that `g` moves a section `s` to
`y ↦ Φ g y (s (g⁻¹ • y))`. The action is continuous in the form used for the strong continuity of
its `Lᵖ`-section representation
(`TauCeti.IsometricBundleAction.continuous_lpSectionRepresentation_apply`) when moving a fixed
continuous section gives a jointly continuous family `(g, y) ↦ Φ g y (s (g⁻¹ • y))`.

This file shows that the same then holds for sections that depend on the group element: if
`(g, x) ↦ t g x` is jointly continuous and `M` is compact, so is
`(g, y) ↦ Φ g y (t g (g⁻¹ • y))`
(`TauCeti.IsometricBundleAction.continuous_totalSpaceMk_apply_apply`). Such families arise when an
operator `P` is moved by the action, `g ↦ g ∘ P ∘ g⁻¹`, and applied to a fixed section: the moved
operator applies `g` to the section `t g = P (g⁻¹ s)`, which itself varies with `g`.

Near a point `(g₀, y₀)` the family is `Φ g y (t g₀ (g⁻¹ • y))`, continuous by hypothesis, plus
`Φ g y ((t g - t g₀) (g⁻¹ • y))`, whose fibre norm is that of `(t g - t g₀) (g⁻¹ • y)` since `Φ g y`
is an isometry; on the compact `M` this tends to `0` uniformly as `g → g₀`. A fibrewise
perturbation whose fibre norm tends to `0` does not destroy continuity
(`ContinuousAt.add_totalSpace_of_tendsto_norm`), when the model fibre is finite-dimensional and the
fibre norm is continuous: in a trivialization its coordinates are bounded by a fixed multiple of
its fibre norm (`Bundle.Trivialization.exists_eventually_norm_le_mul_norm_symm`).

## Main results

* `ContinuousAt.add_totalSpace_of_tendsto_norm`: adding a map into the fibres whose fibre norm
  tends to `0` keeps a map into a vector bundle continuous.
* `Continuous.eventually_forall_norm_sub_lt`: a jointly continuous family of sections over a
  compact base converges uniformly in the fibre norm.
* `TauCeti.IsometricBundleAction.continuous_totalSpaceMk_apply_apply`: a continuous isometric
  action moves jointly continuous families of sections to jointly continuous families.
-/

public section

open Bundle Filter Topology

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] [∀ x, NormedSpace 𝕜 (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E] [TauCeti.ContinuousFiberNorm F E]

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

omit [FiniteDimensional 𝕜 F] in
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
  obtain ⟨v, hv, hvε⟩ := isCompact_univ.mem_uniformity_of_prod (q := y₀)
    (f := fun y x ↦ ‖t y x - t y₀ x‖) hK.continuousOn (Set.mem_univ y₀)
    (Metric.dist_mem_uniformity hε)
  filter_upwards [nhdsWithin_univ y₀ ▸ hv] with y hy x
  simpa using hvε y hy x (Set.mem_univ x)

namespace TauCeti.IsometricBundleAction

variable {G : Type*} [Group G] [MulAction G B] [TopologicalSpace G] [CompactSpace B]
  (Φ : IsometricBundleAction 𝕜 F E G)

variable (𝕜) in
/-- **Moving a jointly continuous family of sections.** Let a group `G` act on a vector bundle over
a compact base by fibrewise linear isometries `Φ g y : E (g⁻¹ • y) → E y`, continuously in the sense
that moving a continuous section `s` gives a jointly continuous family
`(g, y) ↦ Φ g y (s (g⁻¹ • y))`. If `(g, x) ↦ t g x` is a jointly continuous family of sections, then
`(g, y) ↦ Φ g y (t g (g⁻¹ • y))` is jointly continuous. -/
theorem continuous_totalSpaceMk_apply_apply
    (hcont : ∀ s : ∀ x, E x, Continuous (fun x ↦ TotalSpace.mk' F x (s x)) →
      Continuous fun q : G × B ↦ TotalSpace.mk' F q.2 (Φ q.1 q.2 (s (q.1⁻¹ • q.2))))
    {t : G → ∀ x, E x} (ht : Continuous fun q : G × B ↦ TotalSpace.mk' F q.2 (t q.1 q.2)) :
    Continuous fun q : G × B ↦ TotalSpace.mk' F q.2 (Φ q.1 q.2 (t q.1 (q.1⁻¹ • q.2))) := by
  refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
  have ht₀ : Continuous fun x ↦ TotalSpace.mk' F x (t q₀.1 x) :=
    ht.comp (continuous_const.prodMk continuous_id)
  -- On the compact base, `t g` tends to `t q₀.1` uniformly in the fibre norm as `g → q₀.1`, and
  -- `Φ q.1 q.2` is an isometry.
  have hd : Tendsto (fun q : G × B ↦
      ‖Φ q.1 q.2 (t q.1 (q.1⁻¹ • q.2)) - Φ q.1 q.2 (t q₀.1 (q.1⁻¹ • q.2))‖) (𝓝 q₀) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [continuous_fst.continuousAt.eventually
      (ht.eventually_forall_norm_sub_lt 𝕜 q₀.1 hε)] with q hq
    simpa [← map_sub] using hq (q.1⁻¹ • q.2)
  exact ((hcont _ ht₀).continuousAt.add_totalSpace_of_tendsto_norm 𝕜 hd).congr (by simp)

end TauCeti.IsometricBundleAction
