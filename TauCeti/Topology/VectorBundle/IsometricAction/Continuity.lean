/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.IsometricAction
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import TauCeti.Topology.VectorBundle.Riemannian.Hermitian.Convergence

/-!
# Isometric actions on continuous families of sections

Let a group `G` act on a space `M`, and on a vector bundle `E → M` by linear isometries of the
fibres covering this action (`TauCeti.IsometricBundleAction`), so that `g` moves a section `s` to
`y ↦ Φ g y (s (g⁻¹ • y))`. The action is continuous in the form used here when moving a fixed
continuous section gives a jointly continuous family `(g, y) ↦ Φ g y (s (g⁻¹ • y))`; for smooth
sections this is the hypothesis of the strong continuity of its `Lᵖ`-section representation
(`TauCeti.IsometricBundleAction.continuous_lpSectionRepresentation_apply`).

This file shows that the same then holds for sections that depend on the group element: if
`(g, x) ↦ t g x` is jointly continuous and `M` is compact, so is
`(g, y) ↦ Φ g y (t g (g⁻¹ • y))`
(`TauCeti.IsometricBundleAction.continuous_totalSpaceMk_apply_apply`). Such families arise when an
operator `P` is moved by the action, `g ↦ g ∘ P ∘ g⁻¹`, and applied to a fixed section: the moved
operator applies `g` to the section `t g = P (g⁻¹ s)`, which itself varies with `g`.

Near a point `(g₀, y₀)` the family is `Φ g y (t g₀ (g⁻¹ • y))`, continuous by hypothesis, plus
`Φ g y ((t g - t g₀) (g⁻¹ • y))`, whose fibre norm is that of `(t g - t g₀) (g⁻¹ • y)` since `Φ g y`
is an isometry; on the compact `M` this tends to `0` uniformly as `g → g₀`
(`Continuous.eventually_forall_norm_sub_lt`). A fibrewise perturbation whose fibre norm tends to
`0` does not destroy continuity (`ContinuousAt.add_totalSpace_of_tendsto_norm`), when the model
fibre is finite-dimensional and the fibre norm is continuous.

## Main results

* `TauCeti.IsometricBundleAction.continuous_totalSpaceMk_apply_apply`: a continuous isometric
  action moves jointly continuous families of sections to jointly continuous families.
-/

public section

open Bundle Filter Topology

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] [∀ x, NormedSpace 𝕜 (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E] [TauCeti.ContinuousFiberNorm F E]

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
