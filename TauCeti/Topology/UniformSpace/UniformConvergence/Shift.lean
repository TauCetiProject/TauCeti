/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Group
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Shifting and reflecting the index of a uniformly convergent family

For a family `F i` indexed by an ordered additive group, such as the loops `t ↦ u(s, t)` of a map
on a cylinder indexed by `s ∈ ℝ`, shifting the index by a constant `c` does not change uniform
convergence as `i → ∞` (`TauCeti.tendstoUniformlyOn_atTop_comp_add_const_iff`) or as `i → -∞`
(`TauCeti.tendstoUniformlyOn_atBot_comp_add_const_iff`): the translation by `c` maps `atTop` and
`atBot` into themselves, and so does its inverse. Reflecting the index and the variable,
`(i, a) ↦ (-i, -a)`, exchanges uniform convergence as `i → -∞` with uniform convergence of the
reflected family to the reflected limit as `i → ∞`
(`TauCeti.tendstoUniformly_atBot_iff_atTop_comp_neg`).
-/

public section

open Filter

namespace TauCeti

variable {ι α β : Type*} [AddCommGroup ι] [PartialOrder ι] [IsOrderedAddMonoid ι]
  [UniformSpace β] {F : ι → α → β} {f : α → β} {s : Set α}

/-- Shifting the index by a constant does not change uniform convergence along `atTop`. -/
theorem tendstoUniformlyOn_atTop_comp_add_const_iff (c : ι) :
    TendstoUniformlyOn (fun i ↦ F (i + c)) f atTop s ↔ TendstoUniformlyOn F f atTop s := by
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦
    (tendsto_atTop_add_const_right atTop c tendsto_id).eventually (h u hu)⟩
  simpa only [id_eq, neg_add_cancel_right] using
    (tendsto_atTop_add_const_right atTop (-c) tendsto_id).eventually (h u hu)

/-- Shifting the index by a constant does not change uniform convergence along `atBot`. -/
theorem tendstoUniformlyOn_atBot_comp_add_const_iff (c : ι) :
    TendstoUniformlyOn (fun i ↦ F (i + c)) f atBot s ↔ TendstoUniformlyOn F f atBot s := by
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦
    (tendsto_atBot_add_const_right atBot c tendsto_id).eventually (h u hu)⟩
  simpa only [id_eq, neg_add_cancel_right] using
    (tendsto_atBot_add_const_right atBot (-c) tendsto_id).eventually (h u hu)

/-- **Reflecting a uniformly convergent family.** A family `F i` converges uniformly to `f` as
`i → -∞` exactly when the reflected family `a ↦ F (-i) (-a)` converges uniformly to `a ↦ f (-a)` as
`i → ∞`. -/
theorem tendstoUniformly_atBot_iff_atTop_comp_neg [InvolutiveNeg α] :
    TendstoUniformly F f atBot ↔
      TendstoUniformly (fun i a ↦ F (-i) (-a)) (fun a ↦ f (-a)) atTop := by
  refine ⟨fun h u hu ↦ (tendsto_neg_atTop_atBot.eventually (h u hu)).mono fun i hi a ↦ hi (-a),
    fun h u hu ↦ (tendsto_neg_atBot_atTop.eventually (h u hu)).mono fun i hi a ↦ ?_⟩
  simpa only [neg_neg] using hi (-a)

end TauCeti
