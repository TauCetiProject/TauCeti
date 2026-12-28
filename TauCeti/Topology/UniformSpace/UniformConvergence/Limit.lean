/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.Equicontinuity

/-!
# Limits along a filter and uniform convergence

For any filter `l` on the domain `α` and any continuous assignment `g` of a prospective limit
to each function, the functions `f` tending to `g f` along `l` form a closed subset of the space
`α →ᵤ β` of functions with the topology of uniform convergence. Taking `g` constant, the
functions tending to a fixed value form a closed subset.

This is Mathlib's `Equicontinuous.isClosed_setOfPred_tendsto` applied to the evaluation maps
`f ↦ f a`, which form an equicontinuous family on `α →ᵤ β`.

If a family of functions converges uniformly to a function with limit `b` at infinity, then
eventually all of them lie in a given neighbourhood of `b` from a common point on
(`TendstoUniformly.exists_eventually_forall_ge_mem`).
-/

public section

open Filter Topology UniformConvergence

namespace UniformFun

variable {α β : Type*} [UniformSpace β] {l : Filter α} {g : (α →ᵤ β) → β}

/-- For a continuous `g : (α →ᵤ β) → β`, the functions `f` tending to `g f` along a filter form
a closed subset for uniform convergence. In particular (`g` constant) so do the functions with a
prescribed limit. No separation or completeness assumption on the codomain is needed. -/
theorem isClosed_setOfPred_tendsto (hg : Continuous g) :
    IsClosed {f : α →ᵤ β | Tendsto (toFun f) l (𝓝 (g f))} := by
  -- The evaluation maps are equicontinuous: by `equicontinuous_iff_continuous` this says that
  -- `ofFun ∘ Function.swap (fun a f ↦ toFun f a)`, which unfolds to the identity of `α →ᵤ β`,
  -- is continuous.
  have h : Equicontinuous fun (a : α) (f : α →ᵤ β) ↦ toFun f a :=
    equicontinuous_iff_continuous.mpr continuous_id
  exact h.isClosed_setOfPred_tendsto hg

end UniformFun

/-- Let functions `F i` on a directed preorder converge uniformly to `f`, and let `f t → b` as
`t → ∞`. Then for every neighbourhood `U` of `b` there is one `T` such that, eventually in `i`,
`F i t ∈ U` for all `t ≥ T`. For a family continuous in a parameter in the uniform sense, the point
from which on it stays in `U` can thus be chosen locally uniformly in the parameter. -/
theorem TendstoUniformly.exists_eventually_forall_ge_mem {ι α β : Type*} [UniformSpace β]
    [Preorder α] [IsDirectedOrder α] [Nonempty α] {l : Filter ι} {F : ι → α → β} {f : α → β}
    (hF : TendstoUniformly F f l) {b : β} (hf : Tendsto f atTop (𝓝 b)) {U : Set β}
    (hU : U ∈ 𝓝 b) : ∃ T, ∀ᶠ i in l, ∀ t, T ≤ t → F i t ∈ U := by
  have h : Tendsto (fun q : ι × α ↦ F q.1 q.2) (l ×ˢ atTop) (𝓝 b) :=
    (hf.comp tendsto_snd).congr_uniformity (hF.tendstoUniformlyOnFilter.mono_right le_top)
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 (h.eventually hU)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hq
  exact ⟨T, hp.mono fun i hi t ht ↦ hpq hi (hT t ht)⟩
