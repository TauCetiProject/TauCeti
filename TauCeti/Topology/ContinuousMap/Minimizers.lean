/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.CompactOpen

/-!
# Minimizers of continuous maps

If every `Iic a` is closed in `α`, the minimizers `{s | ∀ t, f s ≤ f t}` of a continuous map
`f : X → α` form a closed set. For order-closed `α`, when evaluation is continuous, the pairs
`(f, s)` of a map and a minimizer form a closed subset of `C(X, α) × X`. On a compact space `X`,
approximate minimizers of maps converging to `f` converge to the set of minimizers of `f`.

## Main results

* `Continuous.isClosed_setOf_forall_apply_le`: the minimizers of a continuous map form a closed
  set.
* `TauCeti.isClosed_setOf_forall_le`: the minimizer relation is closed.
* `Filter.Tendsto.nhdsSet_setOf_forall_le`: approximate minimizers of maps converging to `f`
  converge to the set of minimizers of `f`.
-/

public section

open Filter Set Topology

variable {X : Type*} [TopologicalSpace X]

/-- If every `Iic a` is closed, the minimizers of a continuous map form a closed set. -/
theorem Continuous.isClosed_setOf_forall_apply_le {α : Type*} [TopologicalSpace α] [Preorder α]
    [ClosedIicTopology α] {f : X → α} (hf : Continuous f) :
    IsClosed {s | ∀ t, f s ≤ f t} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun t ↦ (isClosed_Iic (a := f t)).preimage hf

namespace TauCeti

/-- When evaluation is continuous, the pairs of a continuous map and a minimizer of the map
form a closed set. -/
theorem isClosed_setOf_forall_le {α : Type*} [TopologicalSpace α] [Preorder α]
    [OrderClosedTopology α] [LocallyCompactPair X α] :
    IsClosed {p : C(X, α) × X | ∀ t, p.1 p.2 ≤ p.1 t} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun t ↦ isClosed_le continuous_eval
    (continuous_eval.comp (continuous_fst.prodMk continuous_const))

end TauCeti

/-- **Approximate minimizers converge to the minimizers.** On a compact space, if continuous maps
`h a` converge to `f` and `u a` is an `ε a`-minimizer of `h a`, with `ε a → 0`, then `u a`
converges to the set of minimizers of `f`. -/
theorem Filter.Tendsto.nhdsSet_setOf_forall_le {α : Type*} [TopologicalSpace α] [Preorder α]
    [OrderClosedTopology α] [AddZeroClass α] [ContinuousAdd α] [CompactSpace X] {β : Type*}
    {l : Filter β} {h : β → C(X, α)} {f : C(X, α)} (hh : Tendsto h l (𝓝 f)) {ε : β → α}
    (hε : Tendsto ε l (𝓝 0)) {u : β → X} (hu : ∀ a t, h a (u a) ≤ h a t + ε a) :
    Tendsto u l (𝓝ˢ {s | ∀ t, f s ≤ f t}) := by
  refine (hasBasis_nhdsSet _).tendsto_right_iff.2 fun V ⟨hV, hMV⟩ ↦ ?_
  -- For `x` outside `V`, the maps `h a` eventually have no `ε a`-minimum value near `f x`.
  have key (x) (hx : x ∈ Vᶜ) : ∃ U, IsOpen U ∧ f x ∈ U ∧
      ∀ᶠ a in l, ∀ y ∈ U, ∃ t, ¬ y ≤ h a t + ε a := by
    obtain ⟨t, ht⟩ := not_forall.1 (mt (@hMV x) hx)
    have hlim : Tendsto (fun a ↦ h a t + ε a) l (𝓝 (f t)) := by
      simpa using (((continuous_eval_const t).tendsto f).comp hh).add hε
    have hpair : ∀ᶠ p : α × α in 𝓝 (f x, f t), ¬ p.1 ≤ p.2 :=
      (isClosed_le continuous_fst continuous_snd).isOpen_compl.eventually_mem ht
    obtain ⟨U, W, hU, hxU, hW, htW, hUW⟩ := mem_nhds_prod_iff'.1 hpair
    exact ⟨U, hU, hxU, (hlim.eventually (hW.mem_nhds htW)).mono fun a ha y hy ↦
      ⟨t, hUW (mk_mem_prod hy ha)⟩⟩
  choose! U hUo hfU hU using key
  -- Finitely many of these neighbourhoods contain the values of `f`, hence of `h a`, outside `V`.
  obtain ⟨T, hTV, hT, hcov⟩ := hV.isClosed_compl.isCompact.elim_finite_subcover_image
    (fun x hx ↦ (hUo x hx).preimage f.continuous) fun x hx ↦ mem_biUnion hx (hfU x hx)
  have hmaps : ∀ᶠ a in l, MapsTo (h a) Vᶜ (⋃ x ∈ T, U x) :=
    hh.eventually (ContinuousMap.eventually_mapsTo hV.isClosed_compl.isCompact
      (isOpen_biUnion fun x hx ↦ hUo x (hTV hx)) fun x hx ↦ by simpa using hcov hx)
  filter_upwards [hmaps, (eventually_all_finite hT).2 fun x hx ↦ hU x (hTV hx)] with a ha hno
  by_contra hua
  obtain ⟨x, hxT, hx⟩ := mem_iUnion₂.1 (ha hua)
  obtain ⟨t, ht⟩ := hno x hxT _ hx
  exact ht (hu a t)
