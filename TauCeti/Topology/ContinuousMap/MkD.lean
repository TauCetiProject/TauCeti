/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CompactOpen

/-!
# Totalized composition with a continuous map

For a function `f` which is continuous only on a set `s`, the composition `f ∘ h` with a continuous
map `h` is totalized by `ContinuousMap.mkD (f ∘ h) default`, which is `f ∘ h` when that is
continuous and `default` otherwise.

## Main results

* `ContinuousOn.mkD_comp_apply`: if `h` has values in `s`, the totalized composition has the values
  of `f ∘ h`.
* `ContinuousOn.continuousOn_mkD_comp`: the totalized composition depends continuously on `h`, in
  the compact-open topology, on the set of the continuous maps with values in `s`.
* `ContinuousMap.eventually_mkD_comp_apply`: on a compact space and for open `s`, the totalized
  composition has the values of `f ∘ h` for every `h` near a map with values in `s`.
-/

public section

open Filter Topology

namespace ContinuousMap

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- If `f` is continuous on `s` and the continuous map `h` has values in `s`, then the totalized
composition `mkD (f ∘ h) default` has the values of `f ∘ h`. -/
theorem _root_.ContinuousOn.mkD_comp_apply {f : Y → Z} {s : Set Y} (hf : ContinuousOn f s)
    {h : C(X, Y)} (hh : ∀ x, h x ∈ s) (default : C(X, Z)) (x : X) :
    mkD (fun x ↦ f (h x)) default x = f (h x) :=
  mkD_apply_of_continuous (hf.comp_continuous h.continuous hh)

/-- If `f` is continuous on `s`, then `h ↦ f ∘ h` is continuous, in the compact-open topology, on
the set of the continuous maps with values in `s`. -/
theorem _root_.ContinuousOn.continuousOn_mkD_comp {f : Y → Z} {s : Set Y} (hf : ContinuousOn f s)
    (default : C(X, Z)) :
    ContinuousOn (fun h : C(X, Y) ↦ mkD (fun x ↦ f (h x)) default) {h | ∀ x, h x ∈ s} := by
  -- The operator factors through `C(X, s)`, whose topology is induced from `C(X, Y)`.
  let j (h : {h : C(X, Y) | ∀ x, h x ∈ s}) : C(X, s) :=
    ⟨fun x ↦ ⟨h.val x, h.property x⟩, by fun_prop⟩
  have hj : Continuous j := (isInducing_postcomp
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(s, Y)) .subtypeVal).continuous_iff.2
      continuous_subtypeVal
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((continuous_postcomp ⟨s.domRestrict f, hf.domRestrict⟩).comp hj).congr fun h ↦ ?_
  exact ContinuousMap.ext fun x ↦ (hf.mkD_comp_apply h.property default x).symm

/-- Near a continuous map on a compact space whose range lies in an open set on which `f` is
continuous, the totalized composition `mkD (f ∘ h) default` is the pointwise composition `f ∘ h`. -/
theorem eventually_mkD_comp_apply [CompactSpace X] {f : Y → Z} {s : Set Y} (hs : IsOpen s)
    (hf : ContinuousOn f s) {g : C(X, Y)} (hg : ∀ x, g x ∈ s) (default : C(X, Z)) :
    ∀ᶠ h in 𝓝 g, ∀ x, mkD (fun x ↦ f (h x)) default x = f (h x) := by
  filter_upwards [eventually_mapsTo isCompact_univ hs (fun x _ ↦ hg x)] with h hh x
  exact hf.mkD_comp_apply (fun x ↦ hh (Set.mem_univ x)) default x

end ContinuousMap
