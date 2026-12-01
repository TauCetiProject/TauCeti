/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Gluing a map on an open set with a map on the whole space

A map on `Y × X` that is given by a map `g` on `Y × O`, for an open set `O ⊆ X`, and by a map `h`
on `Y × X` away from `O` is continuous as soon as `g` and `h` agree on `O` off a set `S` whose
closure lies in `O`. In a homotopy lifting argument `Y` is the time parameter and `O` a
neighbourhood of the region where an old lift is modified.

## Main results

* `TauCeti.continuous_prod_dite_of_closure_subset`: the continuity of such a glued map.
-/

public section

namespace TauCeti

open Set

/-- A map on `Y × X` that equals `g` on `Y × O` and `h` away from `O` is continuous when `O` is
open, `g` and `h` agree on `Y × (O ∖ S)`, and `closure S ⊆ O`. -/
theorem continuous_prod_dite_of_closure_subset {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {S O : Set X} [DecidablePred (· ∈ O)]
    (hO : IsOpen O) (hclos : closure S ⊆ O) (g : C(Y × O, Z)) (h : C(Y × X, Z))
    (hgh : ∀ (y : Y) (x : O), x.val ∉ S → g (y, x) = h (y, x.val)) :
    Continuous fun z : Y × X ↦ if hz : z.2 ∈ O then g (z.1, ⟨z.2, hz⟩) else h z := by
  refine continuous_iff_continuousAt.2 fun ⟨y₀, x₀⟩ ↦ ?_
  by_cases hx₀ : x₀ ∈ O
  · have hOn : ContinuousOn
        (fun z : Y × X ↦ if hz : z.2 ∈ O then g (z.1, ⟨z.2, hz⟩) else h z) (univ ×ˢ O) :=
      continuousOn_iff_continuous_domRestrict.2 <|
        (by fun_prop : Continuous fun z : univ ×ˢ O ↦ g (z.val.1, ⟨z.val.2, z.property.2⟩)).congr
          fun z ↦ by simp [Set.domRestrict, z.property.2]
    exact hOn.continuousAt ((isOpen_univ.prod hO).mem_nhds ⟨mem_univ y₀, hx₀⟩)
  · refine h.continuous.continuousAt.congr (Filter.eventually_of_mem
      ((isOpen_univ.prod isClosed_closure.isOpen_compl).mem_nhds
        ⟨mem_univ y₀, fun hmem ↦ hx₀ (hclos hmem)⟩) fun z hz ↦ ?_)
    by_cases hzO : z.2 ∈ O
    · beta_reduce
      rw [dite_eq_left hzO]
      exact (hgh z.1 ⟨z.2, hzO⟩ fun hs ↦ hz.2 (subset_closure hs)).symm
    · beta_reduce
      rw [dite_eq_right hzO]

end TauCeti
