/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Topology.ContinuousMap.CodRestrict

/-!
# Restricting a homotopy to subsets

A homotopy between maps `X → Y` which sends `s ⊆ X` into `t ⊆ Y` at every time restricts to a
homotopy between the restrictions `C(s, t)` of its ends (`ContinuousMap.mapsToRestrict`).

## Main definitions

* `ContinuousMap.Homotopy.mapsToRestrict`: the restriction of a homotopy to subsets of the source
  and of the target.
-/

public section

open Set unitInterval

namespace ContinuousMap.Homotopy

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f₀ f₁ : C(X, Y)}

/-- **The restriction of a homotopy to subsets** `s` of the source and `t` of the target, when it
sends `s` into `t` at every time. -/
def mapsToRestrict {s : Set X} {t : Set Y} (H : f₀.Homotopy f₁) (h₀ : MapsTo f₀ s t)
    (h₁ : MapsTo f₁ s t) (hH : ∀ r, ∀ x ∈ s, H (r, x) ∈ t) :
    (f₀.mapsToRestrict h₀).Homotopy (f₁.mapsToRestrict h₁) where
  toFun p := ⟨H (p.1, p.2), hH _ _ p.2.property⟩
  map_zero_left x := Subtype.ext (by simp)
  map_one_left x := Subtype.ext (by simp)

@[simp]
theorem coe_mapsToRestrict_apply {s : Set X} {t : Set Y} (H : f₀.Homotopy f₁)
    (h₀ : MapsTo f₀ s t) (h₁ : MapsTo f₁ s t) (hH : ∀ r, ∀ x ∈ s, H (r, x) ∈ t) (p : I × s) :
    (H.mapsToRestrict h₀ h₁ hH p : Y) = H (p.1, p.2) :=
  (rfl)

end ContinuousMap.Homotopy
