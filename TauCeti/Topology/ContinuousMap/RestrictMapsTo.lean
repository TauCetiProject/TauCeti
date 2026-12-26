/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.CodRestrict

/-!
# Restricting a continuous map to a map between subsets

A continuous map `f : C(X, Y)` which maps `s ⊆ X` into `t ⊆ Y` restricts to a continuous map
`f.restrictMapsTo h : C(s, t)`, the bundled form of `Set.MapsTo.restrict`. It is the restriction
`f.restrict s` of the domain followed by the restriction `ContinuousMap.codRestrict` of the
codomain.

## Main declarations

* `ContinuousMap.restrictMapsTo`: the restriction `C(s, t)` of a continuous map which maps `s` into
  `t`.
* `ContinuousMap.subtypeVal_comp_restrictMapsTo`: followed by the inclusion of `t`, it is the
  inclusion of `s` followed by the original map.
-/

public section

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s : Set X} {t : Set Y}

/-- The restriction `C(s, t)` of a continuous map `f : C(X, Y)` which maps `s` into `t`. -/
def restrictMapsTo (f : C(X, Y)) (h : Set.MapsTo f s t) : C(s, t) :=
  (f.restrict s).codRestrict t fun x ↦ by
    rw [restrict_apply]
    exact h x.property

/-- The values of the restriction of `f` to a map from `s` to `t` are those of `f`. -/
@[simp]
theorem coe_restrictMapsTo_apply (f : C(X, Y)) (h : Set.MapsTo f s t) (x : s) :
    (f.restrictMapsTo h x : Y) = f x := by
  rw [restrictMapsTo, coe_codRestrict_apply, restrict_apply]

/-- The restriction of `f` to a map from `s` to `t`, followed by the inclusion of `t`, is the
inclusion of `s` followed by `f`. -/
@[simp]
theorem subtypeVal_comp_restrictMapsTo (f : C(X, Y)) (h : Set.MapsTo f s t) :
    (subtypeVal t).comp (f.restrictMapsTo h) = f.comp (subtypeVal s) :=
  ext fun x ↦ coe_restrictMapsTo_apply f h x

end ContinuousMap
