/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Restricting the codomain of a continuous map

A continuous map `f : C(X, Y)` taking all its values in a set `s ⊆ Y` restricts to a continuous
map `f.codRestrict s hs : C(X, s)`, the bundled form of `Set.codRestrict` and
`Continuous.codRestrict`. Followed by the inclusion `ContinuousMap.subtypeVal s`, it is `f` again.

A continuous map `f : C(X, Y)` which maps `s ⊆ X` into `t ⊆ Y` restricts to a continuous map
`f.mapsToRestrict h : C(s, t)`, the bundled form of `Set.MapsTo.restrict`. It is the restriction
`f.restrict s` of the domain followed by the restriction of the codomain.

## Main declarations

* `ContinuousMap.codRestrict`: the restriction of the codomain of a continuous map to a set
  containing its range.
* `ContinuousMap.subtypeVal_comp_codRestrict`: the restriction followed by the inclusion of the
  set is the original map.
* `ContinuousMap.mapsToRestrict`: the restriction `C(s, t)` of a continuous map which maps `s` into
  `t`.
* `ContinuousMap.subtypeVal_comp_mapsToRestrict`: followed by the inclusion of `t`, it is the
  inclusion of `s` followed by the original map.
-/

public section

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The restriction of the codomain of a continuous map `f : C(X, Y)` to a set `s` containing
all its values. -/
def codRestrict (f : C(X, Y)) (s : Set Y) (hs : ∀ x, f x ∈ s) : C(X, s) :=
  ⟨s.codRestrict f hs, f.continuous.codRestrict hs⟩

/-- The values of the restriction of the codomain of `f` are those of `f`. -/
@[simp]
theorem coe_codRestrict_apply (f : C(X, Y)) (s : Set Y) (hs : ∀ x, f x ∈ s) (x : X) :
    (f.codRestrict s hs x : Y) = f x :=
  (rfl)

/-- The restriction of the codomain of `f`, followed by the inclusion of the set, is `f`. -/
@[simp]
theorem subtypeVal_comp_codRestrict (f : C(X, Y)) (s : Set Y) (hs : ∀ x, f x ∈ s) :
    (subtypeVal s).comp (f.codRestrict s hs) = f :=
  ext fun _ ↦ rfl

section MapsToRestrict

variable {s : Set X} {t : Set Y}

/-- The restriction `C(s, t)` of a continuous map `f : C(X, Y)` which maps `s` into `t`. -/
def mapsToRestrict (f : C(X, Y)) (h : Set.MapsTo f s t) : C(s, t) :=
  (f.restrict s).codRestrict t fun x ↦ by
    rw [restrict_apply]
    exact h x.property

/-- The values of the restriction of `f` to a map from `s` to `t` are those of `f`. -/
@[simp]
theorem coe_mapsToRestrict_apply (f : C(X, Y)) (h : Set.MapsTo f s t) (x : s) :
    (f.mapsToRestrict h x : Y) = f x := by
  rw [mapsToRestrict, coe_codRestrict_apply, restrict_apply]

/-- The restriction of `f` to a map from `s` to `t`, followed by the inclusion of `t`, is the
inclusion of `s` followed by `f`. -/
@[simp]
theorem subtypeVal_comp_mapsToRestrict (f : C(X, Y)) (h : Set.MapsTo f s t) :
    (subtypeVal t).comp (f.mapsToRestrict h) = f.comp (subtypeVal s) :=
  ext fun x ↦ coe_mapsToRestrict_apply f h x

end MapsToRestrict

end ContinuousMap
