/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Sets.Opens

/-!
# The inclusion of an open set as a continuous map

An open set `U : Opens X` coerces to the type of its points, and the inclusion of that type into
`X` is continuous. Mathlib bundles the inclusion of a set `s` as `ContinuousMap.subtypeVal s`, but
for `s = ↑U` its source is the subtype of the set `↑U`, not the coerced type `U`, so its simp lemma
does not fire on points of `U`. This file bundles the inclusion with source `U`.

## Main declarations

* `TopologicalSpace.Opens.subtypeVal U`: the inclusion `U → X` of an open set, as a continuous
  map, with the simp lemma `TopologicalSpace.Opens.subtypeVal_apply`.
-/

public section

namespace TopologicalSpace.Opens

variable {X : Type*} [TopologicalSpace X]

/-- The inclusion of an open set `U` into `X`, as a continuous map on the subtype of `U`. Unlike
`ContinuousMap.subtypeVal`, whose source is the subtype of the set `↑U`, its simp lemma
`TopologicalSpace.Opens.subtypeVal_apply` applies to points of `U`. Its body is exposed so that
`⇑U.subtypeVal` is definitionally `Subtype.val`, the map along which
`TopologicalSpace.Opens.isOpenEmbedding'` and the constructions built on it are stated. -/
@[expose] def subtypeVal (U : Opens X) : C(U, X) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

@[simp]
theorem subtypeVal_apply (U : Opens X) (z : U) : U.subtypeVal z = z :=
  rfl

end TopologicalSpace.Opens
