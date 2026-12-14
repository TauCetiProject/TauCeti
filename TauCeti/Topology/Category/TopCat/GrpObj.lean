/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Grp
public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.Topology.Category.TopCat.MonObj

/-!
# Topological groups as group objects in spaces

Equip `TopCat.instMonObjOf` with the continuous inverse map of a topological group.
Enable this group structure locally when working with internal groups.
-/

public section

open CategoryTheory

universe u

namespace TauCeti

/-- A topological group as an internal group in spaces. -/
@[instance_reducible, expose]
def topCatGrpObj (T : Type u) [Group T] [TopologicalSpace T] [IsTopologicalGroup T] :
    GrpObj (TopCat.of T) where
  toMonObj := TopCat.instMonObjOf T
  inv := TopCat.ofHom ⟨fun t : T ↦ t⁻¹, continuous_inv⟩
  left_inv := by
    ext t
    exact inv_mul_cancel t
  right_inv := by
    ext t
    exact mul_inv_cancel t

end TauCeti
