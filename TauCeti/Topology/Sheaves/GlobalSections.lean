/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Sheaves.Sheaf

/-!
# Global sections of sheaves of modules

Isomorphic sheaves of modules have global sections of the same finrank
(`TauCeti.Topology.finrank_obj_top_eq_of_iso`). This requires no finiteness assumption on the
modules and no relation between the space, scalar and module universes.
-/

public section

open CategoryTheory Opposite

universe u v w

namespace TauCeti.Topology

variable {X : TopCat.{u}} {R : Type w} [Ring R]
  {F G : TopCat.Sheaf (ModuleCat.{v} R) X}

/-- Isomorphic sheaves of modules have global sections of the same finrank. -/
theorem finrank_obj_top_eq_of_iso (e : F ≅ G) :
    Module.finrank R (F.obj.obj (op ⊤)) = Module.finrank R (G.obj.obj (op ⊤)) :=
  (((sheafToPresheaf _ _).mapIso e).app (op ⊤)).toLinearEquiv.finrank_eq

end TauCeti.Topology
