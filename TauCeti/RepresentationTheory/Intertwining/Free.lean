/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Intertwiners between lattices form a lattice

Over a principal ideal domain `K`, a lattice is a free `K`-module of finite rank. Mathlib shows
that the space of intertwiners between representations on finitely generated modules over a
Noetherian ring is finitely generated. Here `K` is a principal ideal domain and the target is a
lattice, and the space of intertwiners is also free, so it is itself a lattice.

## Main results

* `Representation.free_intertwiningMap`: over a principal ideal domain, the space of intertwiners
  from a representation on a finitely generated module to one on a lattice is free.
-/

public section

namespace Representation

variable {K G V W : Type*} [CommRing K] [IsDomain K] [IsPrincipalIdealRing K] [Monoid G]
  [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommGroup W] [Module K W] [Module.Finite K W] [Module.Free K W]

/-- **Intertwiners between lattices form a lattice.** Over a principal ideal domain `K`, the space
of intertwiners from a representation on a finitely generated module to one on a free module of
finite rank is free. -/
instance free_intertwiningMap (ρ : Representation K G V) (σ : Representation K G W) :
    Module.Free K (IntertwiningMap ρ σ) :=
  .of_equiv (LinearEquiv.ofInjective (IntertwiningMap.toLinearMapl ρ σ) fun _ _ h ↦
    IntertwiningMap.ext h).symm

end Representation
