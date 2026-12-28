/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Finite
public import Mathlib.RepresentationTheory.Intertwining

/-!
# Adic separatedness of intertwining maps

An intertwiner into an adically separated representation is determined by its reductions
modulo all powers of the coefficient ideal. This applies in particular to endomorphisms
of permutation representations over a separated ring.
-/

public section

namespace Representation.IntertwiningMap

/-- Intertwining maps into an adically separated module form an adically separated module. -/
instance isHausdorff {A G V W : Type*} [CommRing A] [Monoid G]
    [AddCommMonoid V] [Module A V] [AddCommGroup W] [Module A W]
    (I : Ideal A) [IsHausdorff I W] (ρ : Representation A G V) (σ : Representation A G W) :
    IsHausdorff I (IntertwiningMap ρ σ) :=
  .of_injective I (N := V → W)
    { coeFnAddMonoidHom ρ σ with map_smul' := coe_smul ρ σ } DFunLike.coe_injective

end Representation.IntertwiningMap
