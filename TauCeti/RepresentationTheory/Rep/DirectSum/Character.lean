/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
import TauCeti.LinearAlgebra.Trace.Pi
import TauCeti.RepresentationTheory.Rep.DirectSum.Basic

/-!
# Characters of finite direct sums

Over a commutative ring, characters are additive on finite direct sums of representations
on finite free modules. Freeness of the sum alone does not suffice: the ideals `(2)` and
`(3)` of `ℤ/6ℤ` have no basis, so their identity maps have trace zero, but their direct sum
is free of rank one.
-/

public section

namespace Representation

variable {k G ι : Type*} [CommRing k] [Monoid G] [Fintype ι]
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, Module.Free k (V i)] [∀ i, Module.Finite k (V i)]

/-- The character of a finite direct sum is the sum of the characters of its summands when
each summand is finite free over `k`. -/
@[simp]
theorem char_directSum (ρ : ∀ i, Representation k G (V i)) (g : G) :
    (directSum ρ).character g = ∑ i, (ρ i).character g := by
  rw [character, ← LinearMap.trace_conj' _ (DirectSum.linearEquivFunOnFintype k ι V),
    conj_directSum_linearEquivFunOnFintype]
  exact LinearMap.trace_piMap fun i ↦ ρ i g

end Representation
