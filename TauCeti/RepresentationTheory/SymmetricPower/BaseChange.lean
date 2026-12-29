/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SymmetricPower
public import TauCeti.RepresentationTheory.BaseChange
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.LinearAlgebra.SymmetricPower.BaseChange

/-!
# Equality of symmetric-power representations after base change

For two actions on the same module, equality of their symmetric powers can be tested
after a faithfully flat extension of coefficients, in particular over a field extension.
-/

public section

namespace Representation

/-- Faithfully flat extension of scalars preserves and reflects equality of
symmetric powers under the given identification of the two spaces. -/
@[simp]
theorem symmetricPower_baseChange_eq_iff {R G M : Type*} [CommRing R] [Monoid G]
    [AddCommGroup M] [Module R M] {ρ σ : Representation R G M}
    (S : Type*) [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S] (d : ℕ) :
    (σ.baseChange S).symmetricPower d = (ρ.baseChange S).symmetricPower d ↔
      σ.symmetricPower d = ρ.symmetricPower d := by
  rw [DFunLike.ext_iff, DFunLike.ext_iff]
  simp only [symmetricPower_apply, baseChange_apply,
    SymmetricPower.map_baseChange_eq_iff]

end Representation
