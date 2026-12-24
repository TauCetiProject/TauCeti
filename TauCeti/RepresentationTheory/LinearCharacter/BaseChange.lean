/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Base change of one-dimensional representations

The base change of the line `Representation.ofLinearCharacter χ` of a linear character
`χ : G →* Rˣ` to an `R`-algebra `A` is the line of the character `G →* Aˣ` obtained by mapping the
values of `χ` to `A`. Along a field extension it is again a line over a field, so it stays
irreducible.

## Main results

* `Representation.isIrreducible_baseChange_ofLinearCharacter`: the base change of the line of a
  linear character to any field extension is irreducible.
* `Representation.nonempty_equiv_baseChange_ofLinearCharacter`: the base change to `A` of the line
  of `χ` is the line of `χ` with values mapped to `A`.
-/

public section

namespace Representation

/-- The base change of the line of a linear character to any field extension is still a line,
hence irreducible. -/
instance isIrreducible_baseChange_ofLinearCharacter {G k L : Type*} [Monoid G] [Field k] [Field L]
    [Algebra k L] (χ : G →* kˣ) :
    ((ofLinearCharacter χ).baseChange L).IsIrreducible :=
  isIrreducible_of_finrank_eq_one _ (by simp)

/-- The base change to an `R`-algebra `A` of the line of a linear character `χ : G →* Rˣ` is the
line of the character `G →* Aˣ` obtained by mapping the values of `χ` to `A`. In particular it is
the trivial representation when all values of `χ` map to `1`, by
`Representation.ofLinearCharacter_one`. -/
theorem nonempty_equiv_baseChange_ofLinearCharacter {G R A : Type*} [Monoid G] [CommRing R]
    [CommRing A] [Algebra R A] (χ : G →* Rˣ) :
    Nonempty (((ofLinearCharacter χ).baseChange A).Equiv
      (ofLinearCharacter ((Units.map (algebraMap R A : R →* A)).comp χ))) :=
  ⟨.mk (TensorProduct.AlgebraTensorModule.rid R A A) fun g ↦ by
    ext
    simp [baseChange_apply, Algebra.smul_def]⟩

end Representation
