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
`χ : G →* kˣ` along a field extension `L / k` is again a line, so it stays irreducible.
If the values of `χ` become `1` in an algebra, the base change to it is the trivial representation.

## Main results

* `Representation.isIrreducible_baseChange_ofLinearCharacter`: the base change of the line of a
  linear character to any field extension is irreducible.
* `Representation.nonempty_equiv_baseChange_ofLinearCharacter_trivial`: the base change to `A` of
  the line of a character with values `1` in `A` is trivial.
-/

public section

namespace Representation

/-- The base change of the line of a linear character to any field extension is still a line,
hence irreducible. -/
instance isIrreducible_baseChange_ofLinearCharacter {G k L : Type*} [Monoid G] [Field k] [Field L]
    [Algebra k L] (χ : G →* kˣ) :
    ((ofLinearCharacter χ).baseChange L).IsIrreducible :=
  isIrreducible_of_finrank_eq_one _ (by simp)

/-- If the values of a linear character `χ : G →* Rˣ` map to `1` in an `R`-algebra `A`, the base
change of its line to `A` is the trivial representation. -/
theorem nonempty_equiv_baseChange_ofLinearCharacter_trivial {G R A : Type*} [Monoid G] [CommRing R]
    [CommRing A] [Algebra R A] (χ : G →* Rˣ) (hχ : ∀ g, algebraMap R A (χ g) = 1) :
    Nonempty (((ofLinearCharacter χ).baseChange A).Equiv (trivial A G A)) :=
  ⟨.mk (TensorProduct.AlgebraTensorModule.rid R A A) fun g ↦ by
    ext
    simp [baseChange_apply, Algebra.smul_def, hχ]⟩

end Representation
