/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SymmetricAlgebra.BasicInvariants.Basic
import TauCeti.RepresentationTheory.SymmetricAlgebra.Degrees

/-!
# Existence of basic invariants

`Representation.exists_isBasicInvariants_iff` relates `Representation.IsBasicInvariants`
to homogeneous generators of positive degree, using
`Representation.ne_zero_of_injective_aeval_symmetricAlgebraInvariants`.
-/

public section

open MvPolynomial TauCeti.SymmetricAlgebra

namespace Representation

/-- A family `f` in the invariant algebra is a system of basic invariants for some degree function
if and only if every `f i` belongs to some positive `homogeneousSubmodule` and `aeval` at `f`
is bijective. -/
theorem exists_isBasicInvariants_iff {R G M ι : Type*} [CommSemiring R]
    [Monoid G] [AddCommMonoid M] [Module R M] (ρ : Representation R G M)
    (f : ι → ρ.symmetricAlgebraInvariants) :
    (∃ d, ρ.IsBasicInvariants f d) ↔
      (∀ i, ∃ d, 0 < d ∧ (f i : SymmetricAlgebra R M) ∈ homogeneousSubmodule R M d) ∧
        Function.Bijective (aeval (R := R) f) := by
  constructor
  · rintro ⟨d, h⟩
    rcases subsingleton_or_nontrivial R with hR | hR
    · have : Subsingleton (SymmetricAlgebra R M) := Module.subsingleton R _
      refine ⟨fun i ↦ ⟨1, Nat.one_pos, ?_⟩, h.bijective_aeval⟩
      have hi : (f i : SymmetricAlgebra R M) = 0 := Subsingleton.elim _ _
      rw [hi]
      exact zero_mem _
    · have hpos (i : ι) : 0 < d i :=
        Nat.pos_of_ne_zero
          (ρ.ne_zero_of_injective_aeval_symmetricAlgebraInvariants
            h.homogeneous h.bijective_aeval.injective i)
      exact ⟨fun i ↦ ⟨d i, hpos i, h.homogeneous i⟩, h.bijective_aeval⟩
  · rintro ⟨hf, hbij⟩
    choose d _ hd using hf
    exact ⟨d, hd, hbij⟩

end Representation
