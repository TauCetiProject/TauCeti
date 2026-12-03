/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Scalar representations of linear characters

For a linear character `χ : G →* kˣ` and any `k`-module `V`, `Representation.scalar χ` is the
representation of `G` on `V` in which `g` acts by the scalar `χ g`. On the line `V = k` it is
`Representation.ofLinearCharacter χ`; on `V = kⁿ` it is the direct sum of `n` copies of that line.

## Main definitions

* `Representation.scalar`: the representation on `V` in which `g` acts by the scalar `χ g`.

## Main results

* `Representation.scalar_apply`: the action is scalar multiplication by `χ g`.
* `Representation.scalar_one`: the trivial character gives the trivial representation.
* `Representation.scalar_eq_ofLinearCharacter`: on the line `k` it is the representation
  `Representation.ofLinearCharacter χ`.
* `Representation.char_scalar`: its character at `g` is `χ g` times the dimension of `V`.
* `Representation.isEmpty_equiv_scalar_trivial`: on a nonzero module it is not equivalent to the
  trivial representation once `χ` is nontrivial.
-/

public section

namespace Representation

variable {k G V : Type*} [Monoid G]

section CommSemiring

variable [CommSemiring k] [AddCommMonoid V] [Module k V]

variable (V) in
/-- **The scalar representation of a linear character.** An element `g : G` acts on the `k`-module
`V` by the scalar `χ g`. -/
def scalar (χ : G →* kˣ) : Representation k G V :=
  (algebraMap k (Module.End k V)).toMonoidHom.comp ((Units.coeHom k).comp χ)

/-- In the scalar representation of `χ`, `g` acts by scalar multiplication by `χ g`. -/
@[simp]
theorem scalar_apply (χ : G →* kˣ) (g : G) (v : V) : scalar V χ g v = (χ g : k) • v := by
  simp [scalar, Algebra.algebraMap_eq_smul_one]

/-- The scalar representation of the trivial character is the trivial representation. -/
@[simp]
theorem scalar_one : scalar V (1 : G →* kˣ) = trivial k G V :=
  MonoidHom.ext fun _ ↦ LinearMap.ext fun v ↦ by simp

/-- On the line `k`, the scalar representation of `χ` is `ofLinearCharacter χ`. -/
theorem scalar_eq_ofLinearCharacter (χ : G →* kˣ) : scalar k χ = ofLinearCharacter χ :=
  MonoidHom.ext fun _ ↦ LinearMap.ext fun x ↦ by simp

end CommSemiring

section Field

variable [Field k] [AddCommGroup V] [Module k V]

/-- The character of the scalar representation of `χ` at `g` is `χ g` times the dimension. -/
@[simp]
theorem char_scalar [FiniteDimensional k V] (χ : G →* kˣ) (g : G) :
    (scalar V χ).character g = (χ g : k) * Module.finrank k V := by
  have h : scalar V χ g = (χ g : k) • 1 := LinearMap.ext fun v ↦ by simp
  simp [character, h, LinearMap.trace_one]

/-- On a nonzero module, the scalar representation of a linear character `χ` with `χ g ≠ 1` for
some `g` is not equivalent to the trivial representation. -/
theorem isEmpty_equiv_scalar_trivial [Nontrivial V] (χ : G →* kˣ) {g : G} (hg : χ g ≠ 1) :
    IsEmpty ((scalar V χ).Equiv (trivial k G V)) := by
  refine ⟨fun φ ↦ hg (Units.ext ?_)⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h := IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g v
  rw [trivial_apply, Equiv.coe_toIntertwiningMap, scalar_apply] at h
  have h' : ((χ g : k) - 1) • v = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact φ.toLinearEquiv.injective (by simpa using h)
  exact sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_right hv)

end Field

end Representation
