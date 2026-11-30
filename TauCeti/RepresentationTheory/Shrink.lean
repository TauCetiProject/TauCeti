/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Shrink
public import Mathlib.RepresentationTheory.Intertwining

/-!
# Shrinking the carrier universe of a representation

Given a representation `ρ : Representation A G V` whose underlying `A`-module `V` is `w`-small,
transporting `ρ` along `Shrink.linearEquiv.{w} A V : Shrink.{w} V ≃ₗ[A] V` yields a representation
`Representation.shrink.{w} ρ : Representation A G (Shrink.{w} V)` in universe `w`, together with the
canonical equivalence of representations `Representation.shrinkEquiv ρ : Equiv (shrink ρ) ρ`.

## Main definitions

* `Representation.shrink`: transport of a representation on a `w`-small module to `Shrink.{w} V`.
* `Representation.shrinkEquiv`: the canonical equivalence `Equiv (ρ.shrink.{w}) ρ`.
-/

public section

universe w u v w'

namespace Representation

variable {A : Type u} [Semiring A] {G : Type v} [Monoid G]
  {V : Type w'} [AddCommMonoid V] [Module A V]

/-- Transport a representation `ρ` on a `w`-small module `V` to `Shrink.{w} V` by conjugating by
`Shrink.linearEquiv.{w} A V`. -/
noncomputable def shrink (ρ : Representation A G V) [Small.{w} V] :
    Representation A G (Shrink.{w} V) :=
  (Shrink.linearEquiv.{w} A V).symm.conjRingEquiv.toMonoidHom.comp ρ

@[simp]
theorem shrink_apply (ρ : Representation A G V) [Small.{w} V] (g : G) (x : Shrink.{w} V) :
    ρ.shrink.{w} g x =
      (Shrink.linearEquiv.{w} A V).symm (ρ g (Shrink.linearEquiv.{w} A V x)) := by
  simp [shrink]

/-- The canonical equivalence of representations between `ρ.shrink.{w}` and `ρ`, given on the
underlying `A`-module by `Shrink.linearEquiv.{w} A V`. -/
noncomputable def shrinkEquiv (ρ : Representation A G V) [Small.{w} V] :
    Equiv (ρ.shrink.{w}) ρ :=
  .mk (Shrink.linearEquiv.{w} A V) fun _ ↦ LinearMap.ext fun _ ↦ by simp

@[simp]
theorem toLinearEquiv_shrinkEquiv (ρ : Representation A G V) [Small.{w} V] :
    (ρ.shrinkEquiv.{w}).toLinearEquiv = Shrink.linearEquiv.{w} A V := by
  exact LinearEquiv.ext fun _ ↦ by dsimp [shrinkEquiv]

@[simp]
theorem shrinkEquiv_apply (ρ : Representation A G V) [Small.{w} V] (x : Shrink.{w} V) :
    ρ.shrinkEquiv.{w} x = (equivShrink.{w} V).symm x := by
  dsimp [shrinkEquiv, Shrink.linearEquiv]; rfl

@[simp]
theorem shrinkEquiv_symm_apply (ρ : Representation A G V) [Small.{w} V] (v : V) :
    (ρ.shrinkEquiv.{w}).symm v = equivShrink.{w} V v := by
  dsimp [shrinkEquiv, Shrink.linearEquiv]; rfl

end Representation
