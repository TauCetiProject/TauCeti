/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
import TauCeti.Algebra.FreeAlgebra

/-!
# Polynomial identities

A noncommutative polynomial with coefficients in a commutative ring `R` in the letters `X` is an
element `f` of the free algebra `FreeAlgebra R X`, and its evaluation at `x : X → A` in an
`R`-algebra `A` is `FreeAlgebra.lift R x f`. The polynomial `f` is a *polynomial identity* of `A`
(`FreeAlgebra.IsPolynomialIdentity`) when all of its evaluations in `A` vanish. For instance a
commutative algebra satisfies `x₀ x₁ - x₁ x₀`.

The coefficients of an identity lie in the base ring `R` of `A`: over a ring of characteristic
`p` the polynomial `p • x₀` is the zero polynomial, not a nonzero identity.

The identities of `A` form an `R`-submodule of the free algebra, and they are stable under
substitution: if `f` is an identity of `A`, so is the image of `f` under any `R`-algebra map
`FreeAlgebra R X →ₐ[R] FreeAlgebra R Y`, that is, the polynomial obtained by replacing each letter
by a polynomial in the letters `Y` (`FreeAlgebra.IsPolynomialIdentity.map`). An identity of `A` is
also an identity of the subalgebras of `A` (`FreeAlgebra.IsPolynomialIdentity.of_injective`) and of
its homomorphic images (`FreeAlgebra.IsPolynomialIdentity.of_surjective`).
-/

public section

namespace FreeAlgebra

variable {R X Y : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]

/-- A noncommutative polynomial `f` with coefficients in `R` is a *polynomial identity* of the
`R`-algebra `A` when every evaluation `FreeAlgebra.lift R x f` of `f` in `A` vanishes. -/
def IsPolynomialIdentity (f : FreeAlgebra R X) (A : Type*) [Ring A] [Algebra R A] : Prop :=
  ∀ x : X → A, lift R x f = 0

/-- Unfolding `FreeAlgebra.IsPolynomialIdentity`. -/
theorem isPolynomialIdentity_iff {f : FreeAlgebra R X} :
    f.IsPolynomialIdentity A ↔ ∀ x : X → A, lift R x f = 0 :=
  Iff.rfl

/-- A letter is a polynomial identity of the zero algebra only. -/
@[simp]
theorem isPolynomialIdentity_ι_iff {x : X} :
    (ι R x).IsPolynomialIdentity A ↔ Subsingleton A :=
  ⟨fun h => subsingleton_of_forall_eq 0 fun a => by simpa using h fun _ => a,
    fun _ _ => Subsingleton.elim _ _⟩

namespace IsPolynomialIdentity

variable {f g : FreeAlgebra R X}

/-- Every evaluation of a polynomial identity vanishes. -/
theorem lift_eq_zero (h : f.IsPolynomialIdentity A) (x : X → A) : lift R x f = 0 :=
  h x

/-- The zero polynomial is a polynomial identity of every algebra. -/
@[simp]
theorem zero : (0 : FreeAlgebra R X).IsPolynomialIdentity A :=
  fun x => map_zero (lift R x)

theorem add (hf : f.IsPolynomialIdentity A) (hg : g.IsPolynomialIdentity A) :
    (f + g).IsPolynomialIdentity A :=
  fun x => by rw [map_add, hf x, hg x, add_zero]

theorem neg (hf : f.IsPolynomialIdentity A) : (-f).IsPolynomialIdentity A :=
  fun x => by rw [map_neg, hf x, neg_zero]

theorem sub (hf : f.IsPolynomialIdentity A) (hg : g.IsPolynomialIdentity A) :
    (f - g).IsPolynomialIdentity A :=
  fun x => by rw [map_sub, hf x, hg x, sub_zero]

theorem smul (hf : f.IsPolynomialIdentity A) (r : R) : (r • f).IsPolynomialIdentity A :=
  fun x => by rw [map_smul, hf x, smul_zero]

/-- **Substitution.** The image of a polynomial identity under an `R`-algebra map between free
algebras, that is, the result of substituting a polynomial for each letter, is again a polynomial
identity. -/
theorem map (hf : f.IsPolynomialIdentity A) (φ : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y) :
    (φ f).IsPolynomialIdentity A := fun y => by
  rw [← lift_comp_ι φ, hom_map_lift, hf]

variable {B : Type*} [Ring B] [Algebra R B]

/-- Polynomial identities pass to subalgebras: an identity of `B` is an identity of every algebra
which embeds in `B`. -/
theorem of_injective (hf : f.IsPolynomialIdentity B) (φ : A →ₐ[R] B)
    (hφ : Function.Injective φ) : f.IsPolynomialIdentity A := fun x =>
  hφ <| by rw [hom_map_lift, hf, map_zero]

/-- Polynomial identities pass to quotients: an identity of `A` is an identity of every
homomorphic image of `A`. -/
theorem of_surjective (hf : f.IsPolynomialIdentity A) (φ : A →ₐ[R] B)
    (hφ : Function.Surjective φ) : f.IsPolynomialIdentity B := fun y => by
  obtain ⟨x, rfl⟩ := hφ.comp_left y
  exact (hom_map_lift φ x f).symm.trans (by rw [hf, map_zero])

end IsPolynomialIdentity

/-- Isomorphic algebras have the same polynomial identities. -/
theorem _root_.AlgEquiv.isPolynomialIdentity_iff {B : Type*} [Ring B] [Algebra R B]
    (e : A ≃ₐ[R] B) {f : FreeAlgebra R X} :
    f.IsPolynomialIdentity A ↔ f.IsPolynomialIdentity B :=
  ⟨fun h => h.of_injective e.symm.toAlgHom e.symm.injective,
    fun h => h.of_injective e.toAlgHom e.injective⟩

end FreeAlgebra
