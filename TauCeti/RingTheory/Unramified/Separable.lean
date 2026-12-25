/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Unramified.Field
import TauCeti.FieldTheory.Separable.GeometricallyReduced
import TauCeti.RingTheory.Kaehler.Separable

/-!
# Unramified algebras over a field are separable

Let `A` be a commutative algebra of essentially finite type over a field `K`. Mathlib's
`Algebra.FormallyUnramified.iff_isSeparable` says that, when `A` is a field, it is formally
unramified over `K` if and only if it is separable over `K`. This file removes the assumption that
`A` is a field: `A` is formally unramified over `K` if and only if every element of `A` is separable
over `K`, that is, has a separable minimal polynomial. For instance, every element of a finite
product of finite separable extensions of `K` is separable over `K`.

An unramified algebra of essentially finite type over a field is finite, and stays reduced after
every extension of the base field, so its elements are separable by
`IsIntegral.isSeparable_of_isGeometricallyReduced`.

## Main results

* `Algebra.FormallyUnramified.isSeparable'`: a formally unramified algebra of essentially finite
  type over a field is separable.
* `Algebra.FormallyUnramified.iff_isSeparable'`: an algebra of essentially finite type over a field
  is formally unramified if and only if it is separable.
-/

public section

namespace Algebra.FormallyUnramified

variable (K A : Type*) [Field K] [CommRing A] [Algebra K A] [EssFiniteType K A]

/-- **Unramified algebras over a field are separable**: every element of a formally unramified
algebra `A` of essentially finite type over a field `K` is separable over `K`. This generalizes
Mathlib's `Algebra.FormallyUnramified.isSeparable` from field extensions to commutative algebras. -/
theorem isSeparable' [FormallyUnramified K A] : Algebra.IsSeparable K A := by
  have := finite_of_free K A
  have : IsGeometricallyReduced K A :=
    (isGeometricallyReduced_field_iff K A).mpr (isReduced_of_field (AlgebraicClosure K) _)
  exact ⟨fun x ↦ (IsIntegral.isIntegral x).isSeparable_of_isGeometricallyReduced⟩

/-- An algebra `A` of essentially finite type over a field `K` is formally unramified if and only if
every element of `A` is separable over `K`. This generalizes Mathlib's
`Algebra.FormallyUnramified.iff_isSeparable` from field extensions to commutative algebras. -/
theorem iff_isSeparable' : FormallyUnramified K A ↔ Algebra.IsSeparable K A :=
  ⟨fun _ ↦ isSeparable' K A, fun _ ↦ of_isSeparable' K A⟩

end Algebra.FormallyUnramified
