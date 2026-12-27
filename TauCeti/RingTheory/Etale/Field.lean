/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Field
import TauCeti.FieldTheory.Separable.Pi
import TauCeti.RingTheory.Kaehler.Separable

/-!
# Étale algebras of essentially finite type over a field are the separable ones

Mathlib's `Algebra.FormallyEtale.of_formallyUnramified_of_field` shows that a formally unramified
algebra of essentially finite type over a field is formally étale. Combined with
`Algebra.FormallyUnramified.of_isSeparable'`, this file shows that an algebra `L` of essentially
finite type over a field `K` in which every element is separable is étale
(`Algebra.Etale.of_isSeparable`); `L` need not be a field, so this covers finite products of
finite separable field extensions.

Conversely, every element of a formally unramified algebra of essentially finite type over a field
is separable (`Algebra.FormallyUnramified.isSeparable'`). Mathlib's
`Algebra.FormallyUnramified.isSeparable` proves this when the algebra is a field; in general the
algebra is a finite product of finite separable field extensions
(`Algebra.FormallyEtale.iff_exists_algEquiv_prod`), and an element of such a product is separable
because its components are (`IsSeparable.pi`). Together, an algebra of essentially finite type over
a field is formally unramified, or equivalently étale, exactly when it is separable
(`Algebra.FormallyUnramified.iff_isSeparable'`, `Algebra.Etale.iff_isSeparable`).
-/

public section

/-- **A formally unramified algebra of essentially finite type over a field is separable**: every
element of `L` is separable over `K`. Here `L` is any commutative `K`-algebra, not necessarily a
field as in Mathlib's `Algebra.FormallyUnramified.isSeparable`. -/
theorem Algebra.FormallyUnramified.isSeparable' (K L : Type*) [Field K] [CommRing L] [Algebra K L]
    [EssFiniteType K L] [FormallyUnramified K L] : Algebra.IsSeparable K L := by
  obtain ⟨I, _, A, _, _, e, _⟩ := (FormallyEtale.iff_exists_algEquiv_prod K L).mp
    (.of_formallyUnramified_of_field K L)
  exact AlgEquiv.Algebra.isSeparable e.symm

/-- An algebra `L` of essentially finite type over a field `K` is formally unramified exactly when
every element of `L` is separable over `K`. Here `L` is any commutative `K`-algebra, not necessarily
a field as in Mathlib's `Algebra.FormallyUnramified.iff_isSeparable`. -/
theorem Algebra.FormallyUnramified.iff_isSeparable' (K L : Type*) [Field K] [CommRing L]
    [Algebra K L] [EssFiniteType K L] : FormallyUnramified K L ↔ Algebra.IsSeparable K L :=
  ⟨fun _ ↦ isSeparable' K L, fun _ ↦ of_isSeparable' K L⟩

namespace Algebra.Etale

/-- **A separable algebra of essentially finite type over a field is étale.** Here `L` is any
commutative `K`-algebra of essentially finite type in which every element is separable over `K`;
such an algebra is automatically finite over `K`. -/
theorem of_isSeparable (K L : Type*) [Field K] [CommRing L] [Algebra K L] [EssFiniteType K L]
    [Algebra.IsSeparable K L] : Algebra.Etale K L :=
  have := FormallyUnramified.of_isSeparable' K L
  have := FormallyUnramified.finite_of_free K L
  ⟨.of_formallyUnramified_of_field K L, FinitePresentation.of_finiteType.mp inferInstance⟩

/-- **An algebra of essentially finite type over a field is étale exactly when it is separable**,
that is, when every element is separable over the field. -/
theorem iff_isSeparable (K L : Type*) [Field K] [CommRing L] [Algebra K L] [EssFiniteType K L] :
    Algebra.Etale K L ↔ Algebra.IsSeparable K L :=
  ⟨fun _ ↦ FormallyUnramified.isSeparable' K L, fun _ ↦ of_isSeparable K L⟩

end Algebra.Etale
