/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Field
import TauCeti.RingTheory.Kaehler.Separable

/-!
# Separable algebras of finite type over a field are étale

Mathlib's `Algebra.FormallyEtale.of_formallyUnramified_of_field` shows that a formally unramified
algebra of essentially finite type over a field is formally étale. Combined with
`Algebra.FormallyUnramified.of_isSeparable'`, this file shows that an algebra `L` of essentially
finite type over a field `K` in which every element is separable is étale
(`Algebra.Etale.of_isSeparable`); `L` need not be a field, so this covers finite products of
finite separable field extensions.
-/

public section

namespace Algebra.Etale

/-- **A separable algebra of essentially finite type over a field is étale.** Here `L` is any
commutative `K`-algebra of essentially finite type in which every element is separable over `K`;
such an algebra is automatically finite over `K`. -/
theorem of_isSeparable (K L : Type*) [Field K] [CommRing L] [Algebra K L] [EssFiniteType K L]
    [Algebra.IsSeparable K L] : Algebra.Etale K L :=
  have := FormallyUnramified.of_isSeparable' K L
  have := FormallyUnramified.finite_of_free K L
  ⟨.of_formallyUnramified_of_field K L, FinitePresentation.of_finiteType.mp inferInstance⟩

end Algebra.Etale
