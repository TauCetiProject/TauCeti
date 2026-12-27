/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.Smooth.Basic
import TauCeti.RingTheory.Derivation.Retraction
import TauCeti.RingTheory.Kaehler.BaseChange

/-!
# Lifting derivations along formally smooth algebras

Let `k → R → S` be a tower of commutative rings with `S` formally smooth over `R`. By
`KaehlerDifferential.exists_retraction_mapBaseChange`, the base-change map
`KaehlerDifferential.mapBaseChange k R S : S ⊗[R] Ω[R⁄k] → Ω[S⁄k]` admits an `S`-linear
retraction `ρ`.

Applying `Derivation.extendOfRetraction ρ` extends any `k`-derivation `D : Derivation k R N` into
an `S`-module `N` to `Derivation k S N`. Taking `N = S` and composing `D : Derivation k R R` with
`Algebra.linearMap R S` yields a compatible lift `P : Derivation.couple k R S` with base component
`D`.

## Main results

* `Derivation.exists_extend_of_formallySmooth`: every `k`-derivation `R → N` into an `S`-module
  extends along a formally smooth `R`-algebra `S`.
* `Derivation.Compatible.exists_lift_of_formallySmooth`: every `D : Derivation k R R` admits a
  compatible lift `P : Derivation.couple k R S` with `P.val.2 = D`.

## References

* N. M. Katz and T. Oda, *On the differentiation of de Rham cohomology classes with respect to
  parameters*, §3.
* Stacks Project, Tag 031J.
-/

public section

namespace Derivation

section FormallySmooth

variable {k R S N : Type*} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  [AddCommGroup N] [Module S N] [Module R N] [Module k N]
  [IsScalarTower R S N] [IsScalarTower k R N]

/-- Along a formally smooth algebra `R → S`, every `k`-derivation `D : Derivation k R N` into an
`S`-module `N` extends to a `k`-derivation `P : Derivation k S N` satisfying
`P (algebraMap R S r) = D r` for all `r : R`. -/
theorem exists_extend_of_formallySmooth [Algebra.FormallySmooth R S] (D : Derivation k R N) :
    ∃ P : Derivation k S N, ∀ r : R, P (algebraMap R S r) = D r := by
  obtain ⟨ρ, hρ⟩ := KaehlerDifferential.exists_retraction_mapBaseChange k R S
  exact ⟨extendOfRetraction ρ D, extendOfRetraction_algebraMap hρ D⟩

/-- Along a formally smooth algebra `R → S`, every `k`-derivation `D : Derivation k R R` lifts
to a compatible derivation pair `P : Derivation.couple k R S` with base component `D`. -/
theorem Compatible.exists_lift_of_formallySmooth [Algebra.FormallySmooth R S]
    (D : Derivation k R R) :
    ∃ P : Derivation.couple k R S, P.val.2 = D := by
  obtain ⟨P, hP⟩ := exists_extend_of_formallySmooth (S := S) ((Algebra.linearMap R S).compDer D)
  exact ⟨Compatible.mk P D (funext fun r ↦ by simpa using hP r), Compatible.mk_right _ _ _⟩

end FormallySmooth

end Derivation
