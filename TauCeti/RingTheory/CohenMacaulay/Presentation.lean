/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CohenMacaulay.Quotient
public import TauCeti.RingTheory.CohenMacaulay.Localization
public import TauCeti.RingTheory.KrullDimension.Presentation
import TauCeti.RingTheory.CohenMacaulay.Ring
import TauCeti.RingTheory.Extension.Presentation.Basic
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Cohen–Macaulay local rings of complete intersections over fields

Let `A` be an algebra over a field, presented with finitely many variables and relations. If the
Krull dimension of `A` is at most the number of variables minus the number of relations, as a
subtraction of natural numbers, then `A` has Cohen–Macaulay local rings. There are two cases.

* If there are at most as many relations as variables, `A` is a global complete intersection. At a
  closed point, localize the polynomial presentation: the ambient regular local ring has dimension
  the number of variables, and the quotient has the expected dimension, so the equations form a
  regular sequence.
* If there are more relations than variables, the difference is `0` and the bound says that `A` has
  dimension at most zero. Every zero-dimensional Noetherian ring has Cohen–Macaulay local rings.

Localization gives the assertion at arbitrary primes.

## References

* The Stacks Project, Section 10.135, *Local complete intersections* (Tag 00S8).
* The Stacks Project, Proposition 10.103.4 (Tag 00N6).
-/

public section

open IsLocalRing

namespace Algebra.Presentation

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
variable {ι σ : Type*} [Finite ι] [Finite σ] (P : Presentation k A ι σ)

/-- Let `A` be an algebra over a field with a presentation by finitely many variables `ι` and
relations `σ`, such that `ringKrullDim A ≤ Nat.card ι - Nat.card σ`, with subtraction of natural
numbers. Then the local ring of `A` at a maximal ideal is Cohen–Macaulay. If there are at most as
many relations as variables, `A` is a global complete intersection, and the inequality opposite to
the bound follows from Krull's height theorem. If there are more, the bound says that `A` has
dimension at most zero. -/
theorem isCohenMacaulay_localization_atMaximal
    (hdim : ringKrullDim A ≤ P.dimension) (m : Ideal A) [m.IsMaximal] :
    Module.IsCohenMacaulay (Localization.AtPrime m) (Localization.AtPrime m) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have := P.finitePresentation_of_isFinite
  rcases lt_or_ge (Nat.card ι) (Nat.card σ) with hlt | hcard
  · have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
    rw [dimension, Nat.sub_eq_zero_of_le hlt.le] at hdim
    have : Ring.KrullDimLE 0 A := Ring.krullDimLE_iff.mpr (by exact_mod_cast hdim)
    exact (TauCeti.Ring.IsCohenMacaulay.of_krullDimLE_zero (R := A)).isCohenMacaulay_localization m
  let q := m.comap (algebraMap P.Ring A)
  have : q.IsMaximal := Ideal.comap_isMaximal_of_surjective _ P.algebraMap_surjective
  let Q := Localization.AtPrime q
  let B := Localization.AtPrime m
  let φ : Q →ₐ[k] B := Localization.localAlgHom q m (IsScalarTower.toAlgHom k P.Ring A) rfl
  let : Algebra Q B := φ.toRingHom.toAlgebra
  have hsurj : Function.Surjective (algebraMap Q B) := P.localAlgHom_surjective m
  obtain ⟨rs, hrs, hspan⟩ :=
    Ideal.exists_ofList_eq_span_range (algebraMap P.Ring Q ∘ P.relation)
  have hker : RingHom.ker (algebraMap Q B) = Ideal.ofList rs := by
    rw [hspan]
    exact P.ker_localAlgHom m
  have hB : ringKrullDim B = P.dimension := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m B]
    exact le_antisymm (Ideal.height_le_ringKrullDim_of_isPrime.trans hdim)
      (WithBot.coe_le_coe.mpr (P.dimension_le_height_of_isMaximal m))
  have hQ : ringKrullDim Q = Nat.card ι := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q Q,
      MvPolynomial.height_eq_natCard_of_isMaximal]
    rfl
  apply Module.IsCohenMacaulay.of_surjective_of_ringKrullDim_add_length_eq
    TauCeti.IsRegularLocalRing.isCohenMacaulay hsurj rs hker
  rw [hB, hQ]
  rw [hrs, dimension]
  norm_cast
  omega

/-- Let `A` be an algebra over a field with a presentation by finitely many variables `ι` and
relations `σ`, such that `ringKrullDim A ≤ Nat.card ι - Nat.card σ`, with subtraction of natural
numbers. Then every local ring of `A` is Cohen–Macaulay. This covers global complete intersections
and, when there are more relations than variables, algebras of dimension at most zero. -/
theorem isCohenMacaulay_localization
    (hdim : ringKrullDim A ≤ P.dimension) (p : Ideal A) [p.IsPrime] :
    Module.IsCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) := by
  have := P.finitePresentation_of_isFinite
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  exact (TauCeti.Ring.isCohenMacaulay_iff_forall_isMaximal.mpr fun m _ ↦
    P.isCohenMacaulay_localization_atMaximal hdim m).isCohenMacaulay_localization p

end Algebra.Presentation
