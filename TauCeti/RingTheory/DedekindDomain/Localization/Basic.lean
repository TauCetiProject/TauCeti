/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Localization.Defs
-- Proof-only: `IsLocalization.isDedekindDomain`.
import Mathlib.RingTheory.DedekindDomain.Dvr
import TauCeti.RingTheory.Localization.Defs

/-!
# Localizations of Dedekind domains

A localization `B` of a domain `A` at a submonoid `M` is either the zero ring (when `0 ∈ M`) or
inverts only non-zero-divisors (`TauCeti.IsLocalization.le_nonZeroDivisors_of_nontrivial`). In
the second case, if `A` is a Dedekind domain then so is `B` (Mathlib's
`IsLocalization.isDedekindDomain`, which takes the condition `M ≤ A⁰` and the domain `B`). The
statement here takes `Nontrivial B` instead.

If no nonzero prime of `A` generates the unit ideal of `B`, then `M` consists of units, so that `A`
and `B` are isomorphic by `IsLocalization.atUnits`. This holds for every commutative ring `A` that
is not a field.

## Main results

* `TauCeti.IsLocalization.isDedekindDomain_of_nontrivial`: a nontrivial localization of a
  Dedekind domain is a Dedekind domain.
* `TauCeti.IsLocalization.le_isUnit_submonoid_of_forall_map_ne_top`: a localization in which no
  nonzero prime becomes the unit ideal inverts only units.
-/

public section

open IsDedekindDomain

namespace TauCeti.IsLocalization

variable {A : Type*} [CommRing A] [IsDedekindDomain A] (M : Submonoid A) (B : Type*) [CommRing B]
  [Nontrivial B] [Algebra A B] [IsLocalization M B]

include M in
/-- A nontrivial localization of a Dedekind domain is a Dedekind domain. The zero ring, the
localization at a submonoid containing `0`, is not. -/
theorem isDedekindDomain_of_nontrivial : IsDedekindDomain B :=
  have hM := le_nonZeroDivisors_of_nontrivial M B
  have := _root_.IsLocalization.isDomain_of_le_nonZeroDivisors B hM
  _root_.IsLocalization.isDedekindDomain A hM B

/-- If `B` is the localization at `M` of a commutative ring `A` that is not a field, and no nonzero
prime of `A` generates the unit ideal of `B`, then every element of `M` is already a unit of `A`. -/
theorem le_isUnit_submonoid_of_forall_map_ne_top {A : Type*} [CommRing A] (hA : ¬ IsField A)
    (M : Submonoid A) (B : Type*) [CommRing B] [Algebra A B] [IsLocalization M B]
    (h : ∀ v : HeightOneSpectrum A, v.asIdeal.map (algebraMap A B) ≠ ⊤) :
    M ≤ IsUnit.submonoid A := fun s hs ↦ by
  by_contra hsu
  have : Nontrivial A := nontrivial_of_ne s 1 fun h ↦ hsu (h ▸ isUnit_one)
  obtain ⟨P, hP, hsP⟩ := exists_max_ideal_of_mem_nonunits hsu
  exact h ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP hA⟩
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hsP)
      (_root_.IsLocalization.map_units B ⟨s, hs⟩))

end TauCeti.IsLocalization
