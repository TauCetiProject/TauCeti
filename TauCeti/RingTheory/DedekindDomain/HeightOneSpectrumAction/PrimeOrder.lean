/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
import TauCeti.GroupTheory.GroupAction.Orbit.PrimeOrder
import TauCeti.GroupTheory.OrderOfElement.Basic

/-!
# Cyclic and prime-order group actions on the height-one spectrum

Let a finite group `G` act on a commutative ring `R` with invariant subring `A`, as `Gal(L/K)`
acts on `𝓞 L` over `𝓞 K`. The nonzero prime ideals of `R` (`HeightOneSpectrum R`, the finite
places when `R` is the ring of integers `𝓞 L` of a number field) with a given contraction to `A`
form one `G`-orbit, so the results of `TauCeti.GroupTheory.GroupAction.Orbit.PrimeOrder` apply to
this fibre. If `σ` generates `G` as a monoid (for instance any `σ ≠ 1` when `Nat.card G` is
prime, by `powers_eq_top_of_prime_card`), a property of one prime in the fibre that passes from
each `u` to `σ • u` holds on the whole fibre. If `Nat.card G` is prime, the fibre has `1` or
`Nat.card G` elements, exactly `Nat.card G` if some `σ` moves a prime in it.

## Main results

All in the namespace `IsDedekindDomain.HeightOneSpectrum`:

* `induction_on_under_asIdeal`, `induction_on_under`: fibre induction along a generator `σ`.
* `smul_eq_self_iff_forall_eq_of_under_asIdeal_eq`, `smul_eq_self_iff_forall_eq_of_under_eq`:
  a generator `σ` fixes a prime exactly when it is alone in its fibre.
* `natCard_setOf_under_asIdeal_eq_eq_card_of_smul_ne`, `natCard_setOf_under_eq_eq_card_of_smul_ne`,
  `natCard_setOf_under_asIdeal_eq_one_or_eq_card`, `natCard_setOf_under_eq_one_or_eq_card`: fibre
  sizes for `G` of prime order.

## Attribution

Adapted from `New.FinPlace.induction_on_comap` in grh-lean (https://github.com/lsernau/grh-lean
at commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC),
file `src/Lib/GaloisRep/BaseChange/PrimeDegreeTransfer.lean`. Follows the earlier Tau Ceti
formalization of this fibre API by @weiwensangsang in Tau Ceti PR #53318.
-/

public section

open scoped Pointwise

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [MulSemiringAction G R]
  {A : Type*} [CommRing A] [Algebra A R] [SMulCommClass G A R] [Algebra.IsInvariant A R G]

/-- Fibre induction along a monoid generator `σ` of `G`, acting on `R` with invariants `A`: a
property of `w` that passes from each nonzero prime `u` with `u.asIdeal.under A =
w.asIdeal.under A` to `σ • u` holds at every such prime. -/
@[elab_as_elim]
theorem induction_on_under_asIdeal {σ : G} (hgen : Submonoid.powers σ = ⊤)
    {motive : HeightOneSpectrum R → Prop} {w : HeightOneSpectrum R} (w' : HeightOneSpectrum R)
    (h : w'.asIdeal.under A = w.asIdeal.under A) (hw : motive w)
    (h_smul : ∀ u : HeightOneSpectrum R,
      u.asIdeal.under A = w.asIdeal.under A → motive u → motive (σ • u)) :
    motive w' := by
  have := TauCeti.finite_of_powers_eq_top hgen
  exact MulAction.induction_on_orbit_of_powers_eq_top hgen w'
    ((mem_orbit_iff_under_asIdeal_eq (A := A) (G := G)).mpr h) hw
    (fun u hu ↦ h_smul u ((mem_orbit_iff_under_asIdeal_eq (A := A) (G := G)).mp hu))

/-- For `G` acting on `R` with invariants `A`, a monoid generator `σ` of `G` fixes `w` exactly when
`w` is the only nonzero prime of `R` whose contraction is `w.asIdeal.under A`. -/
theorem smul_eq_self_iff_forall_eq_of_under_asIdeal_eq {σ : G} (hgen : Submonoid.powers σ = ⊤)
    {w : HeightOneSpectrum R} :
    σ • w = w ↔
      ∀ w' : HeightOneSpectrum R, w'.asIdeal.under A = w.asIdeal.under A → w' = w := by
  have := TauCeti.finite_of_powers_eq_top hgen
  rw [MulAction.smul_eq_self_iff_orbit_eq_singleton_of_powers_eq_top hgen]
  simp only [Set.eq_singleton_iff_unique_mem, true_and,
    mem_orbit_iff_under_asIdeal_eq (A := A) (G := G)]

/-- For `G` of prime order acting on `R` with invariants `A`, if some `σ : G` moves `w`, then
`Nat.card G` nonzero primes of `R` have the same contraction as `w`. -/
theorem natCard_setOf_under_asIdeal_eq_eq_card_of_smul_ne (hprime : (Nat.card G).Prime) {σ : G}
    {w : HeightOneSpectrum R} (hw : σ • w ≠ w) :
    Nat.card {w' : HeightOneSpectrum R | w'.asIdeal.under A = w.asIdeal.under A} =
      Nat.card G := by
  have : Finite G := Nat.finite_of_card_ne_zero hprime.ne_zero
  rw [setOf_under_asIdeal_eq_eq_orbit (A := A) (G := G)]
  exact MulAction.natCard_orbit_eq_card_of_prime_card_of_smul_ne hprime hw

/-- For `G` of prime order acting on `R` with invariants `A`, `1` or `Nat.card G` nonzero primes
of `R` have the same contraction as `w`. -/
theorem natCard_setOf_under_asIdeal_eq_one_or_eq_card (hprime : (Nat.card G).Prime)
    (w : HeightOneSpectrum R) :
    Nat.card {w' : HeightOneSpectrum R | w'.asIdeal.under A = w.asIdeal.under A} = 1 ∨
      Nat.card {w' : HeightOneSpectrum R | w'.asIdeal.under A = w.asIdeal.under A} =
        Nat.card G := by
  have : Finite G := Nat.finite_of_card_ne_zero hprime.ne_zero
  rw [setOf_under_asIdeal_eq_eq_orbit (A := A) (G := G)]
  exact MulAction.natCard_orbit_eq_one_or_eq_card_of_prime_card hprime w

section IsDomain

variable [IsDomain A] [IsDomain R] [Algebra.IsIntegral A R]

/-- Version of `induction_on_under_asIdeal` for `HeightOneSpectrum.under`. -/
@[elab_as_elim]
theorem induction_on_under {σ : G} (hgen : Submonoid.powers σ = ⊤)
    {motive : HeightOneSpectrum R → Prop} {w : HeightOneSpectrum R} (w' : HeightOneSpectrum R)
    (h : w'.under A = w.under A) (hw : motive w)
    (h_smul : ∀ u : HeightOneSpectrum R, u.under A = w.under A → motive u → motive (σ • u)) :
    motive w' := by
  have := TauCeti.finite_of_powers_eq_top hgen
  exact MulAction.induction_on_orbit_of_powers_eq_top hgen w'
    ((mem_orbit_iff_under_eq (A := A) (G := G)).mpr h) hw
    (fun u hu ↦ h_smul u ((mem_orbit_iff_under_eq (A := A) (G := G)).mp hu))

/-- Version of `smul_eq_self_iff_forall_eq_of_under_asIdeal_eq` for `HeightOneSpectrum.under`. -/
theorem smul_eq_self_iff_forall_eq_of_under_eq {σ : G} (hgen : Submonoid.powers σ = ⊤)
    {w : HeightOneSpectrum R} :
    σ • w = w ↔ ∀ w' : HeightOneSpectrum R, w'.under A = w.under A → w' = w := by
  have := TauCeti.finite_of_powers_eq_top hgen
  rw [MulAction.smul_eq_self_iff_orbit_eq_singleton_of_powers_eq_top hgen]
  simp only [Set.eq_singleton_iff_unique_mem, true_and,
    mem_orbit_iff_under_eq (A := A) (G := G)]

/-- Version of `natCard_setOf_under_asIdeal_eq_eq_card_of_smul_ne` for
`HeightOneSpectrum.under`. -/
theorem natCard_setOf_under_eq_eq_card_of_smul_ne (hprime : (Nat.card G).Prime) {σ : G}
    {w : HeightOneSpectrum R} (hw : σ • w ≠ w) :
    Nat.card {w' : HeightOneSpectrum R | w'.under A = w.under A} = Nat.card G := by
  have : Finite G := Nat.finite_of_card_ne_zero hprime.ne_zero
  rw [setOf_under_eq_eq_orbit (A := A) (G := G)]
  exact MulAction.natCard_orbit_eq_card_of_prime_card_of_smul_ne hprime hw

/-- Version of `natCard_setOf_under_asIdeal_eq_one_or_eq_card` for `HeightOneSpectrum.under`. -/
theorem natCard_setOf_under_eq_one_or_eq_card (hprime : (Nat.card G).Prime)
    (w : HeightOneSpectrum R) :
    Nat.card {w' : HeightOneSpectrum R | w'.under A = w.under A} = 1 ∨
      Nat.card {w' : HeightOneSpectrum R | w'.under A = w.under A} = Nat.card G := by
  have : Finite G := Nat.finite_of_card_ne_zero hprime.ne_zero
  rw [setOf_under_eq_eq_orbit (A := A) (G := G)]
  exact MulAction.natCard_orbit_eq_one_or_eq_card_of_prime_card hprime w

end IsDomain

end IsDedekindDomain.HeightOneSpectrum
