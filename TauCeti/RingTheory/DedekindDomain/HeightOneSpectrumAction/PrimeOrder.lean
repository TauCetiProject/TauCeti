/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
import TauCeti.Algebra.GroupAction.PrimeOrder

/-!
# Prime-order group actions on the height-one spectrum

Let `G` be a group of prime order `(Nat.card G).Prime` acting on a commutative ring `R` by ring
automorphisms with invariant subring `A` (`Algebra.IsInvariant A R G`), as for `Gal(L / K)` acting
on `𝓞 L` over `𝓞 K` in a prime-degree Galois extension. Since the orbits of `G` on
`HeightOneSpectrum R` are the fibres of contraction to `A` (`mem_orbit_iff_under_asIdeal_eq`,
`setOf_under_asIdeal_eq_orbit`), specializing the general prime-order orbit results in
`TauCeti.Algebra.GroupAction.PrimeOrder` yields transitive power action, fibre induction along
`σ ≠ 1`, equivalence between fixing a prime and uniqueness in its fibre, and the `1` vs.
`Nat.card G` cardinality dichotomy for contraction fibres.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.exists_pow_smul_eq_of_under_asIdeal_eq`,
  `exists_pow_smul_eq_of_under_eq`: powers of any `σ ≠ 1` act transitively on each fibre.
* `IsDedekindDomain.HeightOneSpectrum.induction_on_under_asIdeal`, `induction_on_under`: fibre
  induction along any `σ ≠ 1`.
* `IsDedekindDomain.HeightOneSpectrum.smul_eq_self_iff_forall_eq_of_under_asIdeal_eq`,
  `smul_eq_self_iff_forall_eq_of_under_eq`: `σ • w = w` iff `w` is unique in its contraction fibre.
* `IsDedekindDomain.HeightOneSpectrum.natCard_setOf_under_asIdeal_eq_of_smul_ne`,
  `natCard_setOf_under_asIdeal_eq_one_or_eq_card`, `natCard_setOf_under_eq_of_smul_ne`,
  `natCard_setOf_under_eq_one_or_eq_card`: fibre cardinality dichotomy (`1` or `Nat.card G`).

## Provenance

Adapted and generalized from `New.FinPlace.induction_on_comap` in
`src/Lib/GaloisRep/BaseChange/PrimeDegreeTransfer.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped Pointwise

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [MulSemiringAction G R]
  {A : Type*} [CommRing A] [Algebra A R] [SMulCommClass G A R] [Algebra.IsInvariant A R G]

/-- In a prime-order group `G` acting on `R` with invariants `A`, any `σ ≠ 1` carries `w` to any
`w'` with the same contraction `asIdeal.under A` via `σ ^ k` with `k < Nat.card G`. -/
theorem exists_pow_smul_eq_of_under_asIdeal_eq (hprime : (Nat.card G).Prime) {σ : G} (hσ : σ ≠ 1)
    {w w' : HeightOneSpectrum R} (h : w'.asIdeal.under A = w.asIdeal.under A) :
    ∃ k < Nat.card G, σ ^ k • w = w' := by
  have : Finite G := Nat.finite_of_card_ne_zero hprime.ne_zero
  exact MulAction.exists_pow_smul_eq_of_prime_card_of_mem_orbit hprime hσ
    ((mem_orbit_iff_under_asIdeal_eq (A := A) (G := G)).mpr h)

/-- Fibre induction along `σ ≠ 1` in a prime-order group `G` acting on `R` with invariants `A`. -/
@[elab_as_elim]
theorem induction_on_under_asIdeal (hprime : (Nat.card G).Prime) {σ : G} (hσ : σ ≠ 1)
    {motive : HeightOneSpectrum R → Prop} {w : HeightOneSpectrum R} (w' : HeightOneSpectrum R)
    (h : w'.asIdeal.under A = w.asIdeal.under A) (hw : motive w)
    (h_smul : ∀ u : HeightOneSpectrum R,
      u.asIdeal.under A = w.asIdeal.under A → motive u → motive (σ • u)) :
    motive w' := by
  have : Finite G := Nat.finite_of_card_ne_zero hprime.ne_zero
  exact MulAction.induction_on_orbit_of_prime_card hprime hσ w'
    ((mem_orbit_iff_under_asIdeal_eq (A := A) (G := G)).mpr h) hw
    (fun u hu ↦ h_smul u ((mem_orbit_iff_under_asIdeal_eq (A := A) (G := G)).mp hu))

/-- In a prime-order group `G` acting on `R` with invariants `A`, `σ ≠ 1` fixes `w` iff `w` is
the unique height-one prime with contraction `w.asIdeal.under A`. -/
theorem smul_eq_self_iff_forall_eq_of_under_asIdeal_eq (hprime : (Nat.card G).Prime) {σ : G}
    (hσ : σ ≠ 1) {w : HeightOneSpectrum R} :
    σ • w = w ↔
      ∀ w' : HeightOneSpectrum R, w'.asIdeal.under A = w.asIdeal.under A → w' = w := by
  have : Finite G := Nat.finite_of_card_ne_zero hprime.ne_zero
  rw [MulAction.smul_eq_self_iff_orbit_eq_singleton_of_prime_card hprime hσ]
  simp only [Set.eq_singleton_iff_unique_mem, true_and,
    mem_orbit_iff_under_asIdeal_eq (A := A) (G := G)]

/-- If a prime-order group `G` acts on `R` with invariants `A` and some `σ : G` moves `w`, then
the contraction fibre of `w` has cardinality `Nat.card G`. -/
theorem natCard_setOf_under_asIdeal_eq_of_smul_ne (hprime : (Nat.card G).Prime) {σ : G}
    {w : HeightOneSpectrum R} (hw : σ • w ≠ w) :
    Nat.card {w' : HeightOneSpectrum R | w'.asIdeal.under A = w.asIdeal.under A} =
      Nat.card G := by
  have : Finite G := Nat.finite_of_card_ne_zero hprime.ne_zero
  rw [setOf_under_asIdeal_eq_orbit (A := A) (G := G)]
  exact MulAction.natCard_orbit_eq_card_of_prime_card_of_smul_ne hprime hw

/-- For a prime-order group `G` acting on `R` with invariants `A`, the contraction fibre of every
height-one prime `w` has cardinality `1` or `Nat.card G`. -/
theorem natCard_setOf_under_asIdeal_eq_one_or_eq_card (hprime : (Nat.card G).Prime)
    (w : HeightOneSpectrum R) :
    Nat.card {w' : HeightOneSpectrum R | w'.asIdeal.under A = w.asIdeal.under A} = 1 ∨
      Nat.card {w' : HeightOneSpectrum R | w'.asIdeal.under A = w.asIdeal.under A} =
        Nat.card G := by
  have : Finite G := Nat.finite_of_card_ne_zero hprime.ne_zero
  rw [setOf_under_asIdeal_eq_orbit (A := A) (G := G)]
  exact MulAction.natCard_orbit_eq_one_or_eq_card_of_prime_card hprime w

section IsDomain

variable [IsDomain A] [IsDomain R]

/-- Domain counterpart of `exists_pow_smul_eq_of_under_asIdeal_eq` for `HeightOneSpectrum.under`. -/
theorem exists_pow_smul_eq_of_under_eq (hprime : (Nat.card G).Prime) {σ : G} (hσ : σ ≠ 1)
    {w w' : HeightOneSpectrum R}
    (h : haveI : Finite G := Nat.finite_of_card_ne_zero hprime.ne_zero
      haveI : Algebra.IsIntegral A R := Algebra.IsInvariant.isIntegral A R G
      w'.under A = w.under A) :
    ∃ k < Nat.card G, σ ^ k • w = w' := by
  have : Finite G := Nat.finite_of_card_ne_zero hprime.ne_zero
  have : Algebra.IsIntegral A R := Algebra.IsInvariant.isIntegral A R G
  exact exists_pow_smul_eq_of_under_asIdeal_eq (A := A) hprime hσ
    (by simpa only [under_asIdeal] using congrArg HeightOneSpectrum.asIdeal h)

/-- Fibre induction along `σ ≠ 1` across the contraction fibre `HeightOneSpectrum.under A`. -/
@[elab_as_elim]
theorem induction_on_under (hprime : (Nat.card G).Prime) {σ : G} (hσ : σ ≠ 1)
    {motive : HeightOneSpectrum R → Prop} {w : HeightOneSpectrum R} (w' : HeightOneSpectrum R)
    (h : haveI : Finite G := Nat.finite_of_card_ne_zero hprime.ne_zero
      haveI : Algebra.IsIntegral A R := Algebra.IsInvariant.isIntegral A R G
      w'.under A = w.under A)
    (hw : motive w)
    (h_smul : haveI : Finite G := Nat.finite_of_card_ne_zero hprime.ne_zero
      haveI : Algebra.IsIntegral A R := Algebra.IsInvariant.isIntegral A R G
      ∀ u : HeightOneSpectrum R, u.under A = w.under A → motive u → motive (σ • u)) :
    motive w' := by
  have : Finite G := Nat.finite_of_card_ne_zero hprime.ne_zero
  have : Algebra.IsIntegral A R := Algebra.IsInvariant.isIntegral A R G
  exact induction_on_under_asIdeal (A := A) (motive := motive) hprime hσ w'
    (by simpa only [under_asIdeal] using congrArg HeightOneSpectrum.asIdeal h) hw
    (fun u hu ↦ h_smul u (by simpa only [HeightOneSpectrum.ext_iff, under_asIdeal] using hu))

/-- Domain counterpart of `smul_eq_self_iff_forall_eq_of_under_asIdeal_eq` for `under A`. -/
theorem smul_eq_self_iff_forall_eq_of_under_eq (hprime : (Nat.card G).Prime) {σ : G} (hσ : σ ≠ 1)
    {w : HeightOneSpectrum R} :
    haveI : Finite G := Nat.finite_of_card_ne_zero hprime.ne_zero
    haveI : Algebra.IsIntegral A R := Algebra.IsInvariant.isIntegral A R G
    σ • w = w ↔ ∀ w' : HeightOneSpectrum R, w'.under A = w.under A → w' = w := by
  have : Finite G := Nat.finite_of_card_ne_zero hprime.ne_zero
  have : Algebra.IsIntegral A R := Algebra.IsInvariant.isIntegral A R G
  simpa only [HeightOneSpectrum.ext_iff, under_asIdeal] using
    smul_eq_self_iff_forall_eq_of_under_asIdeal_eq (A := A) hprime hσ (w := w)

/-- Domain counterpart of `natCard_setOf_under_asIdeal_eq_of_smul_ne` for `under A`. -/
theorem natCard_setOf_under_eq_of_smul_ne (hprime : (Nat.card G).Prime) {σ : G}
    {w : HeightOneSpectrum R} (hw : σ • w ≠ w) :
    haveI : Finite G := Nat.finite_of_card_ne_zero hprime.ne_zero
    haveI : Algebra.IsIntegral A R := Algebra.IsInvariant.isIntegral A R G
    Nat.card {w' : HeightOneSpectrum R | w'.under A = w.under A} = Nat.card G := by
  have : Finite G := Nat.finite_of_card_ne_zero hprime.ne_zero
  have : Algebra.IsIntegral A R := Algebra.IsInvariant.isIntegral A R G
  simpa only [HeightOneSpectrum.ext_iff, under_asIdeal] using
    natCard_setOf_under_asIdeal_eq_of_smul_ne (A := A) hprime hw

/-- Domain counterpart of `natCard_setOf_under_asIdeal_eq_one_or_eq_card` for `under A`. -/
theorem natCard_setOf_under_eq_one_or_eq_card (hprime : (Nat.card G).Prime)
    (w : HeightOneSpectrum R) :
    haveI : Finite G := Nat.finite_of_card_ne_zero hprime.ne_zero
    haveI : Algebra.IsIntegral A R := Algebra.IsInvariant.isIntegral A R G
    Nat.card {w' : HeightOneSpectrum R | w'.under A = w.under A} = 1 ∨
      Nat.card {w' : HeightOneSpectrum R | w'.under A = w.under A} = Nat.card G := by
  have : Finite G := Nat.finite_of_card_ne_zero hprime.ne_zero
  have : Algebra.IsIntegral A R := Algebra.IsInvariant.isIntegral A R G
  simpa only [HeightOneSpectrum.ext_iff, under_asIdeal] using
    natCard_setOf_under_asIdeal_eq_one_or_eq_card (A := A) hprime w

end IsDomain

end IsDedekindDomain.HeightOneSpectrum
