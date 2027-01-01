/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.Algebra.GroupWithZero.Action.Regular
import Mathlib.RingTheory.Localization.Pi
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Algebra.Subalgebra.Basic

/-!
# The fraction `t/s` in an away localisation

A localisation `S` of `A` away from `s` inverts `s`, so it contains `t/s` for every `t : A`.
Mathlib names the inverse itself — `IsLocalization.Away.invSelf s` is `1/s` — but not the general
fraction; this file names it and gives the identities that manipulating it needs: scaling `1/s`
by `t`, and clearing the denominator on either side. It also records exactly when the image of an
element is a nonzerodivisor in a localisation away from another element, and lifts ring
homomorphisms into possibly non-commutative semirings along an away localisation.

Nothing here is topological or Huber-specific — it is `IsLocalization` algebra over an arbitrary
commutative semiring, for an arbitrary localisation away from `s` — so it is stated outside the
Huber namespace, alongside `TauCeti/RingTheory/Localization/DenIdeal.lean`.

## Main definitions

* `TauCeti.Localization.divBy`: the element `t/s` of a localisation away from `s`.
* `IsLocalization.Away.liftNoncomm`: lift a ring homomorphism into a possibly non-commutative
  semiring along an away localisation.

## Main results

* `Subalgebra.isSMulRegular_natCast_localizationAway`: multiplication by `p` is injective on
  every `A`-subalgebra of `A[1/p]` for `p : ℕ`.
* `TauCeti.Localization.divBy_one`: `1/s` is Mathlib's `IsLocalization.Away.invSelf`.
* `TauCeti.Localization.invSelf_mul_algebraMap`: scaling `1/s` by `t` gives `t/s`.
* `TauCeti.Localization.algebraMap_mul_divBy` and
  `TauCeti.Localization.divBy_mul_algebraMap`: `s · (t/s) = t` in both orders.
* `TauCeti.Localization.divBy_zero`, `TauCeti.Localization.divBy_add` and
  `TauCeti.Localization.divBy_mul`: `t/s` is additive and `A`-linear in the
  numerator.
* `TauCeti.Localization.divBy_mul_cancel_left` and
  `TauCeti.Localization.divBy_mul_cancel_right`: `(s · t)/s = t` and `(t · s)/s = t`.
* `TauCeti.Localization.divBy_mul_mul_left` and
  `TauCeti.Localization.divBy_mul_mul_right`: `(u · t)/(u · s) = t/s` and `(t · u)/(s · u) = t/s`,
  given that `S` is a localisation away from the rescaled denominator as well.
* `TauCeti.Localization.divBy_self`: `s/s = 1`.
* `TauCeti.Localization.mk'_pow_eq_invSelf_pow_mul`: a fraction `t/sⁿ` is `(1/s)ⁿ · t`.
* `TauCeti.Localization.adjoin_invSelf_eq_top`: `S` is generated over `A` by `1/s`.
* `TauCeti.Localization.adjoin_divBy_eq_top`: as soon as the numerators `T` together with the
  denominator `s` generate the unit ideal, the fractions `t/s` alone already generate `S` over
  `A`.
* `TauCeti.Localization.divBy_mul_divBy_of_eq_mul`: for `s = u * r`, the fraction `(a · b)/s`
  splits as `(a · r)/s · (b · u)/s`, each half carrying one factor of the denominator.
* `TauCeti.Localization.isUnit_of_comp_algebraMap`: a ring homomorphism out of the localisation
  whose restriction along `algebraMap A S` is `φ` makes `φ s` a unit.
* `TauCeti.Localization.map_divBy_eq_mul_inv`: such a homomorphism sends `t/s` to
  `φ t * (φ s)⁻¹`.
* `TauCeti.Localization.awayLift_divBy`: the comparison map to a localisation at a multiple
  `w = u * r` rescales fractions by the cofactor, sending `a/u` to `(a · r)/w`.
* `RingHom.awayMap_divBy`: the map induced on localisations by a ring homomorphism
  `f` pushes fractions along `f`, sending `a/u` to `f(a)/f(u)`.
* `TauCeti.Localization.map_adjoin_divBy_le` and
  `TauCeti.Localization.map_integralClosure_adjoin_divBy_le`: that map carries `R[T/s]`, and its
  integral closure in the localisation, into `R'[T'/f(s)]` and its integral closure, as soon as
  `f` carries `R` into `R'` and `T` into `T'`.
* `IsLocalization.Away.of_dvd_pow_of_dvd_pow`: inverting `x` also localizes away from `g` when
  each of `g` and `x` divides a power of the other.
* `IsLocalization.Away.algebraMap_surjective_of_sq_dvd`: if `s ^ 2 ∣ s`, a localization of `A` away
  from `s` is a quotient of `A`.
* `IsLocalization.Away.map_symm_algebraMap`: a bijective map of arbitrary away-localizations
  has inverse `b ↦ a/t` whenever `f a = f t * b`.
* `IsLocalization.Away.injective_iff_isRegular`: the localization map away from `x` is injective
  if and only if `x` is regular.
* `IsLocalization.Away.faithfulSMul_iff_isRegular`: the same criterion for `FaithfulSMul`.
* `IsLocalization.Away.isSMulRegular_of_faithfulSMul`: if `A` embeds in its localization away from
  `x`, then multiplication by `x` is injective on `A`.
* `IsLocalization.Away.eq_mul_invSelf_pow_iff`: clearing `(1/x)ⁿ`, `f = g · (1/x)ⁿ` exactly when
  `f · xⁿ = g`.
* `IsLocalization.Away.exists_forall_ge_eq_mul_invSelf_pow`: every element is `a · (1/x)ⁿ` for all
  large `n`.
* `IsLocalization.Away.algebraMap_mul_invSelf_pow_mem_range_iff`: `a · (1/x)ⁿ` comes from the
  original ring exactly when `xⁿ` divides `a`.
* `IsLocalization.Away.map_mem_subsemiring`: a ring homomorphism out of a localization away from `x`
  takes values in any subsemiring containing the images of the original ring and of `1/x`.
* `IsLocalization.Away.exists_mk'_pow_eq`: every element of a localization away from `x` is a
  fraction `a / x ^ m`.
* `IsLocalization.Away.isInteger_algebraMap_mul_of_forall_pow_dvd`: if every power of `x` divides
  `r`, then all multiples of `r` in a localization away from `x` come from the original ring.
* `IsLocalization.Away.map_eq` and `IsLocalization.Away.map_mk'`: the map `A_t → B_{f t}`
  induced by `f : A →+* B` sends `[a]` to `[f a]` and the fraction `a / s` to `f a / f s`.
* `IsLocalization.isLocalizationAway_algebraMap_natCast`: for an `A`-algebra `B` and `n : ℕ`, a
  localization of `B` away from `n` is one away from the image of `n : A`.
* `IsLocalization.Away.isSMulRegular_algebraMap_iff`: an element becomes a nonzerodivisor after
  inverting `r` exactly when its annihilator is killed by powers of `r`.
* `IsLocalization.Away.liftNoncomm_eq`, `IsLocalization.Away.liftNoncomm_comp`,
  `IsLocalization.Away.liftNoncomm_mk'_pow`, `IsLocalization.Away.liftNoncomm_divBy`: the lifted
  ring homomorphism into a possibly non-commutative semiring extends the given map along
  `algebraMap` and computes on localized fractions.
* `IsLocalization.Away.liftNoncomm_unique`: it is the only ring homomorphism doing so.
* `IsLocalization.Away.algHomEquiv`: algebra maps out of a localization of `R` away from `x` are the
  algebra maps out of `R` that send `x` to a unit.
* `IsLocalization.Away.exists_isLocalizationAway_apply_eq_one`: for an algebra map `ε : S →ₐ[k] k`
  and a homomorphism `φ` from `R` to a monoid with zero with `φ x` nilpotent, the localization `S`
  of `R` away from `x` is also the localization away from some `g` with `ε g = 1` and `φ g = 0`.
* `RingHom.map_comp_algebraMap_eq_algebraMap_comp_awayMap`: localization maps commute with away maps
  through compatible algebra towers.
* `Localization.isScalarTower_awayMap`: the algebra structure on `B_z` over `A_z` given by
  `Localization.awayMap` is compatible with the maps from `A`.
* `Localization.awayNatCastMap_injective`: the map `R[1/n] → S[1/n]` induced by an injective
  homomorphism `R → S` is injective.
* `Localization.bijective_pi_awayNatCastMap`, `Localization.bijective_compLeft_awayNatCastMap`: if
  `R` is a finite product of rings `S k`, then `R[1/n]` is the product of the `S k[1/n]`, and
  vectors over `R[1/n]` are families of vectors over the `S k[1/n]`.
* `IsLocalization.Away.eventually_zpow_mul_isInteger`: for a unit `τ` of an away localization `D`
  of `B` with `algebraMap B D t = τ`, every element `x : D` lies in the image of `B`
  (`IsLocalization.IsInteger B`) after multiplying by sufficiently large integer powers `τ ^ j`.
* `RingHom.surjective_of_surjective_of_isLocalizationAway`: if `θA` is surjective, `h p` is a unit,
  and `θB ∘ h = algebraMap ∘ θA`, then `θB` maps onto the localization away from `θA p`.

## Provenance

`divBy` and its identities are ported from AINTLIB's
`projects/AdicSpaces/Adic spaces/LocalizationTopology.lean`, branch `dev/adic-spaces`, commit
`d9f2fbbb`, where they are stated for the concrete `Localization.Away s` over a commutative ring
inside the Huber development. They are generalised here to an arbitrary `IsLocalization.Away`
over a commutative semiring, linked to Mathlib's `IsLocalization.Away.invSelf`, and moved out of
the Huber namespace because nothing about them is topological. The topological part of that port
is `TauCeti/RingTheory/Huber/LocalizationTopology/Basic.lean`, which records the same provenance.

`divBy_mul_divBy_of_eq_mul`, `awayLift_divBy` and `awayMap_divBy` are **later additions with no
AINTLIB analogue** — checked against `dev/adic-spaces` at commit `37bbdaeb9`, which has neither the
splitting identity for a factored denominator nor any statement about `IsLocalization.Away.lift` on
distinguished fractions, and does not mention `IsLocalization.Away.map` at all. All three are
proved here directly from Mathlib's `mk'` API.

`adjoin_invSelf_eq_top` and `adjoin_divBy_eq_top` are **also later additions with no AINTLIB
analogue**, checked against the same commit. What that source has is
`locSubring_isNoetherianRing`, which presents the *ring of definition* `A₀[t₁/s, …, tₙ/s]` as an
image of `MvPolynomial T A₀`; that surjectivity is true by construction, since `locSubring` is
defined as the adjoin, and it says nothing about the localisation `S` itself. Generating the whole
of `S` over `A` is a strictly stronger statement and needs the hypothesis on `T` below, which the
source never states.

`mk'_pow_eq_invSelf_pow_mul` is **also a later addition with no AINTLIB analogue**, proved here
directly from Mathlib's `mk'` API.

`IsLocalization.Away.injective_iff_isRegular` is **also a later addition with no AINTLIB analogue**,
proved here directly from Mathlib's `IsLocalization.injective_iff_isRegular`, and so are its
restatements `IsLocalization.Away.faithfulSMul_iff_isRegular` and
`IsLocalization.Away.isSMulRegular_of_faithfulSMul`.

`Localization.bijective_pi_awayNatCastMap` and `Localization.bijective_compLeft_awayNatCastMap` are
**also later additions with no AINTLIB analogue**, proved here from Mathlib's
`IsLocalization.bijective_lift_piRingHom_algebraMap_comp_piEvalRingHom`.

`IsLocalization.Away.eq_mul_invSelf_pow_iff` is **also a later addition with no AINTLIB analogue**,
proved here directly from Mathlib's `IsLocalization.Away.mul_invSelf`. Its consequences
`IsLocalization.Away.exists_forall_ge_eq_mul_invSelf_pow` and
`IsLocalization.Away.algebraMap_mul_invSelf_pow_mem_range_iff` have none either.

`IsLocalization.Away.exists_mk'_pow_eq` is **also a later addition with no AINTLIB analogue**,
proved here directly from Mathlib's `IsLocalization.exists_mk'_eq`.

`IsLocalization.Away.isSMulRegular_algebraMap_iff`, which says when an element becomes a
nonzerodivisor in the localisation, is **also a later addition with no AINTLIB analogue**, proved
here directly from Mathlib's `mk'` API.

`Localization.isScalarTower_awayMap` is **also a later addition with no AINTLIB analogue**, proved
here directly from Mathlib's `IsLocalization.map_eq`.

`IsLocalization.Away.map_eq` and `IsLocalization.Away.map_mk'` are **also later additions with no
AINTLIB analogue**: they specialise Mathlib's `IsLocalization.map_eq` and `IsLocalization.map_mk'`
to `IsLocalization.Away.map`.

`map_divBy_eq_mul_inv` is a **generalisation of an AINTLIB statement**, checked against the same
commit. There, `awayLift_divByS_one_eq_unit_inv` in
`projects/AdicSpaces/Adic spaces/WedhornAwayMapSaturation.lean` records the numerator-`1` case
for `IsLocalization.Away.lift` into `Localization.Away s`; the version here has an arbitrary
numerator, an arbitrary localisation away from `s`, and an arbitrary homomorphism out of it,
asking only that it restrict to `φ` along `algebraMap`, from which `isUnit_of_comp_algebraMap`
recovers the unit the inverse is taken at. The proof is written here directly from
`divBy_mul_algebraMap`.

`RingHom.surjective_of_surjective_of_isLocalizationAway` is adapted and generalized from
`New.Period.thetaBPlus_surjective` in `src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).

`IsLocalization.Away.map_mem_subsemiring` generalizes the step of the fixed-ratio argument in
`src/Lib/PadicHodge/Crystalline/FixedRatios.lean` of the community Riemann Hypothesis repository at
`bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC) that places the `p`-adic scalars in the
chart ring. The proof here is direct from `IsLocalization.Away.eq_mul_invSelf_pow_iff`.

## References

* [C. Birkbeck, *AINTLIB*](https://github.com/CBirkbeck/AINTLIB), branch `dev/adic-spaces`,
  commit `d9f2fbbb`, `projects/AdicSpaces/Adic spaces/LocalizationTopology.lean`
* [grh-lean](https://github.com/lsernau/grh-lean), commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC, `src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean`
  (`New.Period.thetaBPlus_surjective`)
-/

public section

/-- Multiplication by `p` is injective on every subalgebra of `A[1/p]`. -/
theorem Subalgebra.isSMulRegular_natCast_localizationAway (p : ℕ) {A : Type*} [CommSemiring A]
    (S : Subalgebra A (Localization.Away (p : A))) : IsSMulRegular S (p : S) :=
  Subalgebra.isSMulRegular_of_coe <| IsUnit.isSMulRegular _ <| by
    rw [← Subalgebra.val_apply, map_natCast]
    simpa only [map_natCast] using
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : A)) (p : A)

namespace TauCeti.Localization

variable {A : Type*} [CommSemiring A] {S : Type*} [CommSemiring S] [Algebra A S]
  (t s : A) [IsLocalization.Away s S]

/-- The element `t/s` in a localisation `S` of `A` away from `s` — numerator first, the element
being inverted second. The name follows Mathlib's `LocalizedModule.divBy`, division by the
distinguished element. -/
noncomputable def divBy : S :=
  IsLocalization.mk' S t (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s)

/-- `t/s` is the fraction `mk' t s`. The body of `divBy` is not exported, so this is how a
consumer reaches Mathlib's `IsLocalization` API for it. -/
theorem divBy_def :
    divBy t s = IsLocalization.mk' S t (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s) :=
  (rfl)

/-- `1/s` is Mathlib's `IsLocalization.Away.invSelf`, so its simp set applies to `divBy 1 s`. -/
@[simp]
theorem divBy_one : divBy 1 s = (IsLocalization.Away.invSelf s : S) := (rfl)

/-- **Scaling `1/s` by `t` gives `t/s`.** Stated with `IsLocalization.Away.invSelf` rather than
`divBy 1 s` on the left, because `divBy_one` makes `invSelf` the simp-normal form of `1/s`; the
two together normalise a product of a unit fraction and a scalar to a single `divBy`. -/
@[simp]
theorem invSelf_mul_algebraMap :
    (IsLocalization.Away.invSelf s : S) * algebraMap A S t = divBy t s := by
  rw [← divBy_one, divBy_def, divBy_def,
    IsLocalization.mk'_eq_mul_mk'_one t (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s)]
  exact mul_comm _ _

/-- **Clearing the denominator**: `s · (t/s) = t`. -/
@[simp]
theorem algebraMap_mul_divBy :
    algebraMap A S s * divBy t s = algebraMap A S t := by
  rw [divBy_def]
  exact IsLocalization.mk'_spec' S t (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s)

/-- **Clearing the denominator inside the numerator**: `(s · t)/s = t`. -/
@[simp]
theorem divBy_mul_cancel_left : divBy (s * t) s = algebraMap A S t := by
  rw [divBy_def]
  exact IsLocalization.mk'_mul_cancel_left t (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s)

/-- The same on the other side: `(t · s)/s = t`. -/
@[simp]
theorem divBy_mul_cancel_right : divBy (t * s) s = algebraMap A S t := by
  rw [divBy_def]
  exact IsLocalization.mk'_mul_cancel_right t (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s)

/-- **Clearing the denominator on the right**: `(t/s) · s = t`. The mirror of
`algebraMap_mul_divBy`; `S` is only a `CommSemiring`, `mul_comm` is not `simp`, and Mathlib's
`IsLocalization.Away.mul_invSelf` fixes the other order, so without this the reversed goal is
left open. -/
@[simp]
theorem divBy_mul_algebraMap :
    divBy t s * algebraMap A S s = algebraMap A S t := by
  rw [divBy_def]
  exact IsLocalization.mk'_spec S t (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s)

/-- **Scaling numerator and denominator by the same element leaves the fraction alone**:
`(u · t)/(u · s) = t/s`, whenever `S` is also a localisation away from `u · s`.

That extra instance is what the hypothesis really is: for a unit `u` it comes for free, since
`u * s` and `s` are then associated and `IsLocalization.Away.of_associated` transports the
localisation. Rescaling a denominator *alone* need not preserve the fraction; rescaling numerator
and denominator together always does, which is what a construction indexed by a presentation
needs. -/
@[simp]
theorem divBy_mul_mul_left {u : A} [IsLocalization.Away (u * s) S] :
    (divBy (u * t) (u * s) : S) = divBy t s := by
  rw [divBy_def (u * t) (u * s)]
  refine (IsLocalization.eq_mk'_iff_mul_eq.mpr ?_).symm
  rw [map_mul, ← mul_assoc, mul_right_comm, divBy_mul_algebraMap, ← map_mul, mul_comm t u]

/-- The same on the other side: `(t · u)/(s · u) = t/s`. -/
@[simp]
theorem divBy_mul_mul_right {u : A} [IsLocalization.Away (s * u) S] :
    (divBy (t * u) (s * u) : S) = divBy t s := by
  rw [divBy_def (t * u) (s * u)]
  refine (IsLocalization.eq_mk'_iff_mul_eq.mpr ?_).symm
  rw [map_mul, ← mul_assoc, divBy_mul_algebraMap, ← map_mul]

/-- The mirror of `invSelf_mul_algebraMap`, for the same reason. -/
@[simp]
theorem algebraMap_mul_invSelf :
    algebraMap A S t * (IsLocalization.Away.invSelf s : S) = divBy t s := by
  rw [mul_comm]; exact invSelf_mul_algebraMap t s

/-! ### The numerator

`divBy` is additive and `A`-linear in its numerator. The body is not exported, so without these
a consumer computing with `t/s` — products of the generators of a localisation subring are
exactly such fractions — has to `rw [divBy_def]` down to `IsLocalization.mk'`. Each is read off
`invSelf_mul_algebraMap`, which turns the fraction into a product with a fixed left factor. -/

/-- `0/s = 0`. -/
@[simp]
theorem divBy_zero : (divBy 0 s : S) = 0 := by
  simp only [← invSelf_mul_algebraMap, map_zero, mul_zero]

/-- `t/s` is additive in the numerator. -/
@[simp]
theorem divBy_add (u : A) : divBy (t + u) s = (divBy t s : S) + divBy u s := by
  simp only [← invSelf_mul_algebraMap, map_add, mul_add]

/-- `t/s` is `A`-linear in the numerator. -/
theorem divBy_mul (a : A) :
    divBy (a * t) s = algebraMap A S a * divBy t s := by
  simp only [← invSelf_mul_algebraMap, map_mul]
  ring

/-- `s/s = 1`. Without this the simp set turns `invSelf s * algebraMap A S s` into `divBy s s`
and stops, where before `invSelf_mul_algebraMap` it could reach `1` through Mathlib's
`IsLocalization.Away.mul_invSelf`. -/
@[simp]
theorem divBy_self : (divBy s s : S) = 1 := by
  rw [divBy_def]
  exact IsLocalization.mk'_self S (Submonoid.mem_powers s)

/-- **A fraction over a power of `s` is a power of `1/s` times the numerator**:
`t/sⁿ = (1/s)ⁿ · t`. -/
theorem mk'_pow_eq_invSelf_pow_mul (n : ℕ) :
    IsLocalization.mk' S t (⟨s ^ n, n, rfl⟩ : Submonoid.powers s) =
      (IsLocalization.Away.invSelf s : S) ^ n * algebraMap A S t := by
  rw [IsLocalization.mk'_eq_iff_eq_mul, mul_right_comm, map_pow, ← mul_pow,
    mul_comm (IsLocalization.Away.invSelf s), IsLocalization.Away.mul_invSelf, one_pow, one_mul]

/-! ### A factored denominator

When `s` factors as `u * r`, a fraction over `s` can be split so that each half carries one factor,
and a fraction over `u` alone can be rewritten over `s`. These are the identities that let a
presentation be replaced by one with a larger denominator. -/

/-- **Splitting a fraction over a factored denominator.** If `s = u * r` then `(a · b)/s` factors as
`(a · r)/s · (b · u)/s`: each half keeps one factor of the denominator, so `a/u` and `b/r` are
recovered as fractions over `s` itself.

Both sides agree after multiplying by `s`, which is a unit. This is what turns a product of
denominators into a product of two fractions over the *common* denominator, so that each can be
recognised separately. -/
theorem divBy_mul_divBy_of_eq_mul {u r : A} (h : s = u * r) (a b : A) :
    divBy (a * b) s = (divBy (a * r) s : S) * divBy (b * u) s := by
  rw [divBy_def, divBy_def, divBy_def, ← IsLocalization.mk'_mul,
    show (a * r) * (b * u) = (a * b) * s by rw [h]; ring]
  exact (IsLocalization.mk'_cancel (S := S) (a * b)
    ⟨s, Submonoid.mem_powers s⟩ ⟨s, Submonoid.mem_powers s⟩).symm

/-! ### Maps out of the localisation

A ring homomorphism out of `S` is determined by its restriction along `algebraMap A S`, and what
it does to a distinguished fraction is forced: `t/s` goes to the ratio of the images. Nothing is
asked of the target, and nothing of the homomorphism beyond its restriction — that restriction
already makes the image of the denominator a unit — so this covers every map out of `S` at once
rather than the particular ones `IsLocalization.Away.lift` and `IsLocalization.Away.map` build
below. -/

/-- **A homomorphism out of the localisation makes the denominator a unit.** If `ψ : S →+* B`
restricts along `algebraMap A S` to `φ`, then `φ s` is a unit: it is the image under `ψ` of
`algebraMap A S s`, which `S` inverts. -/
theorem isUnit_of_comp_algebraMap {B : Type*} [Semiring B] {φ : A →+* B} {ψ : S →+* B}
    (hψ : ∀ a : A, ψ (algebraMap A S a) = φ a) : IsUnit (φ s) :=
  hψ s ▸ (IsLocalization.Away.algebraMap_isUnit (S := S) s).map ψ

/-- **A homomorphism out of the localisation sends `t/s` to `φ t / φ s`.** If `ψ : S →+* B`
restricts along `algebraMap A S` to `φ`, then `ψ (t/s) = φ t * (φ s)⁻¹`, the inverse taken at the
unit `isUnit_of_comp_algebraMap` supplies.

Nothing is asked of `ψ` beyond the factoring hypothesis, so the statement holds for every
homomorphism out of `S` restricting to `φ`, and it records the value they are all forced to take
on a distinguished fraction. -/
theorem map_divBy_eq_mul_inv {B : Type*} [Semiring B] {φ : A →+* B} {ψ : S →+* B}
    (hψ : ∀ a : A, ψ (algebraMap A S a) = φ a) :
    ψ (divBy t s : S) = φ t * ↑(isUnit_of_comp_algebraMap s hψ).unit⁻¹ := by
  rw [Units.eq_mul_inv_iff_mul_eq, IsUnit.unit_spec, ← hψ, ← hψ, ← map_mul, divBy_mul_algebraMap]

/-! ### Passing to a localisation at a multiple

A localisation away from `u` maps to a localisation away from any multiple `w = u * r`, by
`IsLocalization.Away.lift` at the unit `IsLocalization.Away.isUnit_of_dvd` supplies. The one thing
a consumer needs to know about that map is what it does to fractions, and the answer is that it
rescales numerator and denominator by the cofactor. -/

/-- **The comparison map rescales fractions by the cofactor**: if `w = u * r` then the map
`Aᵤ → A_w` induced by `IsLocalization.Away.lift` sends `a/u` to `(a · r)/w`.

Both sides become `a` after multiplying by `u`, which is a unit in `A_w`, so they agree. This is
what lets a fraction over the coarser denominator be recognised as a *distinguished* fraction of
the finer presentation. -/
theorem awayLift_divBy {V W : Type*} [CommSemiring V] [CommSemiring W] [Algebra A V] [Algebra A W]
    (u r w : A) (hw : w = u * r) [IsLocalization.Away u V] [IsLocalization.Away w W]
    (hu : IsUnit (algebraMap A W u)) (a : A) :
    IsLocalization.Away.lift u hu (divBy a u : V) = (divBy (a * r) w : W) := by
  rw [divBy_def, IsLocalization.Away.lift, IsLocalization.lift_mk'_spec, ← divBy_mul,
    show u * (a * r) = a * w by rw [hw]; ring, divBy_mul_cancel_right]

/-! ### Changing the base ring

A ring homomorphism `f : A →+* B` carries a localisation away from `u` to one away from `f u`, by
`IsLocalization.Away.map`. As above, the one thing a consumer needs to know about that map is what
it does to fractions, and the answer is that it pushes numerator and denominator along `f`. -/

/-- **The induced map pushes a fraction along the homomorphism**: the map `A_u → B_{f(u)}` that
`IsLocalization.Away.map` builds from `f : A →+* B` sends `a/u` to `f(a)/f(u)`.

Both sides are the fraction `IsLocalization.mk'` of the images, so nothing is rescaled. This is the
companion of `awayLift_divBy` for a moving base ring: there the base ring is fixed and the
denominator is replaced by a multiple, here the denominator is carried along and the base ring
changes. -/
@[simp]
theorem _root_.RingHom.awayMap_divBy {B : Type*} [CommSemiring B]
    {V W : Type*} [CommSemiring V] [CommSemiring W]
    [Algebra A V] [Algebra B W] (f : A →+* B) (u : A) [IsLocalization.Away u V]
    [IsLocalization.Away (f u) W] (a : A) :
    IsLocalization.Away.map V W f u (divBy a u : V) = (divBy (f a) (f u) : W) :=
  IsLocalization.map_mk' _ _ _

/-! ### The fractions generate

A localisation away from `s` is generated over `A` by `1/s` alone; and as soon as the numerators
together with `s` generate the unit ideal, already by the fractions `t/s` themselves. Including `s`
among the generators is what makes the second statement usable: its own fraction `s/s` is `1`, so
the term it contributes after dividing through is a constant, not a further fraction. Nothing
topological enters —
this is the algebraic half of the statement that a rational localisation is a quotient of a
polynomial ring, one variable per numerator.

Neither statement is phrased as a surjectivity of `MvPolynomial.aeval`, although that is what
each of them says: Mathlib's `Algebra.adjoin_range_eq_range_aeval` rewrites one into the other,
and stating it here would cost the file an `MvPolynomial` import to say what a consumer can
already say in a line. -/

/-- **A localisation away from `s` is generated over `A` by `1/s`.** Every element is `a/sⁿ`,
which is `a · (1/s)ⁿ`. -/
theorem adjoin_invSelf_eq_top :
    Algebra.adjoin A {(IsLocalization.Away.invSelf s : S)} = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨⟨a, m⟩, hx⟩ := IsLocalization.surj (Submonoid.powers s) x
  obtain ⟨n, hn⟩ := m.property
  have hx' : x = algebraMap A S a * (IsLocalization.Away.invSelf s : S) ^ n := by
    rw [← hx, ← hn, map_pow, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow,
      mul_one]
  rw [hx']
  refine mul_mem (Subalgebra.algebraMap_mem _ a) (pow_mem ?_ n)
  exact Algebra.subset_adjoin rfl

/-- **Numerators generating the unit ideal together with `s` make their fractions generate the
localisation.** If `T ∪ {s}` spans `A` as an ideal then `S` is already `A[t/s : t ∈ T]` — no
separate `1/s` is needed.

Including `s` among the generators costs nothing and is what the intended application supplies:
writing `1 = c · s + ∑ cₜ · t` and dividing by `s` exhibits `1/s` as `c + ∑ cₜ · (t/s)`, after
which `adjoin_invSelf_eq_top` finishes. The `c · s` term contributes the coefficient `c`, which
lies in `A` and so is already in the subalgebra; that is why `s` may be one of the generators
without being one of the numerators. The hypothesis cannot be dropped: over
`A = ℤ` with `s = p` and `T = ∅` the fractions generate only `ℤ`, not `ℤ[1/p]`.

The hypothesis is exactly what Wedhorn's rational subsets supply: there `T · A` is required to be
*open*, and an open ideal of a Tate ring is `⊤` by
`TauCeti.Huber.IsTateRing.eq_top_of_isOpen`. -/
theorem adjoin_divBy_eq_top {T : Set A} (hT : Ideal.span (insert s T) = ⊤) :
    Algebra.adjoin A (Set.range fun t : T ↦ (divBy (t : A) s : S)) = ⊤ := by
  set E := Algebra.adjoin A (Set.range fun t : T ↦ (divBy (t : A) s : S))
  have key : ∀ a ∈ Ideal.span (insert s T),
      algebraMap A S a * (IsLocalization.Away.invSelf s : S) ∈ E := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem y hy =>
        rcases hy with rfl | hy
        · simp [IsLocalization.Away.mul_invSelf]
        · exact algebraMap_mul_invSelf (S := S) y s ▸ Algebra.subset_adjoin ⟨⟨y, hy⟩, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, add_mul]; exact add_mem hy hz
    | smul c y _ hy =>
        rw [smul_eq_mul, map_mul, mul_assoc]
        exact mul_mem (Subalgebra.algebraMap_mem _ _) hy
  rw [eq_top_iff, ← adjoin_invSelf_eq_top s (S := S), Algebra.adjoin_le_iff,
    Set.singleton_subset_iff]
  simpa using key 1 ((Ideal.eq_top_iff_one _).mp hT)

/-! ### The trivial denominator

A ring is its own localisation away from `1`, and there the fraction `t/1` is `t`. This is the
degenerate presentation `(T, 1)`, which the adic structure presheaf uses to present the whole
adic spectrum. -/

/-- **A ring is its own localisation away from `1`**: `1` is already a unit and the identity is
bijective. -/
instance isLocalizationAwayOne (R : Type*) [CommSemiring R] : IsLocalization.Away (1 : R) R :=
  IsLocalization.away_of_isUnit_of_bijective _ isUnit_one (Equiv.refl _).bijective

end TauCeti.Localization

namespace TauCeti.Localization

/-! ### Adjoining fractions along a change of base ring

The map `A_s → B_{f(s)}` induced by `f : A →+* B` pushes the subring `R[T/s]` generated by the
fractions over a subring `R` of `A`, and its integral closure, along `f`. -/

variable {A B : Type*} [CommRing A] [CommRing B] {S S' : Type*} [CommRing S] [CommRing S']
  [Algebra A S] [Algebra B S'] (T : Set A) (s : A) [IsLocalization.Away s S] (f : A →+* B)
  (T' : Set B) [IsLocalization.Away (f s) S'] {R : Subring A} {R' : Subring B}

/-- **The induced map carries `R[T/s]` into `R'[T'/f(s)]`** as soon as `f` carries the
coefficients `R` into `R'` and the numerators `T` into `T'`: it sends each generator `t/s` to
`f(t)/f(s)` (`RingHom.awayMap_divBy`). -/
theorem map_adjoin_divBy_le (hT : ∀ t ∈ T, f t ∈ T') (hR : ∀ a ∈ R, f a ∈ R') :
    (Algebra.adjoin R (Set.range fun t : T ↦ (divBy (t : A) s : S))).toSubring.map
        (IsLocalization.Away.map S S' f s) ≤
      (Algebra.adjoin R' (Set.range fun t : T' ↦ (divBy (t : B) (f s) : S'))).toSubring := by
  rw [Subring.map_le_iff_le_comap, Algebra.adjoin_eq_ring_closure, Subring.closure_le]
  rintro _ (⟨a, rfl⟩ | ⟨t, rfl⟩)
  · rw [SetLike.mem_coe, Subring.mem_comap, IsScalarTower.algebraMap_apply R A S,
      Algebra.algebraMap_ofSubsemiring_apply, IsLocalization.Away.map, IsLocalization.map_eq]
    exact Subalgebra.algebraMap_mem _ (⟨_, hR a a.property⟩ : R')
  · rw [SetLike.mem_coe, Subring.mem_comap, RingHom.awayMap_divBy]
    exact Algebra.subset_adjoin ⟨⟨_, hT t t.property⟩, rfl⟩

/-- **The induced map carries the integral closure of `R[T/s]` into that of `R'[T'/f(s)]`**, the
integral closures taken in the localisations, under the hypotheses of `map_adjoin_divBy_le`. -/
theorem map_integralClosure_adjoin_divBy_le (hT : ∀ t ∈ T, f t ∈ T')
    (hR : ∀ a ∈ R, f a ∈ R') :
    (integralClosure ↥(Algebra.adjoin R (Set.range fun t : T ↦ (divBy (t : A) s : S)))
        S).toSubring.map (IsLocalization.Away.map S S' f s) ≤
      (integralClosure ↥(Algebra.adjoin R' (Set.range fun t : T' ↦
        (divBy (t : B) (f s) : S'))) S').toSubring := by
  rintro _ ⟨x, hx, rfl⟩
  have hle := map_adjoin_divBy_le (S := S) (S' := S') T s f T' hT hR
  let φ := (IsLocalization.Away.map S S' f s).restrict
    (Algebra.adjoin R (Set.range fun t : T ↦ (divBy (t : A) s : S)))
    (Algebra.adjoin R' (Set.range fun t : T' ↦ (divBy (t : B) (f s) : S')))
    fun y hy ↦ hle ⟨y, hy, rfl⟩
  exact IsIntegral.map_of_comp_eq φ _ (by ext; rfl) hx

end TauCeti.Localization

namespace IsLocalization.Away

/-- Inverting `x` is also a localization away from `g` if each of `g` and `x` divides some power
of the other. -/
theorem of_dvd_pow_of_dvd_pow {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {x g : R} {m n : ℕ} [IsLocalization.Away x A] (hxg : g ∣ x ^ m) (hgx : x ∣ g ^ n) :
    IsLocalization.Away g A := by
  have hgA : IsUnit (algebraMap R A g) :=
    (IsLocalization.Away.algebraMap_isUnit_iff (S := A) x).mpr ⟨m, hxg⟩
  let B := Localization.Away g
  have hxB : IsUnit (algebraMap R B x) :=
    (IsLocalization.Away.algebraMap_isUnit_iff (S := B) g).mpr ⟨n, hgx⟩
  -- Inverting `x`, `g`, or both gives the same localization.
  let M := Submonoid.powers x ⊔ Submonoid.powers g
  have hMA : M ≤ (IsUnit.submonoid A).comap (algebraMap R A) :=
    sup_le (Submonoid.powers_le.mpr (IsLocalization.Away.algebraMap_isUnit x))
      (Submonoid.powers_le.mpr hgA)
  have hMB : M ≤ (IsUnit.submonoid B).comap (algebraMap R B) :=
    sup_le (Submonoid.powers_le.mpr hxB)
      (Submonoid.powers_le.mpr (IsLocalization.Away.algebraMap_isUnit g))
  have : IsLocalization M A := IsLocalization.of_le (Submonoid.powers x) M le_sup_left hMA
  have : IsLocalization M B := IsLocalization.of_le (Submonoid.powers g) M le_sup_right hMB
  exact (IsLocalization.isLocalization_iff_of_isLocalization M (Submonoid.powers g) B).mp
    inferInstance

/-- If `s ^ 2` divides `s`, the map from `A` to its localization away from `s` is surjective. -/
theorem algebraMap_surjective_of_sq_dvd {A S : Type*} [CommSemiring A]
    [CommSemiring S] [Algebra A S] {s : A} [IsLocalization.Away s S] (h : s ^ 2 ∣ s) :
    Function.Surjective (algebraMap A S) := by
  obtain ⟨t, ht⟩ := h
  -- The localization is also the one away from `s * t`, which is idempotent.
  have he : s = s * t * s := ht.trans (by ring)
  have : IsLocalization.Away (s * t) S :=
    .of_dvd_pow_of_dvd_pow (x := s) (m := 1) (n := 1) ⟨s, by rwa [pow_one]⟩ ⟨t, pow_one _⟩
  refine algebraMap_surjective_of_isIdempotentElem (s * t) ?_
  rw [IsIdempotentElem, ← mul_assoc, ← he]

/-- If the induced map on arbitrary away-localizations is bijective, its inverse sends
`b` to `a/t` whenever `f a = f t * b`. This computes the inverse of the actual localized map,
without choosing concrete localization carriers or a section of `f`. -/
theorem map_symm_algebraMap {R S Rₜ Sₜ : Type*}
    [CommSemiring R] [CommSemiring S] [CommSemiring Rₜ] [CommSemiring Sₜ]
    [Algebra R Rₜ] [Algebra S Sₜ] (f : R →+* S) (t : R)
    [IsLocalization.Away t Rₜ] [IsLocalization.Away (f t) Sₜ]
    (hf : Function.Bijective (IsLocalization.Away.map Rₜ Sₜ f t))
    {a : R} {b : S} (hab : f a = f t * b) :
    (RingEquiv.ofBijective (IsLocalization.Away.map Rₜ Sₜ f t) hf).symm
      (algebraMap S Sₜ b) = IsLocalization.mk' Rₜ a ⟨t, Submonoid.mem_powers t⟩ := by
  apply (RingEquiv.symm_apply_eq _).mpr
  rw [RingEquiv.ofBijective_apply, IsLocalization.Away.map, IsLocalization.map_mk', hab]
  exact (IsLocalization.mk'_mul_cancel_left b ⟨f t, Submonoid.mem_powers (f t)⟩).symm

/-- The localization map away from `x` is injective if and only if `x` is regular. -/
theorem injective_iff_isRegular {A S : Type*} [CommSemiring A] [CommSemiring S] [Algebra A S]
    (x : A) [IsLocalization.Away x S] :
    Function.Injective (algebraMap A S) ↔ IsRegular x := by
  rw [IsLocalization.injective_iff_isRegular (Submonoid.powers x)]
  exact ⟨fun h ↦ h ⟨x, Submonoid.mem_powers x⟩, fun hx ⟨_, k, hk⟩ ↦ hk ▸ hx.pow k⟩

/-- A commutative semiring `A` acts faithfully on its localization `S` away from `x`, that is,
embeds in it, if and only if `x` is regular. -/
theorem faithfulSMul_iff_isRegular {A : Type*} [CommSemiring A] (x : A) (S : Type*)
    [CommSemiring S] [Algebra A S] [IsLocalization.Away x S] : FaithfulSMul A S ↔ IsRegular x :=
  (faithfulSMul_iff_algebraMap_injective A S).trans (injective_iff_isRegular x)

/-- If a commutative semiring `A` embeds in its localization `S` away from `x`, then multiplication
by `x` is injective on `A`. -/
theorem isSMulRegular_of_faithfulSMul {A : Type*} [CommSemiring A] (x : A) (S : Type*)
    [CommSemiring S] [Algebra A S] [IsLocalization.Away x S] [FaithfulSMul A S] :
    IsSMulRegular A x :=
  ((faithfulSMul_iff_isRegular x S).mp inferInstance).left

/-- **Clearing `(1/x)ⁿ`.** In a localization away from `x`, `f = g · (1/x)ⁿ` exactly when
`f · xⁿ = g`. -/
theorem eq_mul_invSelf_pow_iff {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {x : R} [IsLocalization.Away x S] {f g : S} {n : ℕ} :
    f = g * invSelf x ^ n ↔ f * algebraMap R S x ^ n = g := by
  constructor <;> rintro rfl
  · rw [mul_assoc, ← mul_pow, mul_comm (invSelf x), mul_invSelf, one_pow, mul_one]
  · rw [mul_assoc, ← mul_pow, mul_invSelf, one_pow, mul_one]

/-- Every element of a localization away from `x` is of the form `a · (1/x)ⁿ` for all large `n`. So
finitely many elements have a common exponent `n`. -/
theorem exists_forall_ge_eq_mul_invSelf_pow {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (x : R) [IsLocalization.Away x S] (z : S) :
    ∃ N, ∀ n ≥ N, ∃ a, z = algebraMap R S a * invSelf x ^ n := by
  obtain ⟨N, a, h⟩ := surj x z
  refine ⟨N, fun n hn ↦ ⟨a * x ^ (n - N), eq_mul_invSelf_pow_iff.2 ?_⟩⟩
  rw [map_mul, map_pow, ← h, mul_assoc, ← pow_add, Nat.add_sub_cancel' hn]

/-- If `R` embeds in its localization away from `x`, then `a · (1/x)ⁿ` comes from `R` exactly when
`xⁿ` divides `a`. -/
theorem algebraMap_mul_invSelf_pow_mem_range_iff {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [FaithfulSMul R S] {x : R} [IsLocalization.Away x S] {a : R} {n : ℕ} :
    algebraMap R S a * invSelf x ^ n ∈ Set.range (algebraMap R S) ↔ x ^ n ∣ a := by
  simp only [Set.mem_range, eq_mul_invSelf_pow_iff, ← map_pow, ← map_mul,
    (FaithfulSMul.algebraMap_injective R S).eq_iff, dvd_iff_exists_eq_mul_left, eq_comm]

/-- A ring homomorphism out of a localization away from `x` takes values in a subsemiring as soon
as that subsemiring contains the images of the original ring and of `1/x`. -/
theorem map_mem_subsemiring {R S P : Type*} [CommSemiring R] [CommSemiring S] [NonAssocSemiring P]
    [Algebra R S] (x : R) [IsLocalization.Away x S] (g : S →+* P) (T : Subsemiring P)
    (hT : ∀ a, g (algebraMap R S a) ∈ T) (hinv : g (invSelf x) ∈ T) (z : S) : g z ∈ T := by
  obtain ⟨n, a, ha⟩ := surj x z
  rw [← Subsemiring.mem_comap, eq_mul_invSelf_pow_iff.mpr ha]
  exact mul_mem (Subsemiring.mem_comap.mpr (hT a)) (pow_mem (Subsemiring.mem_comap.mpr hinv) n)

/-- Every element of a localization away from `x` is a fraction `a / x ^ m`. -/
theorem exists_mk'_pow_eq {A S : Type*} [CommSemiring A] [CommSemiring S] [Algebra A S]
    (x : A) [IsLocalization.Away x S] (z : S) :
    ∃ (a : A) (m : ℕ), mk' S a (Submonoid.pow x m) = z := by
  obtain ⟨a, ⟨_, m, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers x) z
  exact ⟨a, m, rfl⟩

/-- If every power of `x` divides `r`, then every multiple of `r` in a localization away from `x`
lies in the image of the original ring. -/
theorem isInteger_algebraMap_mul_of_forall_pow_dvd {A S : Type*} [CommSemiring A] [CommSemiring S]
    [Algebra A S] {x r : A} [IsLocalization.Away x S] (hr : ∀ n, x ^ n ∣ r) (c : S) :
    IsInteger A (algebraMap A S r * c) := by
  obtain ⟨n, a, ha⟩ := surj x c
  obtain ⟨s, rfl⟩ := hr n
  exact ⟨s * a, by rw [map_mul, ← ha, map_mul, map_pow]; ring⟩

section Map

variable {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B) (t : A)
variable (S Q : Type*) [CommSemiring S] [CommSemiring Q] [Algebra A S] [Algebra B Q]
  [IsLocalization.Away t S] [IsLocalization.Away (f t) Q]

/-- The map `A_t → B_{f t}` sends `[a]` to `[f a]`. -/
@[simp]
theorem map_eq (a : A) : map S Q f t (algebraMap A S a) = algebraMap B Q (f a) :=
  IsLocalization.map_eq _ _

/-- The map `A_t → B_{f t}` sends the fraction `a / s` to `f a / f s`. -/
theorem map_mk' (a : A) (s : Submonoid.powers t) :
    map S Q f t (mk' S a s) =
      mk' Q (f a) ⟨f s, Submonoid.map_powers f t ▸ Submonoid.mem_map_of_mem f s.property⟩ :=
  IsLocalization.map_mk' _ _ _

/-- `IsLocalization.Away.map` agrees with `IsLocalization.map` along `Submonoid.le_comap_map`. -/
theorem map_eq_map (z : S) :
    map S Q f t z = IsLocalization.map Q f ((Submonoid.powers t).le_comap_map (f := f)) z :=
  RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers t) (RingHom.ext fun a ↦ by
    simp only [RingHom.comp_apply, map_eq, IsLocalization.map_eq])) z

end Map

/-- A localization of `B` away from `n : ℕ` is one away from the image in `B` of `n : A`. -/
instance _root_.IsLocalization.isLocalizationAway_algebraMap_natCast {A B S : Type*}
    [CommSemiring A] [CommSemiring B] [Algebra A B] [CommSemiring S] [Algebra B S] (n : ℕ)
    [IsLocalization.Away (n : B) S] : IsLocalization.Away (algebraMap A B n) S := by
  rwa [map_natCast]

variable {A B : Type*} [CommSemiring A] [CommRing B] [Algebra A B]

/-- The image of `a` is a nonzerodivisor in the localization away from `r` if and only if every
element killed by `a` is killed by a power of `r`. -/
theorem isSMulRegular_algebraMap_iff {r a : A} [IsLocalization.Away r B] :
    IsSMulRegular B (algebraMap A B a) ↔ ∀ b, a * b = 0 → ∃ n : ℕ, r ^ n * b = 0 := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  refine ⟨fun h b hb ↦ ?_, fun h y hy ↦ ?_⟩
  · obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers r) B b).mp
      (h _ (by rw [smul_eq_mul, ← map_mul, hb, map_zero]))
    exact ⟨n, hn⟩
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers r) y
  rw [smul_eq_mul, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_zero_iff] at hy
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := hy
  obtain ⟨m, hm⟩ := h (r ^ n * c) (by rw [mul_left_comm]; exact hn)
  rw [IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨r ^ (m + n), m + n, rfl⟩, ?_⟩
  simpa only [pow_add, mul_assoc] using hm

section LiftNoncomm

variable {R S K : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  (x : R) [IsLocalization.Away x S] [Semiring K]

/-- Lift a ring homomorphism `g : R →+* K` (into a possibly non-commutative semiring `K`) along
`IsLocalization.Away x S` when `g x` is a unit, via `OreLocalization.universalHom` on
`Submonoid.powers x` transported along `IsLocalization.algEquiv`. -/
noncomputable def liftNoncomm (g : R →+* K) (hg : IsUnit (g x)) : S →+* K :=
  (OreLocalization.universalHom g
    (IsUnit.liftRight (g.toMonoidHom.domRestrict (Submonoid.powers x))
      fun ⟨_, n, hn⟩ ↦ by subst hn; simpa using hg.pow n)
    (fun _ ↦ rfl)).comp
    (IsLocalization.algEquiv (Submonoid.powers x) S
      (Localization (Submonoid.powers x))).toRingHom

/-- The lifted ring homomorphism `liftNoncomm x g hg` restricts to `g` along `algebraMap R S`. -/
@[simp]
theorem liftNoncomm_eq (g : R →+* K) (hg : IsUnit (g x)) (a : R) :
    liftNoncomm x g hg (algebraMap R S a) = g a := by
  rw [liftNoncomm, RingHom.comp_apply, RingEquiv.coe_toRingHom,
    AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes]
  exact OreLocalization.universalHom_commutes g _ _

/-- Bundled form of `liftNoncomm_eq`: `(liftNoncomm x g hg).comp (algebraMap R S) = g`. -/
@[simp]
theorem liftNoncomm_comp (g : R →+* K) (hg : IsUnit (g x)) :
    (liftNoncomm (S := S) x g hg).comp (algebraMap R S) = g :=
  RingHom.ext fun a ↦ liftNoncomm_eq (S := S) x g hg a

/-- Evaluating `liftNoncomm x g hg` on a fraction `a / x ^ n` gives `g a * (g x)⁻¹ ^ n`. -/
@[simp]
theorem liftNoncomm_mk'_pow (g : R →+* K) (hg : IsUnit (g x)) (a : R) (n : ℕ) :
    liftNoncomm x g hg (IsLocalization.mk' S a (⟨x ^ n, n, rfl⟩ : Submonoid.powers x)) =
      g a * (↑hg.unit⁻¹ : K) ^ n := by
  have hmul :
      IsLocalization.mk' S a (⟨x ^ n, n, rfl⟩ : Submonoid.powers x) * algebraMap R S (x ^ n) =
        algebraMap R S a :=
    IsLocalization.mk'_spec S a (⟨x ^ n, n, rfl⟩ : Submonoid.powers x)
  have hmap := congr_arg (liftNoncomm x g hg) hmul
  rw [map_mul, liftNoncomm_eq, liftNoncomm_eq, map_pow] at hmap
  rw [← Units.val_pow_eq_pow_val, inv_pow]
  refine (Units.eq_mul_inv_iff_mul_eq (hg.unit ^ n)).2 ?_
  simpa only [Units.val_pow_eq_pow_val, hg.unit_spec] using hmap

/-- Evaluating `liftNoncomm x g hg` on the distinguished fraction `a / x` gives `g a * (g x)⁻¹`. -/
@[simp]
theorem liftNoncomm_divBy (g : R →+* K) (hg : IsUnit (g x)) (a : R) :
    liftNoncomm x g hg (TauCeti.Localization.divBy a x : S) = g a * ↑hg.unit⁻¹ := by
  rw [TauCeti.Localization.divBy_def]
  have h1 : (⟨x, Submonoid.mem_powers x⟩ : Submonoid.powers x) = ⟨x ^ 1, 1, rfl⟩ :=
    Subtype.ext (pow_one x).symm
  rw [h1, liftNoncomm_mk'_pow, pow_one]

/-- Uniqueness of the non-commutative localization lift: any ring homomorphism `S →+* K` agreeing
with `g` on `algebraMap R S` equals `liftNoncomm x g hg`. -/
theorem liftNoncomm_unique (g : R →+* K) (hg : IsUnit (g x)) {j : S →+* K}
    (hj : ∀ a, j (algebraMap R S a) = g a) : liftNoncomm x g hg = j :=
  IsLocalization.ringHom_ext (Submonoid.powers x) <| by
    ext a
    simp [hj]

end LiftNoncomm

section AlgHom

variable {k R S K : Type*} [CommSemiring k] [CommSemiring R] [Algebra k R] [CommSemiring S]
  [Algebra k S] [Algebra R S] [IsScalarTower k R S] (x : R) [IsLocalization.Away x S]
  [Semiring K] [Algebra k K]

/-- **The universal property of a localization away from `x`, for algebra maps.** If `S` is a
localization of `R` away from `x`, then the algebra maps out of `S` are the algebra maps out of `R`
that send `x` to a unit. The target need not be commutative. -/
noncomputable def algHomEquiv : (S →ₐ[k] K) ≃ {φ : R →ₐ[k] K // IsUnit (φ x)} where
  toFun g := ⟨g.comp (IsScalarTower.toAlgHom k R S), by
    simpa using (algebraMap_isUnit (S := S) x).map g⟩
  -- `IsLocalization.Away.liftAlgHom` asks for a commutative target.
  invFun φ :=
    { liftNoncomm x (φ.val : R →+* K) (by simpa using φ.property) with
      commutes' r := by simp [IsScalarTower.algebraMap_apply k R S] }
  left_inv g := AlgHom.toRingHom_injective <|
    IsLocalization.ringHom_ext (Submonoid.powers x) <| RingHom.ext fun a ↦ by simp
  right_inv φ := Subtype.ext <| AlgHom.ext fun a ↦ by simp

variable {x}

/-- `IsLocalization.Away.algHomEquiv` restricts an algebra map to `R`. -/
@[simp]
theorem coe_algHomEquiv_apply (g : S →ₐ[k] K) (a : R) :
    (algHomEquiv x g).val a = g (algebraMap R S a) :=
  (rfl)

/-- The algebra map out of `S` attached to `φ` restricts to `φ` on `R`. -/
@[simp]
theorem algHomEquiv_symm_apply_algebraMap (φ : {φ : R →ₐ[k] K // IsUnit (φ x)}) (a : R) :
    (algHomEquiv (S := S) x).symm φ (algebraMap R S a) = φ.val a := by
  rw [← coe_algHomEquiv_apply (x := x), Equiv.apply_symm_apply]

variable (x) in
/-- Let `S` be the localization of a `k`-algebra `R` away from `x`, let `ε : S →ₐ[k] k` be a map of
`k`-algebras and `φ : R →*₀ L` a homomorphism to a monoid with zero, such as a ring homomorphism to
a semiring, with `φ x` nilpotent. Then `S` is also the localization of `R` away from some `g` with
`ε g = 1` and `φ g = 0`. -/
theorem exists_isLocalizationAway_apply_eq_one {L : Type*} [MonoidWithZero L] (ε : S →ₐ[k] k)
    (φ : R →*₀ L) (hx : IsNilpotent (φ x)) :
    ∃ g : R, IsLocalization.Away g S ∧ ε (algebraMap R S g) = 1 ∧ φ g = 0 := by
  obtain ⟨n, hn⟩ := hx
  have hu := algebraMap_isUnit (S := S) x
  obtain ⟨c, hc⟩ := ((hu.map ε).pow (n + 1)).exists_left_inv
  have hcu : IsUnit c := .of_mul_eq_one _ hc
  refine ⟨algebraMap k R c * x ^ n * x, .mul_of_isUnit' _ _ ?_, ?_, by simp [hn]⟩
  · rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
    exact (hcu.map _).mul (hu.pow n)
  · simpa [mul_assoc, ← pow_succ, ← IsScalarTower.algebraMap_apply] using hc

end AlgHom

end IsLocalization.Away

namespace RingHom

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Localization maps commute with `Localization.awayMap` through compatible algebra towers.
Such towers arise, for example, when `Submonoid.powers a ≤ M`. -/
theorem map_comp_algebraMap_eq_algebraMap_comp_awayMap (f : R →+* S) (M : Submonoid R) (a : R)
    {Rm Sm : Type*} [CommSemiring Rm] [CommSemiring Sm]
    [Algebra R Rm] [IsLocalization M Rm] [Algebra S Sm] [IsLocalization (M.map f) Sm]
    [Algebra (Localization.Away a) Rm] [IsScalarTower R (Localization.Away a) Rm]
    [Algebra (Localization.Away (f a)) Sm] [IsScalarTower S (Localization.Away (f a)) Sm] :
    (IsLocalization.map (S := Rm) Sm f (Submonoid.le_comap_map M)).comp
        (algebraMap (Localization.Away a) Rm) =
      (algebraMap (Localization.Away (f a)) Sm).comp (Localization.awayMap f a) := by
  apply IsLocalization.ringHom_ext (.powers a)
  ext x
  simp [← IsScalarTower.algebraMap_apply R (Localization.Away a) Rm,
    IsLocalization.Away.map, IsLocalization.map_eq,
    ← IsScalarTower.algebraMap_apply S (Localization.Away (f a)) Sm]

end RingHom

namespace Localization

/-- The algebra structure on `B_z` over `A_z` given by `Localization.awayMap` is compatible with
the maps from `A`. -/
theorem isScalarTower_awayMap {A : Type*} [CommSemiring A] (B : Type*) [CommSemiring B]
    [Algebra A B] (z : A) :
    letI := (Localization.awayMap (algebraMap A B) z).toAlgebra
    IsScalarTower A (Localization.Away z) (Localization.Away (algebraMap A B z)) :=
  letI := (Localization.awayMap (algebraMap A B) z).toAlgebra
  .of_algebraMap_eq fun a ↦ by
    simp only [RingHom.algebraMap_toAlgebra, IsLocalization.Away.map, IsLocalization.map_eq]
    exact IsScalarTower.algebraMap_apply A B _ a

/-- The ring homomorphism `R[1/n] →+* S[1/n]` induced by a ring homomorphism `f : R →+* S`
for any `n : ℕ`. -/
noncomputable def awayNatCastMap {R S : Type*} [CommSemiring R] [CommSemiring S]
    (n : ℕ) (f : R →+* S) :
    Localization.Away (n : R) →+* Localization.Away (n : S) :=
  IsLocalization.map (M := Submonoid.powers (n : R)) (T := Submonoid.powers (n : S))
    (Localization.Away (n : S)) f (Submonoid.powers_le.mpr (by simp))

/-- `awayNatCastMap n f` is the map between the localizations at the powers of `n` induced by
`f`. -/
theorem awayNatCastMap_def {R S : Type*} [CommSemiring R] [CommSemiring S] (n : ℕ) (f : R →+* S)
    (h : Submonoid.powers (n : R) ≤ (Submonoid.powers (n : S)).comap f) :
    awayNatCastMap n f = IsLocalization.map (Localization.Away (n : S)) f h := (rfl)

@[simp]
theorem awayNatCastMap_algebraMap {R S : Type*} [CommSemiring R] [CommSemiring S]
    (n : ℕ) (f : R →+* S) (x : R) :
    awayNatCastMap n f (algebraMap R (Localization.Away (n : R)) x) =
      algebraMap S (Localization.Away (n : S)) (f x) :=
  IsLocalization.map_eq _ x

/-- `awayNatCastMap n f` is semilinear over `f`. -/
@[simp]
theorem awayNatCastMap_smul {R S : Type*} [CommSemiring R] [CommSemiring S]
    (n : ℕ) (f : R →+* S) (b : R) (x : Localization.Away (n : R)) :
    awayNatCastMap n f (b • x) = f b • awayNatCastMap n f x :=
  IsLocalization.map_smul _ x b

@[simp]
theorem awayNatCastMap_invSelf {R S : Type*} [CommSemiring R] [CommSemiring S]
    (n : ℕ) (f : R →+* S) :
    awayNatCastMap n f (IsLocalization.Away.invSelf (S := Localization.Away (n : R)) (n : R)) =
      IsLocalization.Away.invSelf (n : S) := by
  apply (IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (n : S)) (n : S)).mul_left_cancel
  rw [IsLocalization.Away.mul_invSelf]
  have h : algebraMap S (Localization.Away (n : S)) (n : S) =
      awayNatCastMap n f (algebraMap R (Localization.Away (n : R)) (n : R)) := by
    simp
  rw [h, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]

/-- On units coming from `R`, the map `awayNatCastMap n f` is induced by `f`. -/
@[simp]
theorem unitsMap_awayNatCastMap_algebraMap {R S : Type*} [CommSemiring R] [CommSemiring S]
    (n : ℕ) (f : R →+* S) (u : Rˣ) :
    Units.map (awayNatCastMap n f : Localization.Away (n : R) →* Localization.Away (n : S))
        (Units.map (algebraMap R (Localization.Away (n : R)) : R →* Localization.Away (n : R)) u) =
      Units.map (algebraMap S (Localization.Away (n : S)) : S →* Localization.Away (n : S))
        (Units.map (f : R →* S) u) := by
  ext
  simp

/-- `awayNatCastMap n f` carries the unit `n` of `R[1/n]` to the unit `n` of `S[1/n]`. -/
theorem unitsMap_awayNatCastMap_unit {R S : Type*} [CommSemiring R] [CommSemiring S]
    (n : ℕ) (f : R →+* S) (hR : IsUnit (algebraMap R (Localization.Away (n : R)) n))
    (hS : IsUnit (algebraMap S (Localization.Away (n : S)) n)) :
    Units.map (awayNatCastMap n f : _ →* _) hR.unit = hS.unit := by
  ext
  simp

theorem awayNatCastMap_mk' {R S : Type*} [CommSemiring R] [CommSemiring S]
    (n : ℕ) (f : R →+* S) (x : R) (y : Submonoid.powers (n : R)) :
    awayNatCastMap n f (IsLocalization.mk' (Localization.Away (n : R)) x y) =
      IsLocalization.mk' (Localization.Away (n : S)) (f x)
        (⟨f y, (Submonoid.powers_le.mpr (by simp) :
          Submonoid.powers (n : R) ≤ (Submonoid.powers (n : S)).comap f) y.property⟩ :
          Submonoid.powers (n : S)) :=
  IsLocalization.map_mk' _ x y

@[simp]
theorem awayNatCastMap_id {R : Type*} [CommSemiring R] (n : ℕ) :
    awayNatCastMap n (RingHom.id R) = RingHom.id (Localization.Away (n : R)) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (n : R))
  ext x; simp

theorem awayNatCastMap_comp {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
    (n : ℕ) (g : S →+* T) (f : R →+* S) :
    awayNatCastMap n (g.comp f) = (awayNatCastMap n g).comp (awayNatCastMap n f) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (n : R))
  ext x; simp

/-- The map `R[1/n] → S[1/n]` induced by an injective homomorphism `f : R → S` is injective. -/
theorem awayNatCastMap_injective {R S : Type*} [CommSemiring R] [CommSemiring S] (n : ℕ)
    {f : R →+* S} (hf : Function.Injective f) : Function.Injective (awayNatCastMap n f) := by
  have : IsLocalization ((Submonoid.powers (n : R)).map f) (Localization.Away (n : S)) := by
    rw [Submonoid.map_powers, map_natCast]
    infer_instance
  convert IsLocalization.map_injective_of_injective (Submonoid.powers (n : R))
    (Localization.Away (n : R)) (Localization.Away (n : S)) hf
  exact IsLocalization.ringHom_ext (Submonoid.powers (n : R)) (by ext; simp)

/-- `awayNatCastMap n f`, as a map semilinear over `f`. -/
noncomputable def awayNatCastSemilinearMap {R S : Type*} [CommSemiring R]
    [CommSemiring S] (n : ℕ) (f : R →+* S) :
    Localization.Away (n : R) →ₛₗ[f] Localization.Away (n : S) where
  toFun := awayNatCastMap n f
  map_add' := map_add _
  map_smul' := awayNatCastMap_smul n f

@[simp]
theorem coe_awayNatCastSemilinearMap {R S : Type*} [CommSemiring R] [CommSemiring S]
    (n : ℕ) (f : R →+* S) :
    ⇑(awayNatCastSemilinearMap n f) = awayNatCastMap n f :=
  (rfl)

/-- The algebra structures defined by `f : R →+* S` and by `awayNatCastMap n f` make
`R → R[1/n] → S[1/n]` a scalar tower. -/
theorem isScalarTower_awayNatCastMap {R S : Type*} [CommSemiring R] [CommSemiring S]
    (n : ℕ) (f : R →+* S) :
    letI := f.toAlgebra
    letI := (awayNatCastMap n f).toAlgebra
    IsScalarTower R (Localization.Away (n : R)) (Localization.Away (n : S)) :=
  letI := f.toAlgebra
  letI := (awayNatCastMap n f).toAlgebra
  .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply R S (Localization.Away (n : S))]
    exact (awayNatCastMap_algebraMap n f x).symm

/-- For the algebra structure defined by `f : R →+* S`, the localization `S[1/n]` is the
localization of `S` at the image of the powers of `n` in `R`. -/
theorem isLocalization_algebraMapSubmonoid_powers_natCast {R S : Type*} [CommSemiring R]
    [CommSemiring S] (n : ℕ) (f : R →+* S) :
    letI := f.toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid S (Submonoid.powers (n : R)))
      (Localization.Away (n : S)) := by
  let := f.toAlgebra
  rw [Algebra.algebraMapSubmonoid_powers, map_natCast]
  infer_instance

section Pi

variable (n : ℕ) {κ R : Type*} [Finite κ] [CommSemiring R] {S : κ → Type*}
  [∀ k, CommSemiring (S k)] {f : ∀ k, R →+* S k}

/-- If finitely many ring homomorphisms `f k : R →+* S k` identify `R` with the product `∏ S k`,
then the maps `awayNatCastMap n (f k)` identify `R[1/n]` with the product of the `S k[1/n]`. -/
theorem bijective_pi_awayNatCastMap (hf : Function.Bijective (RingHom.pi f)) :
    Function.Bijective (RingHom.pi fun k ↦ awayNatCastMap n (f k)) := by
  let e : R ≃+* ∀ k, S k := .ofBijective (RingHom.pi f) hf
  let M : Submonoid (∀ k, S k) := .powers (n : ∀ k, S k)
  have hM (k : κ) : M.map (Pi.evalRingHom S k) = .powers (n : S k) := by
    rw [Submonoid.map_powers, map_natCast]
  have (k : κ) : IsLocalization (M.map (Pi.evalRingHom S k)) (Localization.Away (n : S k)) := by
    rw [hM]
    infer_instance
  -- Localization commutes with the finite product `∏ S k`, and `R[1/n] ≃ (∏ S k)[1/n]`.
  have hlift := IsLocalization.bijective_lift_piRingHom_algebraMap_comp_piEvalRingHom S
    (fun k ↦ Localization.Away (n : S k)) (Localization.Away (n : ∀ k, S k)) M
  let e' : Localization.Away (n : R) ≃+* Localization.Away (n : ∀ k, S k) :=
    IsLocalization.ringEquivOfRingEquiv (M := .powers (n : R)) (T := M) _ _ e (by simp [M])
  convert hlift.comp e'.bijective
  rw [← RingHom.coe_coe e', ← RingHom.coe_comp, DFunLike.coe_fn_eq]
  refine IsLocalization.ringHom_ext (.powers (n : R)) (RingHom.ext fun x ↦ funext fun k ↦ ?_)
  simp [e, e']

/-- If finitely many ring homomorphisms `f k : R →+* S k` identify `R` with the product `∏ S k`,
then vectors over `R[1/n]` are families of vectors over the `S k[1/n]`. -/
theorem bijective_compLeft_awayNatCastMap (ι : Type*) (hf : Function.Bijective (RingHom.pi f)) :
    Function.Bijective fun (v : ι → Away (n : R)) k ↦ (awayNatCastMap n (f k)).compLeft ι v :=
  (Equiv.piComm fun (_ : ι) k ↦ Away (n : S k)).bijective.comp
    (.piMap fun _ ↦ bijective_pi_awayNatCastMap n hf)

end Pi

end Localization

open Localization in
/-- Localizing all four rings away from the same natural number preserves a commuting square. -/
theorem TauCeti.Localization.awayNatCastMap_apply_eq_of_comp_eq
    {R S T U : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T] [CommSemiring U]
    (n : ℕ) {f : R →+* S} {g : S →+* U} {h : R →+* T} {k : T →+* U}
    (e : g.comp f = k.comp h) (x : Away (n : R)) :
    awayNatCastMap n g (awayNatCastMap n f x) = awayNatCastMap n k (awayNatCastMap n h x) := by
  have he := congrArg (awayNatCastMap n) e
  rw [awayNatCastMap_comp, awayNatCastMap_comp] at he
  exact DFunLike.congr_fun he x

open Localization in
/-- Localizing three rings away from the same natural number preserves a commuting triangle. -/
theorem TauCeti.Localization.awayNatCastMap_apply_eq_of_comp
    {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
    (n : ℕ) {f : R →+* S} {g : S →+* T} {h : R →+* T} (e : g.comp f = h) (x : Away (n : R)) :
    awayNatCastMap n g (awayNatCastMap n f x) = awayNatCastMap n h x := by
  rw [← e, awayNatCastMap_comp, RingHom.comp_apply]

namespace IsLocalization.Away

/-- In a localization `D` of `B` away from `t` with `algebraMap B D t = τ : Dˣ`, every element
`x : D` lies in the image of `B` (`IsLocalization.IsInteger B`) after multiplying by `τ ^ j` for
all sufficiently large `j : ℤ`. -/
theorem eventually_zpow_mul_isInteger {B D : Type*} [CommRing B] [CommRing D] [Algebra B D]
    (t : B) [IsLocalization.Away t D] (τ : Dˣ) (hτ : algebraMap B D t = τ) (x : D) :
    ∀ᶠ j : ℤ in Filter.atTop, IsLocalization.IsInteger B (((τ ^ j : Dˣ) : D) * x) := by
  obtain ⟨n, a, ha⟩ : ∃ (n : ℕ) (a : B), x * algebraMap B D t ^ n = algebraMap B D a :=
    IsLocalization.Away.surj t x
  filter_upwards [Filter.mem_atTop (n : ℤ)] with j hj
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, (n : ℤ) + m = j := Int.le.dest hj
  refine ⟨a * t ^ m, ?_⟩
  simp only [map_mul, map_pow, hτ, zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
  rw [← ha, hτ]
  ring

end IsLocalization.Away

namespace RingHom

/-- If `θA : A →+* R₀` is surjective, `R` is the localization of `R₀` away from `θA p`, `h p` is a
unit in `B`, and `θB ∘ h = algebraMap R₀ R ∘ θA`, then `θB` is surjective. -/
theorem surjective_of_surjective_of_isLocalizationAway {A B R₀ R : Type*} [CommSemiring A]
    [CommSemiring B] [CommSemiring R₀] [CommSemiring R] [Algebra R₀ R] (θB : B →+* R)
    (h : A →+* B) (θA : A →+* R₀) {p : A} [IsLocalization.Away (θA p) R]
    (hθ : ∀ a : A, θB (h a) = algebraMap R₀ R (θA a)) (hsurj : Function.Surjective θA)
    (hp : IsUnit (h p)) : Function.Surjective θB := by
  intro r
  obtain ⟨⟨r₀, _, n, rfl⟩, hr⟩ := IsLocalization.surj (Submonoid.powers (θA p)) r
  obtain ⟨a, rfl⟩ := hsurj r₀
  refine ⟨h a * ((hp.unit⁻¹ : Bˣ) : B) ^ n,
    ((IsLocalization.Away.algebraMap_isUnit (θA p)).pow n).mul_right_cancel ?_⟩
  have hr' : r * algebraMap R₀ R (θA p) ^ n = algebraMap R₀ R (θA a) := by simpa using hr
  rw [hr', ← hθ p, ← hθ a, ← map_pow, ← map_mul]
  simp [mul_assoc, ← mul_pow, hp.val_inv_mul]

end RingHom
