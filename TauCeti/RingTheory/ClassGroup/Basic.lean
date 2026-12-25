/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.RingTheory.FractionalIdeal.Operations

/-!
# Complements on the ideal class group

Facts about Mathlib's `ClassGroup R` and its principal-ideal map that Mathlib's own file does
not carry: the generator form of triviality of a class, that a principal fractional ideal has
trivial class, and the class `[v]` of a height one prime.

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.classGroupMk`: the class `[v]` of a height one prime of a
  Dedekind domain.

## Main results

* `ClassGroup.mk_eq_one_iff_exists`: a class is trivial exactly when some `x : Kˣ` generates it.
  This is Mathlib's `ClassGroup.mk_eq_one_iff` with `Submodule.IsPrincipal` traded for the range
  of `toPrincipalIdeal`, which is the form a consumer that wants to *name* the generator can use.
* `ClassGroup.mk_toPrincipalIdeal`: a principal fractional ideal has trivial class. This is the
  `simp` form of `ClassGroup.mk_eq_one_iff` for the one witness that arises in practice, and it
  holds over any domain.
* `ClassGroup.isOfFinOrder_mk_iff_exists_toPrincipalIdeal_eq_pow`: the class of an invertible
  fractional ideal `I` has finite order exactly when some `x : Kˣ` generates a power `I ^ n` with
  `n > 0`.
* `FractionalIdeal.units_hom_ext_toPrincipalIdeal`: if the class group is torsion, two
  homomorphisms from the invertible fractional ideals to a monoid with unique roots agree as soon
  as they agree on the principal ideals.
* `ClassGroup.mk_num`: an invertible fractional ideal and its integral numerator have the
  same class, over any domain and any choice of fraction field.
* `TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup`: a Dedekind domain is a principal
  ideal ring exactly when its class group is trivial, with no finiteness of the class group
  assumed.
* `IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_mk0`: the defining formula for `[v]`, as
  `ClassGroup.mk0` of `v.asIdeal`. This needs no fraction field.
* `IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_mk`: `[v]` is the class of `v.asIdeal` seen
  as an invertible fractional ideal of any fraction field `K`.
* `ClassGroup.mk0_eq_inv_mk_iff`: a nonzero ideal `J` has class `[I]⁻¹` exactly when `J * I` is
  principal, with the generator delivered as a unit of `K`.

The class-triviality and finite-order results for fractional ideals use `[IsDomain R]`, since they
are not Dedekind-specific. None of them needs the factorization of a fractional ideal into primes,
so this file does not import it; the results that do live in
`TauCeti.RingTheory.ClassGroup.HeightOneSpectrum`, which every consumer of *those* pays for and
consumers of these do not.

Split out of material adapted from Michael Stoll's elliptic-curves formalisation
(`github.com/MichaelStollBayreuth/EllipticCurves`, `EllipticCurves/Mathlib/FractionalIdeal.lean`
at revision `66889eada51a`, Apache 2.0, by Michael Stoll). Following this repository's
convention for adapted material, the upstream authorship is credited here rather than in the
copyright header.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors

/-- A unit fractional ideal has trivial class exactly when it is principal, with the generator
delivered as a unit of `K`. This is Mathlib's `ClassGroup.mk_eq_one_iff` with
`Submodule.IsPrincipal` traded for the range of `toPrincipalIdeal`, which is the form a consumer
that wants to *name* the generator can use. -/
lemma ClassGroup.mk_eq_one_iff_exists {R : Type*} [CommRing R] [IsDomain R] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] {I : (FractionalIdeal R⁰ K)ˣ} :
    ClassGroup.mk K I = 1 ↔ ∃ x : Kˣ, toPrincipalIdeal R K x = I := by
  rw [ClassGroup.mk_eq_one_iff, FractionalIdeal.isPrincipal_iff, ← MonoidHom.mem_range,
    mem_principal_ideals_iff]
  exact exists_congr fun _ ↦ eq_comm

/-- A principal fractional ideal has trivial ideal class. -/
@[simp]
lemma ClassGroup.mk_toPrincipalIdeal {R : Type*} [CommRing R] [IsDomain R] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] (x : Kˣ) :
    ClassGroup.mk K (toPrincipalIdeal R K x) = 1 :=
  ClassGroup.mk_eq_one_iff_exists.mpr ⟨x, rfl⟩

/-- The ideal class of an invertible fractional ideal `I` has finite order if and only if some
positive power `I ^ n` is principal, with the generator delivered as a unit of `K`. This is the
form of `ClassGroup.isOfFinOrder_mk0_iff_exists_pow_isPrincipal` for fractional ideals. -/
theorem ClassGroup.isOfFinOrder_mk_iff_exists_toPrincipalIdeal_eq_pow {R : Type*} [CommRing R]
    [IsDomain R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {I : (FractionalIdeal R⁰ K)ˣ} :
    IsOfFinOrder (ClassGroup.mk K I) ↔
      ∃ n : ℕ, 0 < n ∧ ∃ x : Kˣ, toPrincipalIdeal R K x = I ^ n := by
  simp only [isOfFinOrder_iff_pow_eq_one, ← map_pow, ClassGroup.mk_eq_one_iff_exists]

/-- **Homomorphisms out of the invertible fractional ideals are determined on principal ideals**
if the class group is torsion and the target has unique roots: some positive power of every
invertible fractional ideal is principal. -/
theorem FractionalIdeal.units_hom_ext_toPrincipalIdeal {R : Type*} [CommRing R] [IsDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (hR : IsMulTorsion (ClassGroup R))
    {M : Type*} [Monoid M] [HasUniqueRoots M] {f g : (FractionalIdeal R⁰ K)ˣ →* M}
    (h : ∀ x : Kˣ, f (toPrincipalIdeal R K x) = g (toPrincipalIdeal R K x)) : f = g := by
  ext I
  obtain ⟨n, hn, x, hx⟩ :=
    ClassGroup.isOfFinOrder_mk_iff_exists_toPrincipalIdeal_eq_pow.mp (hR (ClassGroup.mk K I))
  exact pow_left_injective hn.ne' (by simp only [← map_pow, ← hx, h])

-- Extracted from the point-to-class surjectivity argument, adapted from Chris Birkbeck's
-- AINTLIB (`github.com/CBirkbeck/AINTLIB`), `HasseWeil/Pic0/ToClassSurjective.lean`
-- (`dev/hasse-weil @ 513e83879e2f`, Apache-2.0).
/-- Replacing an invertible fractional ideal by its integral numerator does not change its ideal
class. -/
@[simp]
theorem ClassGroup.mk_num {R : Type*} [CommRing R] [IsDomain R] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] (I : (FractionalIdeal R⁰ K)ˣ) :
    let hnum : IsUnit (I.val.num : FractionalIdeal R⁰ K) :=
      FractionalIdeal.isUnit_num_iff.mpr I.isUnit
    ClassGroup.mk K hnum.unit = ClassGroup.mk K I := by
  dsimp only
  let u : Kˣ := (IsLocalization.map_units K I.val.den).unit
  have hnum : (FractionalIdeal.isUnit_num_iff.mpr I.isUnit).unit =
      toPrincipalIdeal R K u * I := by
    apply Units.ext
    simp only [IsUnit.unit_spec, Units.val_mul, coe_toPrincipalIdeal, u]
    exact (FractionalIdeal.den_mul_self_eq_num' R⁰ K I.val).symm
  rw [hnum, map_mul, ClassGroup.mk_toPrincipalIdeal, one_mul]

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- **A Dedekind domain is a principal ideal ring exactly when its class group is trivial.**
Mathlib's `card_classGroup_eq_one_iff` is the same statement with the class number, and needs a
`Fintype` instance on the class group that this form does not ask for. -/
theorem TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup :
    IsPrincipalIdealRing R ↔ Subsingleton (ClassGroup R) := by
  refine ⟨fun _ ↦ Fintype.card_le_one_iff_subsingleton.mp (card_classGroup_eq_one (R := R)).le,
    fun _ ↦ ?_⟩
  have := Fintype.ofFinite (ClassGroup R)
  exact card_classGroup_eq_one_iff.mp
    (Fintype.card_eq_one_iff.mpr ⟨1, fun _ ↦ Subsingleton.elim _ _⟩)

/-- The class of a height one prime `v` in the ideal class group of `R`. -/
noncomputable def IsDedekindDomain.HeightOneSpectrum.classGroupMk (v : HeightOneSpectrum R) :
    ClassGroup R :=
  ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩

/-- **Clearing the denominator.** If `c` is a nonzero multiple of the denominator of an invertible
fractional ideal `I`, then `c I` is a nonzero integral ideal. -/
theorem FractionalIdeal.exists_mk0_eq_toPrincipalIdeal_mul {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] (I : (FractionalIdeal R⁰ K)ˣ) {c : R} (hc : algebraMap R K c ≠ 0)
    (hd : ((I : FractionalIdeal R⁰ K).den : R) ∣ c) :
    ∃ J : (Ideal R)⁰, FractionalIdeal.mk0 K J =
      toPrincipalIdeal R K (Units.mk0 (algebraMap R K c) hc) * I := by
  obtain ⟨b, hb⟩ := hd
  have hb' : b * ((I : FractionalIdeal R⁰ K).den : R) = c := by rw [mul_comm, hb]
  have hJ : ((Ideal.span {b} * (I : FractionalIdeal R⁰ K).num : Ideal R) : FractionalIdeal R⁰ K) =
      FractionalIdeal.spanSingleton R⁰ (algebraMap R K c) * (I : FractionalIdeal R⁰ K) := by
    rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton,
      ← FractionalIdeal.den_mul_self_eq_num', ← mul_assoc, ← map_mul, ← map_mul, hb']
  have hJ0 : Ideal.span {b} * (I : FractionalIdeal R⁰ K).num ∈ (Ideal R)⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot,
      ← FractionalIdeal.coeIdeal_ne_zero (K := K), hJ]
    exact mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hc) I.ne_zero
  exact ⟨⟨_, hJ0⟩, Units.ext (by
    rw [FractionalIdeal.coe_mk0, Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0, hJ])⟩

-- Deliberately not `@[simp]`: the statements that matter here are phrased in the folded form,
-- and in `HeightOneSpectrum.classGroupMk '' T` the occurrence is unapplied, so `simp` could not
-- unfold it there anyway — tagging this would only leave goals in mixed normal forms.
/-- The class of `v` is the class of the nonzero ideal `v.asIdeal`. -/
lemma IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_mk0 (v : HeightOneSpectrum R) :
    v.classGroupMk = ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ := by
  -- Not `rfl`: a `public section` leaves the body of `classGroupMk` unexposed, so the equation
  -- has to come from the definition's own equation lemma.
  simp only [IsDedekindDomain.HeightOneSpectrum.classGroupMk]

/-- The class of `v` is the class of `v.asIdeal` viewed as an invertible fractional ideal of a
fraction field `K`. -/
lemma IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_mk (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (v : HeightOneSpectrum R) :
    v.classGroupMk = ClassGroup.mk K (Units.mk0 (v.asIdeal : FractionalIdeal R⁰ K)
      (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)) := by
  rw [classGroupMk_eq_mk0, ← ClassGroup.mk_mk0 K]
  exact congrArg _ (Units.ext (FractionalIdeal.coe_mk0 K _))

/-- A nonzero ideal `J` lies in the inverse class `(ClassGroup.mk K I)⁻¹` exactly when `J * I` is
the principal fractional ideal generated by some `x : Kˣ`. -/
lemma ClassGroup.mk0_eq_inv_mk_iff {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (I : (FractionalIdeal R⁰ K)ˣ) (J : (Ideal R)⁰) :
    ClassGroup.mk0 J = (ClassGroup.mk K I)⁻¹ ↔
      ∃ x : Kˣ, (J : FractionalIdeal R⁰ K) * (I : FractionalIdeal R⁰ K) =
        FractionalIdeal.spanSingleton R⁰ (x : K) := by
  rw [eq_inv_iff_mul_eq_one, ← ClassGroup.mk_mk0 K, ← map_mul, ClassGroup.mk_eq_one_iff_exists]
  simp only [Units.ext_iff, Units.val_mul, FractionalIdeal.coe_mk0, coe_toPrincipalIdeal, eq_comm]

/-- The ideal class `ClassGroup.mk0 ⟨I, hI⟩` has finite order in `ClassGroup R` if and only if
some positive power `I ^ n` is principal. -/
theorem ClassGroup.isOfFinOrder_mk0_iff_exists_pow_isPrincipal {I : Ideal R}
    (hI : I ∈ (Ideal R)⁰) :
    IsOfFinOrder (ClassGroup.mk0 ⟨I, hI⟩) ↔ ∃ n : ℕ, 0 < n ∧ (I ^ n).IsPrincipal := by
  rw [isOfFinOrder_iff_pow_eq_one]
  exact exists_congr fun n ↦ and_congr_right fun _ ↦ ClassGroup.mk0_pow_eq_one_iff hI n

end
