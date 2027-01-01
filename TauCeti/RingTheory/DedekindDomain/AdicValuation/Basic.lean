/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.RingTheory.Valuation.Center
public import TauCeti.RingTheory.Valuation.Discrete.Order
public import TauCeti.RingTheory.Valuation.Surjective
-- Proof-only: the ramification comparison of adic valuations.
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
-- Proof-only: an element of the fraction field has a pole at only finitely many primes.
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
-- Proof-only: the normalization of a valuation, which is how a merely bounded one is brought into
-- the normalized form the centre construction compares against.
import TauCeti.RingTheory.Valuation.Discrete.Normalize
-- Proof-only: membership in Mathlib's `Localization.subalgebra.ofField` as a quotient.
import TauCeti.RingTheory.Localization.AsSubring
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# Adic valuations on the fraction field of a Dedekind domain

Mathlib attaches to every height one prime `𝔭` of a Dedekind domain `R` a normalized
`ℤᵐ⁰`-valued valuation `𝔭.valuation K` of the fraction field `K`, and shows that distinct primes
give inequivalent valuations. This file proves the converse: a normalized valuation of `K` whose
valuation ring contains `R` *is* `𝔭.valuation K` for a unique height one prime `𝔭` of `R`, namely
the centre of the valuation on `R`.

The adic valuation is trivial on any semifield of constants acting on `R`: every nonzero
constant is a unit of `R`, so it lies outside every prime ideal.

The general centre construction and its membership lemmas are in
`TauCeti.RingTheory.Valuation.Center`. There, `Valuation.heightOneSpectrum` bundles a nonzero
prime ideal as `HeightOneSpectrum R`; the Dedekind assumption here makes it a height one prime.

The value group of the adic valuation itself is read off from Mathlib's definition, and this file
records the one conversion the rest of the library needs: an element has order of vanishing `1`
at `v` exactly when its adic value is `WithZero.exp (-1)`, so the additive order of vanishing used
by the class-group interface and the multiplicative value can be read off from one another.

## Main results

* `Valuation.eq_valuation_of_forall_mem_asIdeal_iff`: a normalized valuation of positive value
  exactly on a height one prime `𝔭` of `R` is the adic valuation of `𝔭`.
* `Valuation.valuation_heightOneSpectrum`: the adic valuation of the centre of `w` on `R` is `w`.
* `Valuation.existsUnique_heightOneSpectrum_valuation_eq`: the centre is the only height one prime
  whose adic valuation is `w`.
* `IsDedekindDomain.HeightOneSpectrum.neg_log_valuation_eq_one_iff`: order of vanishing `1` at `v`
  is the value `WithZero.exp (-1)`, which relates the multiplicative value group of the adic
  valuation to the additive order of vanishing used by the class-group interface.
* `IsDedekindDomain.HeightOneSpectrum.finite_setOfPred_valuation_ne_one`: a nonzero element has
  trivial valuation at all but finitely many primes.
* `IsDedekindDomain.HeightOneSpectrum.finite_setOf_ord_valuation_ne_zero`: every element has order
  zero at all but finitely many primes.
* `IsDedekindDomain.HeightOneSpectrum.ord_valuation_algebraMap_eq_multiplicity`: the order at `v`
  of a nonzero element of `R` is the multiplicity of `v` in its principal ideal.
* `IsDedekindDomain.HeightOneSpectrum.mem_valuationSubringAtPrime_iff`: the localization of `R`
  at `v`, as a valuation subring of `K`, consists of the fractions `a / s` with `s ∉ v`.
* `IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_injective`: a place is determined
  by its localization, as a valuation subring of `K`.
* `IsDedekindDomain.HeightOneSpectrum.isCenteredAt_valuationSubring`: the valuation ring of `K`
  at `v` is centred at `v`.
* `IsDedekindDomain.HeightOneSpectrum.algebraMap_mem_maximalIdeal_valuationSubring_iff`: an
  element of `R` lies in `v` exactly when its image in the valuation ring of `K` at `v` lies in
  the maximal ideal.
* `IsDedekindDomain.HeightOneSpectrum.isLocalization_valuationSubring` and
  `IsDedekindDomain.HeightOneSpectrum.isLocalization_of_eq_valuationSubring`: the adic valuation
  ring (and any valuation subring equal to it) is a localization at the prime, exposing Mathlib's
  quotient-to-residue equivalence.
* `IsDedekindDomain.HeightOneSpectrum.finite_residueField_valuationSubring`: its residue field is
  finite whenever the quotient of the original domain by the prime is finite, and
  `IsDedekindDomain.HeightOneSpectrum.natCard_residueField_valuationSubring`: it has as many
  elements as that quotient.
* `IsDedekindDomain.HeightOneSpectrum.irreducible_iff_valuation_eq_exp_neg_one` and
  `IsDedekindDomain.HeightOneSpectrum.irreducible_iff_valuation_eq_exp_neg_one_of_eq`: the
  uniformisers of the valuation ring at `v` are the elements of valuation `exp (-1)`.
* `IsDedekindDomain.HeightOneSpectrum.adicAbv_le_adicAbv_iff` and
  `IsDedekindDomain.HeightOneSpectrum.isNontrivial_adicAbv`: the adic absolute value to any base
  orders the field as the adic valuation does, and it is nontrivial.
* `IsDedekindDomain.HeightOneSpectrum.isTrivialOn_valuation`: adic valuations are trivial on
  semifield constants.
* `IsDedekindDomain.HeightOneSpectrum.exists_mem_intValuation_eq_exp_neg_one`: a set generating a
  height one prime contains an element of order of vanishing `1`.
* `IsDedekindDomain.HeightOneSpectrum.exp_neg_one_le_intValuation_of_squarefree`: in a principal
  ideal domain, a squarefree element vanishes to order at most `1` at every height one prime.
* `IsDedekindDomain.HeightOneSpectrum.intValuation_eq_exp_neg_of_intValuation_map_eq`: if `π` has
  valuation `exp (-1)` at `v` and the image of `x` has at a prime `w` above `v` the `N`-th power of
  the valuation of the image of `π`, then `x` has valuation `exp (-N)` at `v`.
* `IsDedekindDomain.HeightOneSpectrum.valuation_algebraMap_eq_one_iff_of_liesOver` and its
  variants `_le_one_` and `_lt_one_`: an element of the fraction field of `A` has valuation `1`
  (at most `1`, less than `1`) at a prime `w` above `v` exactly when it does at `v`, because
  Mathlib's `valuation_liesOver` scales the valuation at `v` by the power `e(w | v) > 0`.
* `IsDedekindDomain.HeightOneSpectrum.ne_zero_of_span_singleton_eq_pow`: a generator of a power
  of a height one prime is nonzero.
* `IsDedekindDomain.HeightOneSpectrum.intValuation_eq_exp_neg_of_span_singleton_eq_pow` and
  `IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_of_span_singleton_eq_pow`: a generator
  of `w ^ n` vanishes to order `n` at `w` and to order `0` at every other height one prime.
* `IsDedekindDomain.HeightOneSpectrum.intValuation_prod_pow_of_span_singleton_eq_pow`: the
  valuation of a product `∏ w ∈ P, π w ^ k w` of powers of generators of `w ^ h`.
* `IsDedekindDomain.dvd_iff_forall_intValuation_le`: a nonzero `a` divides `b` exactly when
  `b` vanishes to at least the order of `a` at every height one prime.

## Implementation notes

The comparison goes through `Valuation.isEquiv_iff_val_le_one` and the normalization lemma
`Valuation.eq_of_isEquiv_of_surjective`: both valuations are surjective onto `ℤᵐ⁰`, so it is
enough to see that they have the same valuation ring. That in turn uses only that the two
valuations are bounded by `1` on `R` and are `< 1` on the same elements of `R`, together with
Mathlib's `IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq`, which writes an
arbitrary element of `K` as a fraction with denominator outside `𝔭`, in one of the two possible
directions.

The comparison theorems assume `R` is Dedekind and `w` is surjective. Surjectivity supplies
nontriviality through `Valuation.isNontrivial_of_surjective`, allowing the nonzero prime centre
to be bundled using the general construction.

## Provenance

`finite_setOfPred_valuation_ne_one` is adapted from Michael Stoll's elliptic-curves formalisation
(`github.com/MichaelStollBayreuth/EllipticCurves`, `EllipticCurves/Mathlib/Basic.lean` at commit
`66889eada51a`, Apache 2.0, by Michael Stoll).
-/

public section

open scoped WithZero

open IsDedekindDomain

namespace Valuation

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K]
  {w : _root_.Valuation K ℤᵐ⁰}

section Comparison

variable [IsFractionRing R K]

/-- **A normalized valuation of the fraction field of a Dedekind domain `R` that is of value below
`1` on `R` exactly at a height one prime `𝔭` is the adic valuation of `𝔭`.** The valuation is then
automatically bounded by `1` on `R`. -/
theorem eq_valuation_of_forall_mem_asIdeal_iff [IsDedekindDomain R] {𝔭 : HeightOneSpectrum R}
    (hw : Function.Surjective w) (h𝔭 : ∀ r : R, r ∈ 𝔭.asIdeal ↔ w (algebraMap R K r) < 1) :
    𝔭.valuation K = w := by
  -- The valuation is bounded by `1` on `R`: an element `r ∉ 𝔭` has an inverse `y` modulo `𝔭`, so
  -- `w (y * r) = 1`, while `w y ≥ 1` and `w r ≥ 1`.
  have hR : ∀ r : R, w (algebraMap R K r) ≤ 1 := fun r ↦ by
    by_cases hr : r ∈ 𝔭.asIdeal
    · exact ((h𝔭 r).1 hr).le
    obtain ⟨y, i, hi, hyi⟩ := 𝔭.isMaximal.exists_inv hr
    have hy : y ∉ 𝔭.asIdeal := fun hy ↦ 𝔭.isPrime.ne_top <| (Ideal.eq_top_iff_one _).2 <|
      hyi ▸ add_mem (𝔭.asIdeal.mul_mem_right r hy) hi
    have h1 : w (algebraMap R K y) * w (algebraMap R K r) = 1 := by
      rw [← map_mul, ← map_mul, eq_sub_of_add_eq hyi, RingHom.map_sub, map_one]
      exact Valuation.map_one_sub_of_lt _ ((h𝔭 i).1 hi)
    by_contra hlt
    exact (one_lt_mul_of_le_of_lt (not_lt.1 (mt (h𝔭 y).2 hy)) (not_le.1 hlt)).ne' h1
  -- On `R` both valuations are bounded by `1` and are `< 1` on the members of `𝔭`, so they take
  -- the value `1` on exactly the same elements of `R`.
  have hone : ∀ r : R, 𝔭.valuation K (algebraMap R K r) = 1 ↔ w (algebraMap R K r) = 1 := by
    intro r
    rw [𝔭.valuation_eq_one_iff_notMem, h𝔭 r]
    exact ⟨fun h ↦ le_antisymm (hR r) (not_lt.mp h), fun h ↦ by simp [h]⟩
  refine eq_of_isEquiv_of_surjective (𝔭.valuation_surjective K) hw
    (isEquiv_iff_val_le_one.mpr fun {x} ↦ ?_)
  obtain ⟨n, d, hnd | hnd⟩ := 𝔭.exists_primeCompl_mul_eq_or_mul_eq x
  · -- `x = n / d` with `d` outside `𝔭`: both valuations of `x` are those of `n`, hence `≤ 1`.
    have hd : 𝔭.valuation K (algebraMap R K (d : R)) = 1 :=
      𝔭.valuation_eq_one_iff_notMem.mpr d.property
    have h₁ : 𝔭.valuation K x = 𝔭.valuation K (algebraMap R K n) := by
      rw [← hnd, map_mul, hd, mul_one]
    have h₂ : w x = w (algebraMap R K n) := by
      rw [← hnd, w.map_mul, (hone (d : R)).mp hd, mul_one]
    exact iff_of_true (h₁ ▸ 𝔭.valuation_le_one n) (h₂ ▸ hR n)
  · -- `x = d / n` with `d` outside `𝔭`: either valuation of `x` is `≤ 1` exactly when the
    -- corresponding valuation of `n` equals `1`.
    have key : ∀ v : _root_.Valuation K ℤᵐ⁰, v (algebraMap R K n) ≤ 1 →
        v (algebraMap R K (d : R)) = 1 → (v x ≤ 1 ↔ v (algebraMap R K n) = 1) := by
      intro v hvn hvd
      have hx : v x * v (algebraMap R K n) = 1 := by rw [← v.map_mul, hnd, hvd]
      refine ⟨fun hle ↦ ?_, fun hn ↦ le_of_eq (by rwa [hn, mul_one] at hx)⟩
      by_contra hne
      have hlt : v x * v (algebraMap R K n) < 1 :=
        calc v x * v (algebraMap R K n) ≤ 1 * v (algebraMap R K n) := mul_le_mul_left hle _
          _ = v (algebraMap R K n) := one_mul _
          _ < 1 := lt_of_le_of_ne hvn hne
      exact absurd hx hlt.ne
    have hd : 𝔭.valuation K (algebraMap R K (d : R)) = 1 :=
      𝔭.valuation_eq_one_iff_notMem.mpr d.property
    rw [key _ (𝔭.valuation_le_one n) hd, key _ (hR n) ((hone (d : R)).mp hd), hone n]

/-- **The adic valuation of the centre of `w` on `R` is `w` itself**: a normalized valuation of the
fraction field of a Dedekind domain whose valuation ring contains that domain is adic. -/
@[simp]
theorem valuation_heightOneSpectrum [IsDedekindDomain R] (hw : Function.Surjective w)
    (hR : ∀ r : R, w (algebraMap R K r) ≤ 1) :
    haveI := isNontrivial_of_surjective hw
    (heightOneSpectrum R w hR).valuation K = w :=
  haveI := isNontrivial_of_surjective hw
  eq_valuation_of_forall_mem_asIdeal_iff hw fun _ ↦ by
    rw [asIdeal_heightOneSpectrum, mem_centerIdeal]

/-- A height one prime whose adic valuation is `w` is the centre of `w`. -/
theorem eq_heightOneSpectrum [IsDedekindDomain R] {𝔮 : HeightOneSpectrum R}
    (hw : Function.Surjective w) (hR : ∀ r : R, w (algebraMap R K r) ≤ 1)
    (h : 𝔮.valuation K = w) :
    haveI := isNontrivial_of_surjective hw
    𝔮 = heightOneSpectrum R w hR :=
  HeightOneSpectrum.eq_of_valuation_isEquiv_valuation (K := K)
    (by rw [h, valuation_heightOneSpectrum hw hR])

variable (R) in
/-- **A normalized valuation of the fraction field of a Dedekind domain `R` whose valuation ring
contains `R` is the adic valuation of a unique height one prime of `R`.** -/
theorem existsUnique_heightOneSpectrum_valuation_eq [IsDedekindDomain R]
    (hw : Function.Surjective w) (hR : ∀ r : R, w (algebraMap R K r) ≤ 1) :
    ∃! 𝔭 : HeightOneSpectrum R, 𝔭.valuation K = w :=
  haveI := isNontrivial_of_surjective hw
  ⟨heightOneSpectrum R w hR, valuation_heightOneSpectrum hw hR,
    fun _ h ↦ eq_heightOneSpectrum hw hR h⟩

variable (R) in
/-- **A nontrivial valuation of `K` bounded by `1` on `R` is adic up to equivalence.** It is
equivalent to the adic valuation of the centre of its normalization, and that centre collects
exactly the elements of `R` whose value drops below `1`.

Normalizing is what makes the centre's adic valuation equal the valuation rather than merely
equivalent to it (`valuation_heightOneSpectrum`); a valuation that is only bounded, not normalized,
still picks out the same prime, which is what this states. -/
theorem exists_heightOneSpectrum_isEquiv_of_le_one [IsDedekindDomain R]
    (u : _root_.Valuation K ℤᵐ⁰) [u.IsNontrivial]
    (hR : ∀ r : R, u (algebraMap R K r) ≤ 1) :
    ∃ 𝔭 : HeightOneSpectrum R, (𝔭.valuation K).IsEquiv u ∧
      ∀ r : R, r ∈ 𝔭.asIdeal ↔ u (algebraMap R K r) < 1 := by
  have hEq : (normalization u).IsEquiv u := isEquiv_normalization u
  have hsurj : Function.Surjective (normalization u) :=
    normalization_surjective u (ordIndex_ne_zero_of_isNontrivial u)
  have hRw : ∀ r : R, normalization u (algebraMap R K r) ≤ 1 :=
    fun r ↦ hEq.le_one_iff_le_one.mpr (hR r)
  have : (normalization u).IsNontrivial := isNontrivial_of_surjective hsurj
  refine ⟨heightOneSpectrum R (normalization u) hRw, ?_, fun r ↦ ?_⟩
  · rw [valuation_heightOneSpectrum hsurj hRw]
    exact hEq
  · rw [asIdeal_heightOneSpectrum, mem_centerIdeal]
    simpa using hEq.lt_iff_lt (x := algebraMap R K r) (y := 1)

end Comparison

end Valuation

section ValueGroup

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

namespace IsDedekindDomain.HeightOneSpectrum

/-- **An element has order of vanishing exactly `1` at `v` exactly when its adic value is
`WithZero.exp (-1)`.**

The value group of `HeightOneSpectrum.valuation` is `WithZero (Multiplicative ℤ)`, whose
multiplicative identity `1` is the value zero, that is, order of vanishing zero; an element of
order of vanishing `1` is instead written `WithZero.exp (-1)`, the value of a generator of
`v.asIdeal`.  So `v.valuation K x = 1` says that `x` is a local unit at `v`, which an element of
nonzero order of vanishing is not.  This is the equivalence that relates the multiplicative value
of an element to the additive order of vanishing used by the class-group interface, whose
`adicOrd` is `-WithZero.log` of this valuation. -/
theorem neg_log_valuation_eq_one_iff (v : HeightOneSpectrum R) (x : K) :
    -WithZero.log (v.valuation K x) = 1 ↔
      v.valuation K x = (WithZero.exp (-1 : ℤ) : WithZero (Multiplicative ℤ)) := by
  constructor
  · intro h
    have hlog : WithZero.log (v.valuation K x) = -1 := (neg_eq_iff_eq_neg).mp h
    have hx : v.valuation K x ≠ 0 := by
      intro hx0
      rw [hx0] at hlog
      simp at hlog
    calc v.valuation K x = WithZero.exp (WithZero.log (v.valuation K x)) :=
        (WithZero.exp_log hx).symm
      _ = WithZero.exp (-1) := by rw [hlog]
  · intro h
    rw [h, WithZero.log_exp, neg_neg]

/-- The elements of the localization of `R` at `v`, as a valuation subring of `K`, are the
fractions `a / s` with `s ∉ v.asIdeal`. -/
theorem mem_valuationSubringAtPrime_iff {v : HeightOneSpectrum R} {x : K} :
    x ∈ valuationSubringAtPrime K v ↔
      ∃ a, ∃ s ∈ v.asIdeal.primeCompl, x = algebraMap R K a * (algebraMap R K s)⁻¹ := by
  rw [← ValuationSubring.mem_toSubring, valuationSubringAtPrime_toSubring,
    Subalgebra.mem_toSubring, Localization.subalgebra.mem_ofField_iff]

variable (K) in
/-- A place of `R` is determined by its localization, as a valuation subring of `K`. -/
theorem valuationSubringAtPrime_injective :
    Function.Injective (valuationSubringAtPrime (R := R) K) := fun v w h ↦ by
  rw [valuationSubringAtPrime_eq_valuationSubring,
    valuationSubringAtPrime_eq_valuationSubring] at h
  exact valuationSubring_valuation_injective K h

/-- An element of `R` lies in the prime `v` exactly when its image in the valuation ring of `K` at
`v` lies in the maximal ideal. The algebra structure of `R` on the valuation ring is taken as a
hypothesis, compatible with `K`, since there is no such instance in general; for `R = ℤ` it is
the canonical one. -/
theorem algebraMap_mem_maximalIdeal_valuationSubring_iff (v : HeightOneSpectrum R)
    [Algebra R (v.valuation K).valuationSubring]
    [IsScalarTower R (v.valuation K).valuationSubring K] (r : R) :
    algebraMap R (v.valuation K).valuationSubring r ∈ IsLocalRing.maximalIdeal _ ↔
      r ∈ v.asIdeal := by
  rw [Valuation.mem_maximalIdeal_iff, ← ValuationSubring.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply, v.valuation_lt_one_iff_mem]

/-- The valuation ring of `K` at `v` is centred at `v`: it contains `R`, and an element of `R`
is a nonunit of it exactly when it lies in `v`. -/
theorem isCenteredAt_valuationSubring (v : HeightOneSpectrum R) :
    (v.valuation K).valuationSubring.IsCenteredAt v.asIdeal :=
  ⟨v.valuation_le_one, fun r ↦ by
    rw [ValuationSubring.mem_nonunits_iff,
      ← (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one]
    exact v.valuation_lt_one_iff_mem r⟩

/-- A nonzero element of the fraction field of a Dedekind domain has trivial valuation at all
but finitely many primes. -/
theorem finite_setOfPred_valuation_ne_one {x : K} (hx : x ≠ 0) :
    {v : HeightOneSpectrum R | v.valuation K x ≠ 1}.Finite := by
  refine ((Support.finite R x).union (Support.finite R x⁻¹)).subset fun v hv ↦ ?_
  rcases lt_or_gt_of_ne hv with h | h
  · refine .inr ?_
    rw [Support, Set.mem_ofPred_eq, map_inv₀,
      one_lt_inv₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hx))]
    exact h
  · exact .inl h

/-- An element of the fraction field of a Dedekind domain has nonzero order at only finitely many
primes. -/
theorem finite_setOf_ord_valuation_ne_zero (x : K) :
    {v : HeightOneSpectrum R | (v.valuation K).ord x ≠ 0}.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (finite_setOfPred_valuation_ne_one hx).subset fun v hv h ↦ hv <| by
      rw [Valuation.ord_def, h, WithZero.log_one, neg_zero]

variable (v : HeightOneSpectrum R)

/-- The order at `v` of a nonzero element of `R` is the multiplicity of `v` in the principal ideal
it generates. -/
theorem ord_valuation_algebraMap_eq_multiplicity {r : R} (hr : r ≠ 0) :
    (v.valuation K).ord (algebraMap R K r) = multiplicity v.asIdeal (Ideal.span {r}) := by
  rw [Valuation.ord_def, v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hr,
    WithZero.log_exp, neg_neg]

/-- The valuation ring at `v` is a localization at `v.asIdeal`, for any algebra structure
compatible with its inclusion in the fraction field. This exposes Mathlib's localization API,
including `IsLocalization.AtPrime.equivQuotMaximalIdeal`. -/
instance isLocalization_valuationSubring
    [Algebra R (v.valuation K).valuationSubring]
    [IsScalarTower R (v.valuation K).valuationSubring K] :
    IsLocalization.AtPrime (v.valuation K).valuationSubring v.asIdeal := by
  let e : valuationSubringAtPrime K v ≃ₐ[R] (v.valuation K).valuationSubring :=
    AlgEquiv.ofCommutes (RingEquiv.subringCongr (congrArg ValuationSubring.toSubring
        (v.valuationSubringAtPrime_eq_valuationSubring (K := K)))) fun r ↦ by
      apply Subtype.ext
      exact (IsScalarTower.algebraMap_apply R (valuationSubringAtPrime K v) K r).symm.trans
        (IsScalarTower.algebraMap_apply R (v.valuation K).valuationSubring K r)
  exact IsLocalization.isLocalization_of_algEquiv v.asIdeal.primeCompl e

/-- Any valuation subring equal to the adic valuation ring at `v` is a localization at
`v.asIdeal`, for any algebra structure compatible with its inclusion in the fraction field. -/
theorem isLocalization_of_eq_valuationSubring {O : ValuationSubring K}
    [Algebra R O] [IsScalarTower R O K] (hO : O = (v.valuation K).valuationSubring) :
    IsLocalization.AtPrime O v.asIdeal := by
  subst O
  exact v.isLocalization_valuationSubring

/-- The valuation residue field at `v` is finite when the quotient by `v` is finite. -/
instance finite_residueField_valuationSubring
    [Algebra R (v.valuation K).valuationSubring]
    [IsScalarTower R (v.valuation K).valuationSubring K] [Finite (R ⧸ v.asIdeal)] :
    Finite (IsLocalRing.ResidueField (v.valuation K).valuationSubring) :=
  Finite.of_equiv (R ⧸ v.asIdeal)
    (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal
      (v.valuation K).valuationSubring).toEquiv

/-- The valuation residue field at `v` has as many elements as the quotient by `v`. -/
theorem natCard_residueField_valuationSubring :
    Nat.card (IsLocalRing.ResidueField (v.valuation K).valuationSubring) =
      Nat.card (R ⧸ v.asIdeal) := by
  rw [← v.valuationSubringAtPrime_eq_valuationSubring (K := K)]
  exact (Nat.card_congr (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal
    (valuationSubringAtPrime K v)).toEquiv).symm

/-- **Uniformisers of the valuation ring at `v`.** An element of the valuation ring of `K` at
`v` is irreducible, that is a uniformiser, exactly when it has `v`-adic valuation `exp (-1)`. -/
theorem irreducible_iff_valuation_eq_exp_neg_one (π : (v.valuation K).valuationSubring) :
    Irreducible π ↔ v.valuation K π = WithZero.exp (-1) := by
  have hg : ((Valuation.IsRankOneDiscrete.generator (v.valuation K) : ℤᵐ⁰ˣ) : ℤᵐ⁰) =
      WithZero.exp (-1) := by
    rw [Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
      (v.valuation_surjective K), Units.val_mk0]
  rw [(v.valuation K).irreducible_iff_isUniformizer, Valuation.IsUniformizer.iff, hg]

/-- **Uniformisers of a valuation subring equal to the valuation ring at `v`.** An element of
such a valuation subring `O` of `K` is irreducible exactly when it has `v`-adic valuation
`exp (-1)`. -/
theorem irreducible_iff_valuation_eq_exp_neg_one_of_eq {O : ValuationSubring K}
    (hO : O = (v.valuation K).valuationSubring) (π : O) :
    Irreducible π ↔ v.valuation K π = WithZero.exp (-1) := by
  subst O
  exact v.irreducible_iff_valuation_eq_exp_neg_one π

/-- The `v`-adic absolute value, to any base `b > 1`, compares two elements as the `v`-adic
valuation does. -/
theorem adicAbv_le_adicAbv_iff {b : NNReal} (hb : 1 < b) {x y : K} :
    v.adicAbv hb x ≤ v.adicAbv hb y ↔ v.valuation K x ≤ v.valuation K y := by
  rw [adicAbv_apply, adicAbv_apply, NNReal.coe_le_coe,
    (WithZeroMulInt.toNNReal_strictMono hb).le_iff_le]

/-- The `v`-adic absolute value is nontrivial: it is less than `1` at a uniformizer. -/
theorem isNontrivial_adicAbv {b : NNReal} (hb : 1 < b) :
    (v.adicAbv hb : AbsoluteValue K ℝ).IsNontrivial := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have hπ' : v.valuation K π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    exact neg_one_lt_zero
  exact ⟨π, (v.valuation K).ne_zero_iff.mp (hπ ▸ WithZero.exp_ne_zero),
    ((v.adicAbv_lt_one_iff hb π).mpr hπ').ne⟩

end IsDedekindDomain.HeightOneSpectrum

end ValueGroup

namespace IsDedekindDomain.HeightOneSpectrum

variable (k : Type*) (F : Type*) {R : Type*} [Semifield k] [Field F] [CommRing R]
  [IsDedekindDomain R] [Algebra k R] [Algebra R F] [IsFractionRing R F] [Algebra k F]
  [IsScalarTower k R F]

/-- The adic valuation of a height-one prime of a Dedekind `k`-algebra is trivial on the
semifield `k`: a nonzero constant is a unit of `R`, hence lies outside every prime ideal. -/
instance isTrivialOn_valuation (p : HeightOneSpectrum R) :
    (p.valuation F).IsTrivialOn k where
  eq_one c hc := by
    rw [IsScalarTower.algebraMap_apply k R F, valuation_eq_one_iff_notMem]
    exact Ideal.notMem_of_isUnit _ ((isUnit_iff_ne_zero.mpr hc).map (algebraMap k R))

end IsDedekindDomain.HeightOneSpectrum

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (v : HeightOneSpectrum R)

/-- **An element of a height one prime outside its square has order of vanishing `1`.** -/
theorem intValuation_eq_exp_neg_one_of_mem_of_notMem_sq {r : R} (hr : r ∈ v.asIdeal)
    (hr2 : r ∉ v.asIdeal ^ 2) : v.intValuation r = WithZero.exp (-1) := by
  have h1 := (v.intValuation_le_pow_iff_mem r 1).mpr (by rwa [pow_one])
  have h2 := mt (v.intValuation_le_pow_iff_mem r 2).mp hr2
  have hne : v.intValuation r ≠ 0 :=
    v.intValuation_ne_zero r fun h0 ↦ hr2 (h0 ▸ Ideal.zero_mem _)
  rw [← WithZero.exp_log hne, WithZero.exp_le_exp] at h1 h2
  rw [← WithZero.exp_log hne, WithZero.exp_inj]
  push_cast at h1 h2
  omega

/-- **A set generating a height one prime contains an element of order of vanishing `1`**:
otherwise the prime would lie in its own square. -/
theorem exists_mem_intValuation_eq_exp_neg_one {s : Set R} (hs : Ideal.span s = v.asIdeal) :
    ∃ r ∈ s, v.intValuation r = WithZero.exp (-1) := by
  by_contra! h
  have hle : v.asIdeal ≤ v.asIdeal ^ 2 := by
    refine hs.symm.trans_le (Ideal.span_le.mpr fun r hr ↦ ?_)
    by_contra hr2
    exact h r hr (v.intValuation_eq_exp_neg_one_of_mem_of_notMem_sq (hs ▸ Ideal.subset_span hr)
      hr2)
  exact (Ideal.pow_succ_lt_pow v.ne_bot 1).not_ge (by rwa [pow_one])

/-- **A squarefree element of a principal ideal domain vanishes to order at most `1`** at every
height one prime, by the squarefree multiplicity bound for its principal ideal. -/
theorem exp_neg_one_le_intValuation_of_squarefree [IsPrincipalIdealRing R] {r : R}
    (hr : Squarefree r) : WithZero.exp (-1) ≤ v.intValuation r := by
  apply (v.exp_le_intValuation_iff_emultiplicity_le (n := 1)).mpr
  have hsf : Squarefree (Ideal.span ({r} : Set R)) := Ideal.squarefree_span_singleton.mpr hr
  exact ((squarefree_iff_emultiplicity_le_one _).mp hsf v.asIdeal).resolve_right
    fun h ↦ v.isPrime.ne_top (Ideal.isUnit_iff.mp h)

/-- **A generator of a power of a height one prime is nonzero**, since that power is not `⊥`. -/
theorem ne_zero_of_span_singleton_eq_pow {r : R} {n : ℕ} (h : Ideal.span {r} = v.asIdeal ^ n) :
    r ≠ 0 := fun hr ↦
  pow_ne_zero n v.ne_bot (h ▸ Ideal.span_singleton_eq_bot.mpr hr)

/-- **A generator of `v ^ n` vanishes to order exactly `n` at `v`.** -/
theorem intValuation_eq_exp_neg_of_span_singleton_eq_pow {r : R} {n : ℕ}
    (h : Ideal.span {r} = v.asIdeal ^ n) : v.intValuation r = WithZero.exp (-(n : ℤ)) := by
  refine le_antisymm ((v.intValuation_le_pow_iff_dvd r n).mpr (h ▸ dvd_rfl)) ?_
  rw [v.exp_le_intValuation_iff_emultiplicity_le, h, emultiplicity_pow_self_of_prime v.prime]

/-- **A generator of a power of a height one prime `w` is a unit at every other height one
prime `v`.** -/
theorem intValuation_eq_one_of_span_singleton_eq_pow {w : HeightOneSpectrum R} (hvw : v ≠ w)
    {r : R} {n : ℕ} (h : Ideal.span {r} = w.asIdeal ^ n) : v.intValuation r = 1 := by
  rw [intValuation_eq_one_iff]
  intro hr
  have hle : w.asIdeal ^ n ≤ v.asIdeal := h ▸ (Ideal.span_singleton_le_iff_mem _).mpr hr
  exact hvw (HeightOneSpectrum.ext
    (w.isMaximal.eq_of_le v.isPrime.ne_top (v.isPrime.le_of_pow_le hle)).symm)

open Classical in
/-- **The valuation of a product of generators of prime powers.** If `π w` generates `w ^ h` for
each `w` in a finite set `P` of height one primes, then `∏ w ∈ P, π w ^ k w` vanishes to order
`h * k v` at `v ∈ P` and to order `0` at every `v ∉ P`. -/
theorem intValuation_prod_pow_of_span_singleton_eq_pow {P : Finset (HeightOneSpectrum R)} {h : ℕ}
    {π : HeightOneSpectrum R → R} (hπ : ∀ w ∈ P, Ideal.span {π w} = w.asIdeal ^ h)
    (k : HeightOneSpectrum R → ℕ) :
    v.intValuation (∏ w ∈ P, π w ^ k w) =
      if v ∈ P then WithZero.exp (-(h * k v : ℤ)) else 1 := by
  rw [map_prod]
  split_ifs with hv
  · rw [Finset.prod_eq_single_of_mem v hv fun w hw hwv ↦ by
      rw [map_pow, v.intValuation_eq_one_of_span_singleton_eq_pow (Ne.symm hwv) (hπ w hw),
        one_pow]]
    rw [map_pow, v.intValuation_eq_exp_neg_of_span_singleton_eq_pow (hπ v hv),
      ← WithZero.exp_nsmul]
    congr 1
    simp only [smul_neg, nsmul_eq_mul]
    ring
  · refine Finset.prod_eq_one fun w hw ↦ ?_
    rw [map_pow, v.intValuation_eq_one_of_span_singleton_eq_pow (by rintro rfl; exact hv hw)
      (hπ w hw), one_pow]

end IsDedekindDomain.HeightOneSpectrum

namespace IsDedekindDomain.HeightOneSpectrum

variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] [Module.IsTorsionFree A B]

/-- If `π` has valuation `exp (-1)` at `v` and the valuation at a prime `w` above `v` of the image
of `x` is the `N`-th power of that of the image of `π`, then `x` has valuation `exp (-N)` at `v`. -/
theorem intValuation_eq_exp_neg_of_intValuation_map_eq {v : HeightOneSpectrum A}
    {w : HeightOneSpectrum B} [w.asIdeal.LiesOver v.asIdeal] {x π : A} {N : ℕ}
    (hvπ : v.intValuation π = WithZero.exp (-1))
    (hval : w.intValuation (algebraMap A B x) = w.intValuation (algebraMap A B π) ^ N) :
    v.intValuation x = WithZero.exp (-(N : ℤ)) := by
  have he := (Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot).ne'
  have h1 := intValuation_liesOver v w x
  have h2 := intValuation_liesOver v w π
  rw [hvπ] at h2
  refine (pow_left_inj₀ zero_le zero_le he).1 ?_
  rw [h1, hval, ← h2, ← pow_mul, mul_comm, pow_mul]
  simp [← WithZero.exp_nsmul]

end IsDedekindDomain.HeightOneSpectrum

namespace IsDedekindDomain.HeightOneSpectrum

section LiesOver

variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Algebra A B] {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra A K]
  [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L] [Algebra B L] [IsFractionRing B L]
  [IsScalarTower A B L] (v : HeightOneSpectrum A) (w : HeightOneSpectrum B)
  [w.asIdeal.LiesOver v.asIdeal]

/-- An element of `K` has valuation at most `1` at a prime `w` of `B` above the prime `v` of `A`
exactly when it has valuation at most `1` at `v`. -/
theorem valuation_algebraMap_le_one_iff_of_liesOver (x : K) :
    w.valuation L (algebraMap K L x) ≤ 1 ↔ v.valuation K x ≤ 1 := by
  have := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (algebraMap_injective_of_field_isFractionRing A B K L)
  rw [← valuation_liesOver L v w,
    pow_le_one_iff_of_nonneg zero_le
      (Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot).ne']

/-- An element of `K` has valuation `1` at a prime `w` of `B` above the prime `v` of `A`
exactly when it has valuation `1` at `v`. -/
theorem valuation_algebraMap_eq_one_iff_of_liesOver (x : K) :
    w.valuation L (algebraMap K L x) = 1 ↔ v.valuation K x = 1 := by
  have := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (algebraMap_injective_of_field_isFractionRing A B K L)
  rw [← valuation_liesOver L v w,
    pow_eq_one_iff_of_nonneg zero_le
      (Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot).ne']

/-- An element of `K` has valuation less than `1` at a prime `w` of `B` above the prime `v` of
`A` exactly when it has valuation less than `1` at `v`. -/
theorem valuation_algebraMap_lt_one_iff_of_liesOver (x : K) :
    w.valuation L (algebraMap K L x) < 1 ↔ v.valuation K x < 1 := by
  have := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (algebraMap_injective_of_field_isFractionRing A B K L)
  rw [← valuation_liesOver L v w,
    pow_lt_one_iff_of_nonneg zero_le
      (Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot).ne']

end LiesOver

end IsDedekindDomain.HeightOneSpectrum

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- **Divisibility is read off from the adic valuations**: a nonzero `a` divides `b` exactly when
`b` vanishes to at least the order of `a` at every height one prime. -/
theorem dvd_iff_forall_intValuation_le {a b : R} (ha : a ≠ 0) :
    a ∣ b ↔ ∀ v : HeightOneSpectrum R, v.intValuation b ≤ v.intValuation a := by
  refine ⟨fun ⟨c, hc⟩ v ↦ ?_, fun h ↦ ?_⟩
  · rw [hc, map_mul]
    exact mul_le_of_le_one_right' (v.intValuation_le_one c)
  · let K := FractionRing R
    have ha' : algebraMap R K a ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha
    obtain ⟨c, hc⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K
      (algebraMap R K b / algebraMap R K a) fun v ↦ by
        rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
          HeightOneSpectrum.valuation_of_algebraMap]
        exact div_le_one_of_le₀ (h v) zero_le
    refine ⟨c, IsFractionRing.injective R K ?_⟩
    rw [map_mul, hc, mul_div_cancel₀ _ ha']

end IsDedekindDomain
