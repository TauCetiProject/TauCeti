/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.MvPowerSeries.Dvd
import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors
import TauCeti.RingTheory.MvPowerSeries.Rescale
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.Ideal.Radical

/-!
# Crossing elements of multivariate power series

Let `ϖ` be a prime element of a domain `O`, let `i ≠ j` be two variables and `u` a unit of
`MvPowerSeries σ O`. For `d > 0` the **crossing element** `X i * X j + C (ϖ ^ d) * u` is
irreducible. Over a regular local ring `O` in finitely many variables it is therefore prime, since
`MvPowerSeries σ O` is then a regular local ring, hence factorial. For a complete discrete
valuation ring `O` with uniformiser `ϖ` this is BHHMS23, Lemma 3.3.1: the components of the
explicit tame deformation rings of small Hodge type are cut out by such elements.

Crossing ideals are compared through their coefficients: over a local domain, the ideals of the
crossing elements with `u₁` and `u₂` coincide exactly when the second element divides `u₁ - u₂`.
In particular the ideal determines the residue of `u`, and it is never the ideal of `X i`.

Suppose `MvPowerSeries σ O` is factorial, for instance when `O` is a regular local ring and `σ` is
finite. For units `u₁` and `u₂`, the minimal primes over the ideal of the product of the crossing
elements `X i * X j + C (ϖ ^ d) * u₁` and `X i * X j + C (ϖ ^ d) * u₂` are the two crossing
ideals. If these differ, for instance for units of different residues, the product cuts out a
hypersurface with two components, and its ideal is radical. If moreover `O` is a factorial
domain, the quotient by the product is torsion-free over `O` even without the assumption on the
ideals, hence flat when `O` is a discrete valuation ring. For instance, if `p = ϖ ^ d * v` and
`v`, `κ` and `κ - 1` are units of `O`, then `(x * y + p) * (x * y + κ * p)` is such a product, with
`u₁ = C v` and `u₂ = C (κ * v)`: these are units whose residues differ by the residue of the unit
`(κ - 1) * v`. Up to four further power series variables, this hypersurface is the middle
polynomial chart of the tame deformation rings of small Hodge type in BHHMS23, §4.2.

## Implementation notes

The proof needs neither completeness nor Weierstrass preparation. Suppose the crossing element
is `g * h` with neither factor a unit. Setting `X i` to zero turns the equation into
`g₀ * h₀ = C ϖ ^ d * u₀` with `u₀` a unit. As `C ϖ` is prime, `g₀` and `h₀` are associated to
powers of `C ϖ`, positive ones since `g` and `h` are not units. So modulo `ϖ` both `g` and `h`
are divisible by `X i`, while their product is `X i * X j`, which is not divisible by `X i ^ 2`.

## Main results

* `MvPowerSeries.irreducible_X_mul_X_add_C_pow_mul`: the crossing element is irreducible.
* `MvPowerSeries.prime_X_mul_X_add_C_pow_mul`: when `MvPowerSeries σ O` is factorial, for
  instance over a regular local ring in finitely many variables, the crossing element is prime.
* `MvPowerSeries.not_X_dvd_X_mul_X_add_C_pow_mul`: it is not divisible by `X i`, so its ideal
  is not `(X i)` (`MvPowerSeries.span_X_mul_X_add_C_pow_mul_ne_span_X`) and no multiple of `X i`
  is associated to it (`MvPowerSeries.not_associated_mul_X_of_associated_X_mul_X_add_C_pow_mul`).
* `MvPowerSeries.span_X_mul_X_add_C_pow_mul_eq_span_iff`: two crossing ideals coincide exactly
  when the second crossing element divides the difference of the two coefficients `u₁ - u₂`.
* `MvPowerSeries.span_X_mul_X_add_C_pow_mul_ne_span_of_residue_ne`: crossing elements whose
  coefficients have different residues generate different ideals.
* `MvPowerSeries.isRadical_span_X_mul_X_add_C_pow_mul_mul_X_mul_X_add_C_pow_mul` and
  `MvPowerSeries.minimalPrimes_span_X_mul_X_add_C_pow_mul_mul_X_mul_X_add_C_pow_mul`: when
  `MvPowerSeries σ O` is factorial, for instance over a regular local ring in finitely many
  variables, the minimal primes over the ideal of a product of two crossing elements are the two
  crossing ideals, and if these differ, this ideal is radical.
* `MvPowerSeries.not_X_mul_X_add_C_pow_mul_dvd_C`: over a factorial domain whose power
  series ring is factorial, for instance a regular local ring in finitely many variables, a
  crossing element divides no nonzero constant.
* `MvPowerSeries.isTorsionFree_quotient_span_X_mul_X_add_C_pow_mul_mul_X_mul_X_add_C_pow_mul`:
  under the same hypotheses, the quotient by a product of two crossing elements is torsion-free.

## References

* [BHHMS23] C. Breuil, F. Herzig, Y. Hu, S. Morra, B. Schraen, *Gelfand–Kirillov dimension and
  mod `p` cohomology for `GL₂`*, Invent. Math. 234 (2023), 1–128; arXiv:2009.03127v7,
  Lemma 3.3.1 and §4.2.
-/

public section

namespace MvPowerSeries

variable {σ O : Type*} [CommRing O]

open IsLocalRing

/-- A crossing element is not a unit: its constant coefficient is divisible by `ϖ`. -/
private theorem not_isUnit_X_mul_X_add_C_pow_mul {ϖ : O} (hϖ : ¬IsUnit ϖ) (i j : σ) {d : ℕ}
    (hd : 0 < d) (u : MvPowerSeries σ O) :
    ¬IsUnit (X i * X j + C (ϖ ^ d) * u) := by
  rw [isUnit_iff_constantCoeff]
  simp only [map_add, map_mul, constantCoeff_X, mul_zero, constantCoeff_C, zero_add]
  exact fun h ↦ hϖ ((isUnit_pow_iff hd.ne').1 (isUnit_of_mul_isUnit_left h))

/-- If a crossing element is `g * h` with `g` not a unit, then `ϖ` divides every coefficient of
`g` at an exponent omitting `i`. -/
private theorem dvd_coeff_of_eq_mul [IsDomain O] {ϖ : O} (hϖ : Prime ϖ) {i j : σ} {d : ℕ}
    {u : MvPowerSeries σ O} (hu : IsUnit u) {g h : MvPowerSeries σ O}
    (hgh : X i * X j + C (ϖ ^ d) * u = g * h) (hg : ¬IsUnit g) {t : σ →₀ ℕ} (ht : t i = 0) :
    ϖ ∣ coeff t g := by
  -- `e` sets the variable `i` to zero.
  set e := rescale (({i}ᶜ : Set σ).indicator (1 : σ → O))
  have hcoeff (f : MvPowerSeries σ O) {t : σ →₀ ℕ} (ht : t i = 0) : coeff t (e f) = coeff t f := by
    classical
    rw [coeff_rescale_indicator_compl]
    simp [ht]
  have he : e g * e h = C ϖ ^ d * e u := by
    rw [← map_mul, ← hgh, map_add, map_mul, map_mul, rescale_X, rescale_C, map_pow]
    simp
  -- `e g` divides `C ϖ ^ d`, so it is associated to a power of the prime `C ϖ`.
  obtain ⟨a, -, ha⟩ := (dvd_prime_pow (prime_C_iff.2 hϖ) d).1
    ⟨e h * (((hu.map e).unit⁻¹ : (MvPowerSeries σ O)ˣ) : MvPowerSeries σ O),
      by rw [← mul_assoc, he, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    refine hg (isUnit_iff_constantCoeff.2 ?_)
    have := isUnit_iff_constantCoeff.1 (associated_one_iff_isUnit.1 (pow_zero (C ϖ) ▸ ha))
    rwa [← coeff_zero_eq_constantCoeff_apply, hcoeff _ (zero_apply ..),
      coeff_zero_eq_constantCoeff_apply] at this
  rw [← hcoeff g ht]
  exact (C_dvd_iff_dvd_coeff _ _).1 ((dvd_pow_self _ ha0).trans ha.symm.dvd) t

/-- **Irreducible crossing** (BHHMS23, Lemma 3.3.1). For a prime `ϖ` of a domain `O`, distinct
variables `i ≠ j`, `d > 0` and a unit `u`, the crossing element `X i * X j + C (ϖ ^ d) * u` of
`MvPowerSeries σ O` is irreducible. -/
theorem irreducible_X_mul_X_add_C_pow_mul [IsDomain O] {ϖ : O} (hϖ : Prime ϖ) {i j : σ}
    (hij : i ≠ j) {d : ℕ} (hd : 0 < d) {u : MvPowerSeries σ O} (hu : IsUnit u) :
    Irreducible (X i * X j + C (ϖ ^ d) * u) := by
  classical
  let I : Ideal O := Ideal.span {ϖ}
  have : I.IsPrime := (Ideal.span_singleton_prime hϖ.ne_zero).2 hϖ
  let ρ : MvPowerSeries σ O →+* MvPowerSeries σ (O ⧸ I) := map (Ideal.Quotient.mk I)
  -- Modulo `ϖ`, a nonunit factor of the crossing element is divisible by `X i`.
  have hX (g h : MvPowerSeries σ O) (hgh : X i * X j + C (ϖ ^ d) * u = g * h)
      (hg : ¬IsUnit g) : X i ∣ ρ g := by
    refine X_dvd_iff.2 fun t ht ↦ ?_
    rw [coeff_map, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact dvd_coeff_of_eq_mul hϖ hu hgh hg ht
  refine irreducible_iff.2 ⟨not_isUnit_X_mul_X_add_C_pow_mul hϖ.not_isUnit i j hd u,
    fun g h hgh ↦ ?_⟩
  by_contra! H
  obtain ⟨a, ha⟩ := hX g h hgh H.1
  obtain ⟨b, hb⟩ := hX h g (hgh.trans (mul_comm g h)) H.2
  have hρ : ρ (X i * X j + C (ϖ ^ d) * u) = X i * X j := by
    have : Ideal.Quotient.mk I ϖ = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ϖ)
    simp [ρ, map_X, map_C, this, zero_pow hd.ne']
  have hdvd : (X i : MvPowerSeries σ (O ⧸ I)) ∣ X j :=
    ⟨a * b, mul_left_cancel₀ (nonZeroDivisors.ne_zero X_mem_nonZeroDivisors)
      (by rw [← hρ, hgh, map_mul, ha, hb]; ring)⟩
  have := X_dvd_iff.1 hdvd (Finsupp.single j 1) (by simp [hij])
  simp [coeff_X] at this

/-- **Prime crossing** (BHHMS23, Lemma 3.3.1, with primality). Over a domain `O` whose power
series ring `MvPowerSeries σ O` is factorial, for instance a regular local ring such as a discrete
valuation ring with uniformiser `ϖ` in finitely many variables, the crossing element
`X i * X j + C (ϖ ^ d) * u` is prime whenever `ϖ` is prime, `i ≠ j`, `d > 0` and `u` is a unit. -/
theorem prime_X_mul_X_add_C_pow_mul [IsDomain O] [UniqueFactorizationMonoid (MvPowerSeries σ O)]
    {ϖ : O} (hϖ : Prime ϖ) {i j : σ} (hij : i ≠ j) {d : ℕ} (hd : 0 < d) {u : MvPowerSeries σ O}
    (hu : IsUnit u) : Prime (X i * X j + C (ϖ ^ d) * u) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.1
    (irreducible_X_mul_X_add_C_pow_mul hϖ hij hd hu)

/-- Over a domain, for `ϖ ≠ 0` and a unit `u`, the variable `X i` does not divide the crossing
element `X i * X j + C (ϖ ^ d) * u`. -/
theorem not_X_dvd_X_mul_X_add_C_pow_mul [IsDomain O] {ϖ : O} (hϖ : ϖ ≠ 0) (i j : σ) (d : ℕ)
    {u : MvPowerSeries σ O} (hu : IsUnit u) : ¬X i ∣ X i * X j + C (ϖ ^ d) * u := by
  intro h
  have := X_dvd_iff.1 h 0 (zero_apply ..)
  rw [coeff_zero_eq_constantCoeff_apply] at this
  simp only [map_add, map_mul, constantCoeff_X, mul_zero, constantCoeff_C, zero_add] at this
  exact mul_ne_zero (pow_ne_zero d hϖ) (isUnit_iff_constantCoeff.1 hu).ne_zero this

/-- Over a domain, for `ϖ ≠ 0` and a unit `u`, the ideal of the crossing element
`X i * X j + C (ϖ ^ d) * u` is not the ideal of the variable `X i`. -/
theorem span_X_mul_X_add_C_pow_mul_ne_span_X [IsDomain O] {ϖ : O} (hϖ : ϖ ≠ 0) (i j : σ)
    (d : ℕ) {u : MvPowerSeries σ O} (hu : IsUnit u) :
    Ideal.span {X i * X j + C (ϖ ^ d) * u} ≠ Ideal.span {X i} := fun h ↦
  not_X_dvd_X_mul_X_add_C_pow_mul hϖ i j d hu
    (Ideal.mem_span_singleton.1 (h ▸ Ideal.mem_span_singleton_self _))

/-- Over a domain, for `ϖ ≠ 0` and a unit `u`, no multiple `g * X i` of a variable is associated
to an associate of the crossing element `X i * X j + C (ϖ ^ d) * u`. -/
theorem not_associated_mul_X_of_associated_X_mul_X_add_C_pow_mul [IsDomain O] {ϖ : O}
    (hϖ : ϖ ≠ 0) {i j : σ} {d : ℕ} {g u f : MvPowerSeries σ O} (hu : IsUnit u)
    (hf : Associated (X i * X j + C (ϖ ^ d) * u) f) : ¬Associated (g * X i) f := fun h ↦
  not_X_dvd_X_mul_X_add_C_pow_mul hϖ i j d hu ((dvd_mul_left _ _).trans (h.trans hf.symm).dvd)

/-- Over a local domain `O` with a prime `ϖ` and `d > 0`, the crossing elements
`X i * X j + C (ϖ ^ d) * u₁` and `X i * X j + C (ϖ ^ d) * u₂` generate the same ideal exactly
when the second divides `u₁ - u₂`. -/
theorem span_X_mul_X_add_C_pow_mul_eq_span_iff [IsDomain O] [IsLocalRing O] {ϖ : O}
    (hϖ : Prime ϖ) (i j : σ) {d : ℕ} (hd : 0 < d) (u₁ u₂ : MvPowerSeries σ O) :
    Ideal.span {X i * X j + C (ϖ ^ d) * u₁} = Ideal.span {X i * X j + C (ϖ ^ d) * u₂} ↔
      X i * X j + C (ϖ ^ d) * u₂ ∣ u₁ - u₂ := by
  rw [Ideal.span_singleton_eq_span_singleton]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.symm
    have hCϖ := prime_C_iff (σ := σ).2 hϖ
    -- `C ϖ` divides no variable, since `ϖ` is not a unit.
    have hXϖ (k : σ) : ¬C ϖ ∣ (X k : MvPowerSeries σ O) := fun hk ↦ by
      classical
      have := (C_dvd_iff_dvd_coeff _ _).1 hk (Finsupp.single k 1)
      simp only [coeff_X, ite_true] at this
      exact hϖ.not_isUnit (isUnit_of_dvd_one this)
    have hdiv : C ϖ ^ d ∣ X i * X j * ((v : MvPowerSeries σ O) - 1) :=
      ⟨u₁ - u₂ * v, by rw [← map_pow]; linear_combination hv⟩
    obtain ⟨w, hw⟩ := hCϖ.pow_dvd_of_dvd_mul_left d
      (fun h' ↦ (hCϖ.dvd_or_dvd h').elim (hXϖ i) (hXϖ j)) hdiv
    refine ⟨w, mul_left_cancel₀ (pow_ne_zero d ((map_ne_zero_iff C C_injective).2 hϖ.ne_zero)) ?_⟩
    simp only [map_pow] at hv ⊢
    linear_combination (-1 : MvPowerSeries σ O) * hv + (X i * X j + C ϖ ^ d * u₂) * hw
  · rintro ⟨w, hw⟩
    have hunit : IsUnit (1 + C (ϖ ^ d) * w) := by
      rw [isUnit_iff_constantCoeff, map_add, map_one, map_mul, constantCoeff_C, ← sub_neg_eq_add]
      refine isUnit_one_sub_self_of_mem_nonunits _ ?_
      rw [← mem_maximalIdeal, neg_mem_iff]
      exact Ideal.mul_mem_right _ _
        (Ideal.pow_mem_of_mem _ ((mem_maximalIdeal _).2 hϖ.not_isUnit) d hd)
    refine Associated.symm ⟨hunit.unit, ?_⟩
    rw [IsUnit.unit_spec]
    linear_combination (-C (ϖ ^ d) : MvPowerSeries σ O) * hw

/-- Over a local domain with a prime `ϖ` and `d > 0`, crossing elements
`X i * X j + C (ϖ ^ d) * u₁` and `X i * X j + C (ϖ ^ d) * u₂` whose coefficients `u₁`, `u₂` have
different residues generate different ideals. -/
theorem span_X_mul_X_add_C_pow_mul_ne_span_of_residue_ne [IsDomain O] [IsLocalRing O] {ϖ : O}
    (hϖ : Prime ϖ) (i j : σ) {d : ℕ} (hd : 0 < d) {u₁ u₂ : MvPowerSeries σ O}
    (h : residue _ u₁ ≠ residue _ u₂) :
    Ideal.span {X i * X j + C (ϖ ^ d) * u₁} ≠ Ideal.span {X i * X j + C (ϖ ^ d) * u₂} := by
  intro heq
  obtain ⟨w, hw⟩ := (span_X_mul_X_add_C_pow_mul_eq_span_iff hϖ i j hd u₁ u₂).1 heq
  refine h (sub_eq_zero.1 ?_)
  rw [← map_sub, residue_eq_zero_iff, hw]
  exact Ideal.mul_mem_right _ _
    ((mem_maximalIdeal _).2 (not_isUnit_X_mul_X_add_C_pow_mul hϖ.not_isUnit i j hd u₂))

/-! ### Products of two crossing elements -/

/-- **The crossing hypersurface is reduced.** Let `O` be a domain whose power series ring
`MvPowerSeries σ O` is factorial, for instance a regular local ring in finitely many variables, and
let `ϖ` be a prime of `O`. Let `i ≠ j`, `d > 0` and let `u₁`, `u₂` be units such that the crossing
elements `X i * X j + C (ϖ ^ d) * u₁` and `X i * X j + C (ϖ ^ d) * u₂` generate different ideals
(for instance, when `u₁` and `u₂` have different residues). Then the ideal of their product is
radical. -/
theorem isRadical_span_X_mul_X_add_C_pow_mul_mul_X_mul_X_add_C_pow_mul [IsDomain O]
    [UniqueFactorizationMonoid (MvPowerSeries σ O)] {ϖ : O} (hϖ : Prime ϖ) {i j : σ}
    (hij : i ≠ j) {d : ℕ} (hd : 0 < d) {u₁ u₂ : MvPowerSeries σ O} (hu₁ : IsUnit u₁)
    (hu₂ : IsUnit u₂)
    (h : Ideal.span {X i * X j + C (ϖ ^ d) * u₁} ≠ Ideal.span {X i * X j + C (ϖ ^ d) * u₂}) :
    (Ideal.span {(X i * X j + C (ϖ ^ d) * u₁) * (X i * X j + C (ϖ ^ d) * u₂)}).IsRadical :=
  Ideal.isRadical_span_singleton_mul (prime_X_mul_X_add_C_pow_mul hϖ hij hd hu₁)
    (prime_X_mul_X_add_C_pow_mul hϖ hij hd hu₂) (h ∘ Ideal.span_singleton_eq_span_singleton.2)

/-- **The crossing hypersurface has two components.** Let `O` be a domain whose power series ring
`MvPowerSeries σ O` is factorial, for instance a regular local ring in finitely many variables, and
let `ϖ` be a prime of `O`. Let `i ≠ j`, `d > 0` and let `u₁`, `u₂` be units. Then the minimal
primes over the ideal of the product of the crossing elements `X i * X j + C (ϖ ^ d) * u₁` and
`X i * X j + C (ϖ ^ d) * u₂` are exactly these two crossing ideals. When they are distinct, for
instance when `u₁` and `u₂` have different residues, the hypersurface has two components. -/
theorem minimalPrimes_span_X_mul_X_add_C_pow_mul_mul_X_mul_X_add_C_pow_mul [IsDomain O]
    [UniqueFactorizationMonoid (MvPowerSeries σ O)] {ϖ : O} (hϖ : Prime ϖ) {i j : σ}
    (hij : i ≠ j) {d : ℕ} (hd : 0 < d) {u₁ u₂ : MvPowerSeries σ O} (hu₁ : IsUnit u₁)
    (hu₂ : IsUnit u₂) :
    (Ideal.span {(X i * X j + C (ϖ ^ d) * u₁) * (X i * X j + C (ϖ ^ d) * u₂)}).minimalPrimes =
      {Ideal.span {X i * X j + C (ϖ ^ d) * u₁}, Ideal.span {X i * X j + C (ϖ ^ d) * u₂}} :=
  Ideal.minimalPrimes_span_singleton_mul (prime_X_mul_X_add_C_pow_mul hϖ hij hd hu₁)
    (prime_X_mul_X_add_C_pow_mul hϖ hij hd hu₂)

/-! ### Crossing elements over a factorial domain

Let `O` be a factorial domain whose power series ring `MvPowerSeries σ O` is factorial. This
holds for a regular local ring `O` in finitely many variables: `O` is then factorial
(`TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid`), and `MvPowerSeries σ O` is again a
regular local ring (`TauCeti.MvPowerSeries.isRegularLocalRing`), hence factorial. -/

section Factorial

variable [IsDomain O] [UniqueFactorizationMonoid O]
  [UniqueFactorizationMonoid (MvPowerSeries σ O)] {ϖ : O} {i j : σ} {d : ℕ}

/-- Let `O` be a factorial domain whose power series ring `MvPowerSeries σ O` is factorial,
for instance a regular local ring in finitely many variables, and let `ϖ` be a prime of `O`. For
`i ≠ j`, `d > 0` and a unit `u`, the crossing element `X i * X j + C (ϖ ^ d) * u` divides no
nonzero constant `C a`. -/
theorem not_X_mul_X_add_C_pow_mul_dvd_C (hϖ : Prime ϖ) (hij : i ≠ j) (hd : 0 < d)
    {u : MvPowerSeries σ O} (hu : IsUnit u) {a : O} (ha : a ≠ 0) :
    ¬X i * X j + C (ϖ ^ d) * u ∣ C a := by
  classical
  have hf := prime_X_mul_X_add_C_pow_mul hϖ hij hd hu
  revert ha
  -- Induct on the factorization of `a` in the factorial ring `O`.
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h ↦ (h rfl).elim
  | h₂ x hx => exact fun _ h ↦ hf.not_isUnit (isUnit_of_dvd_unit h (hx.map C))
  | h₃ a π ha hπ ih =>
    intro _ h
    rw [map_mul] at h
    refine (hf.dvd_or_dvd h).elim (fun hπf ↦ ?_) (ih ha)
    -- The crossing element would be associated to `C π`, so `π` would divide its constant
    -- coefficient `ϖ ^ d * constantCoeff u`, hence `ϖ`, as `constantCoeff u` is a unit.
    have hπC := prime_C_iff (σ := σ).2 hπ
    have hπf' := (hf.associated_of_dvd hπC hπf).symm.dvd
    have h0 : π ∣ ϖ ^ d * constantCoeff u := by
      simpa [coeff_zero_eq_constantCoeff_apply, -map_pow] using
        (C_dvd_iff_dvd_coeff _ _).1 hπf' 0
    have hπϖ : π ∣ ϖ := hπ.dvd_of_dvd_pow ((hu.map constantCoeff).dvd_mul_right.1 h0)
    -- Then `C π` divides `X i * X j`, hence a variable, which is absurd.
    have hXX : C π ∣ X i * X j := by
      have := dvd_sub hπf' (dvd_mul_of_dvd_left (map_dvd C (dvd_pow hπϖ hd.ne')) u)
      rwa [add_sub_cancel_right] at this
    obtain ⟨k, hk⟩ : ∃ k, C π ∣ (X k : MvPowerSeries σ O) :=
      (hπC.dvd_or_dvd hXX).elim (⟨i, ·⟩) (⟨j, ·⟩)
    have := (C_dvd_iff_dvd_coeff _ _).1 hk (Finsupp.single k 1)
    simp only [coeff_X, ite_true] at this
    exact hπ.not_isUnit (isUnit_of_dvd_one this)

/-- **The crossing hypersurface is torsion-free.** Let `O` be a factorial domain whose power
series ring `MvPowerSeries σ O` is factorial, for instance a regular local ring in finitely many
variables, and let `ϖ` be a prime of `O`. Let `i ≠ j`, `d > 0` and let `u₁`, `u₂` be units.
Then the quotient of `MvPowerSeries σ O` by
`(X i * X j + C (ϖ ^ d) * u₁) * (X i * X j + C (ϖ ^ d) * u₂)` is a torsion-free `O`-module.
Over a discrete valuation ring it is therefore flat (`Module.Flat` from `Module.IsTorsionFree` over
a Dedekind domain). -/
theorem isTorsionFree_quotient_span_X_mul_X_add_C_pow_mul_mul_X_mul_X_add_C_pow_mul
    (hϖ : Prime ϖ) (hij : i ≠ j) (hd : 0 < d) {u₁ u₂ : MvPowerSeries σ O} (hu₁ : IsUnit u₁)
    (hu₂ : IsUnit u₂) :
    Module.IsTorsionFree O (MvPowerSeries σ O ⧸
      Ideal.span {(X i * X j + C (ϖ ^ d) * u₁) * (X i * X j + C (ϖ ^ d) * u₂)}) :=
  -- `algebraMap O (MvPowerSeries σ O)` is `C` by definition.
  TauCeti.isTorsionFree_quotient_span_singleton_mul (prime_X_mul_X_add_C_pow_mul hϖ hij hd hu₁)
    (prime_X_mul_X_add_C_pow_mul hϖ hij hd hu₂)
    (fun _ ha ↦ not_X_mul_X_add_C_pow_mul_dvd_C hϖ hij hd hu₁ (nonZeroDivisors.ne_zero ha))
    (fun _ ha ↦ not_X_mul_X_add_C_pow_mul_dvd_C hϖ hij hd hu₂ (nonZeroDivisors.ne_zero ha))

end Factorial

end MvPowerSeries
