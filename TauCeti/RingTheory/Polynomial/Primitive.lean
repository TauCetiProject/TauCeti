/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# A divisor of the highest possible degree, and primitive polynomial comparisons

A polynomial divisible by a polynomial of at least its degree is the latter times a constant, and
the constant is a unit when the multiple is primitive
(`Polynomial.IsPrimitive.exists_eq_mul_C_unit_of_dvd_of_natDegree_le`). Reversal permutes the
coefficients and hence preserves primitivity. Together these facts compare primitive defining
polynomials after inversion of a root.

A polynomial with a unit leading coefficient is primitive
(`Polynomial.isPrimitive_of_isUnit_leadingCoeff`), and a primitive polynomial that is not a unit
has positive degree (`Polynomial.IsPrimitive.natDegree_pos_of_not_isUnit`).

A polynomial with two relatively prime coefficients is primitive
(`Polynomial.isPrimitive_of_isRelPrime_coeff`). A primitive polynomial whose leading coefficient
survives a specialization `φ` is relatively prime to any `q` for which the specializations are
coprime (`Polynomial.IsPrimitive.isRelPrime_of_isCoprime_map`): this certifies that two
multivariate polynomials have no common factor by checking a single one-variable specialization.

By Gauss's lemma, a polynomial over a GCD domain, primitive or not, is irreducible over the fraction
field exactly when it has positive degree and is not a product of two polynomials of positive degree
over the domain (`Polynomial.irreducible_map_algebraMap_iff_natDegree`). Irreducibility over the
fraction field does not change under an isomorphism of the coefficient domain
(`Polynomial.irreducible_map_map_ringEquiv_iff`).
-/

public section

open Polynomial

namespace Polynomial

/-- Every natural power of a primitive polynomial is primitive. -/
theorem IsPrimitive.pow {R : Type*} [CommRing R] [NormalizedGCDMonoid R] {p : R[X]}
    (hp : p.IsPrimitive) (n : ℕ) : (p ^ n).IsPrimitive := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [pow_succ] using ih.mul hp

/-- Reversal preserves primitivity, including for polynomials with zero constant term. -/
@[simp]
theorem isPrimitive_reverse_iff {R : Type*} [CommSemiring R] (p : R[X]) :
    p.reverse.IsPrimitive ↔ p.IsPrimitive := by
  simp only [Polynomial.IsPrimitive]
  constructor <;> intro h r hr <;> apply h r <;>
    rw [C_dvd_iff_dvd_coeff] at hr ⊢ <;> intro i
  · simpa only [coeff_reverse] using hr (revAt p.natDegree i)
  · simpa only [coeff_reverse, revAt_invol] using hr (revAt p.natDegree i)

/-- **A divisor of the highest possible degree is a constant multiple.** If `q ∣ p` and `p` has
degree at most that of `q`, then `p = q * C c` for the constant term `c` of the quotient, and the
leading coefficient of `p` is that of `q` times `c`. With `p` primitive in addition, `c` is a unit
(`Polynomial.IsPrimitive.exists_eq_mul_C_unit_of_dvd_of_natDegree_le`). -/
theorem exists_eq_mul_C_of_dvd_of_natDegree_le {R : Type*} [CommSemiring R]
    [NoZeroDivisors R] {p q : R[X]} (hdvd : q ∣ p) (hdeg : p.natDegree ≤ q.natDegree) :
    ∃ c : R, p = q * C c ∧ p.leadingCoeff = q.leadingCoeff * c := by
  obtain ⟨r, rfl⟩ := hdvd
  by_cases hq : q = 0
  · exact ⟨r.coeff 0, by simp [hq], by simp [hq]⟩
  by_cases hr : r = 0
  · exact ⟨0, by simp [hr], by simp [hr]⟩
  have hrdeg : r.natDegree = 0 := by
    rw [natDegree_mul hq hr] at hdeg
    omega
  refine ⟨r.coeff 0, by rw [← eq_C_of_natDegree_eq_zero hrdeg], ?_⟩
  conv_lhs => rw [eq_C_of_natDegree_eq_zero hrdeg]
  rw [leadingCoeff_mul, leadingCoeff_C]

/-- A primitive polynomial divisible by a polynomial of at least its degree
is the latter times a constant unit. -/
theorem IsPrimitive.exists_eq_mul_C_unit_of_dvd_of_natDegree_le
    {R : Type*} [CommSemiring R] [NoZeroDivisors R] {p q : R[X]} (hp : p.IsPrimitive)
    (hdvd : q ∣ p) (hdeg : p.natDegree ≤ q.natDegree) :
    ∃ u : Rˣ, p = q * C (u : R) := by
  nontriviality R
  obtain ⟨c, hc, -⟩ := exists_eq_mul_C_of_dvd_of_natDegree_le hdvd hdeg
  obtain ⟨u, hu⟩ := isPrimitive_iff_isUnit_of_C_dvd.mp (hc ▸ hp) c (dvd_mul_left (C c) q)
  exact ⟨u, by rw [hc, hu]⟩

/-- A polynomial with two relatively prime coefficients is primitive. -/
theorem isPrimitive_of_isRelPrime_coeff {R : Type*} [CommSemiring R] {p : R[X]} {i j : ℕ}
    (h : IsRelPrime (p.coeff i) (p.coeff j)) : p.IsPrimitive := fun r hr ↦
  h ((C_dvd_iff_dvd_coeff r p).1 hr i) ((C_dvd_iff_dvd_coeff r p).1 hr j)

/-- A polynomial whose leading coefficient is a unit is primitive. -/
theorem isPrimitive_of_isUnit_leadingCoeff {R : Type*} [CommSemiring R] {p : R[X]}
    (h : IsUnit p.leadingCoeff) : p.IsPrimitive := fun r hr ↦
  isUnit_of_dvd_unit ((C_dvd_iff_dvd_coeff r p).1 hr p.natDegree) h

/-- A primitive polynomial that is not a unit has positive degree: a primitive constant is a
unit. -/
theorem IsPrimitive.natDegree_pos_of_not_isUnit {R : Type*} [CommSemiring R] {p : R[X]}
    (hp : p.IsPrimitive) (hu : ¬IsUnit p) : 0 < p.natDegree := by
  refine Nat.pos_of_ne_zero fun h0 ↦ hu ?_
  rw [eq_C_of_natDegree_eq_zero h0] at hp ⊢
  exact isUnit_C.2 (isPrimitive_iff_isUnit_of_C_dvd.1 hp _ dvd_rfl)

/-- **Relative primality by specialization.** Let `p` be primitive and let `φ : R →+* S` keep its
leading coefficient nonzero. If the images of `p` and `q` under `φ` are coprime, then `p` and `q`
have no common divisor other than units. -/
theorem IsPrimitive.isRelPrime_of_isCoprime_map {R S : Type*} [CommSemiring R]
    [NoZeroDivisors R] [CommSemiring S] [NoZeroDivisors S] {p q : R[X]} (hp : p.IsPrimitive)
    (φ : R →+* S) (hφ : φ p.leadingCoeff ≠ 0) (h : IsCoprime (p.map φ) (q.map φ)) :
    IsRelPrime p q := by
  -- A common divisor `g` maps to a unit, so `g.map φ` is constant; as `φ` keeps the leading
  -- coefficient of `g` nonzero, `g` is constant too, and a unit by primitivity.
  intro g hgp hgq
  have hu : IsUnit (g.map φ) := h.isUnit_of_dvd' (map_dvd φ hgp) (map_dvd φ hgq)
  obtain ⟨r, rfl⟩ := hgp
  have hlc : φ g.leadingCoeff ≠ 0 := fun h0 ↦ hφ (by rw [leadingCoeff_mul, map_mul, h0, zero_mul])
  have hdeg : g.natDegree = 0 := by
    rw [← natDegree_map_of_leadingCoeff_ne_zero φ hlc]
    exact natDegree_eq_zero_of_isUnit hu
  rw [eq_C_of_natDegree_eq_zero hdeg] at hp ⊢
  exact (hp _ (dvd_mul_right _ _)).map C

/-- **Gauss's lemma without primitivity.** Over a GCD domain `R` with fraction field `K`, a
polynomial is irreducible in `K[X]` exactly when it has positive degree and in every factorization
over `R` one of the two factors is constant. -/
theorem irreducible_map_algebraMap_iff_natDegree {R K : Type*} [CommRing R] [IsGCDMonoid R]
    [Field K] [Algebra R K] [IsFractionRing R K] {f : R[X]} :
    Irreducible (f.map (algebraMap R K)) ↔
      0 < f.natDegree ∧ ∀ g h, f = g * h → g.natDegree = 0 ∨ h.natDegree = 0 := by
  have : IsDomain R := (IsFractionRing.injective R K).isDomain
  have hdeg (g : R[X]) : (g.map (algebraMap R K)).natDegree = g.natDegree :=
    natDegree_map_eq_of_injective (IsFractionRing.injective R K) g
  refine ⟨fun hf ↦ ⟨hdeg f ▸ hf.natDegree_pos, fun g h hgh ↦ ?_⟩, fun ⟨hpos, hf⟩ ↦ ?_⟩
  · exact (hf.isUnit_or_isUnit (by rw [hgh, Polynomial.map_mul])).imp
      (fun h ↦ hdeg _ ▸ natDegree_eq_zero_of_isUnit h)
      fun h ↦ hdeg _ ▸ natDegree_eq_zero_of_isUnit h
  · let _ : NormalizedGCDMonoid R := Classical.arbitrary _
    have hc : f.content ≠ 0 := content_eq_zero_iff.not.mpr (ne_zero_of_natDegree_gt hpos)
    have hunit {g : R[X]} (hg : g ∣ f.primPart) (h0 : g.natDegree = 0) : IsUnit g :=
      not_not.mp fun hu ↦
        ((isPrimitive_of_dvd f.isPrimitive_primPart hg).natDegree_pos_of_not_isUnit hu).ne' h0
    -- A factorization of the primitive part gives one of `f`, with the content in one factor.
    have hprim : Irreducible f.primPart := by
      refine ⟨fun h ↦ hpos.ne' (natDegree_primPart f ▸ natDegree_eq_zero_of_isUnit h),
        fun g h hgh ↦ ?_⟩
      refine (hf (C f.content * g) h (by
        rw [mul_assoc, ← hgh, ← f.eq_C_content_mul_primPart])).imp (fun h0 ↦ ?_) fun h0 ↦ ?_
      · exact hunit ⟨h, hgh⟩ (by rwa [natDegree_C_mul hc] at h0)
      · exact hunit ⟨g, by rw [hgh, mul_comm]⟩ h0
    rw [f.eq_C_content_mul_primPart, Polynomial.map_mul, map_C]
    exact (irreducible_isUnit_mul (isUnit_C.mpr (IsUnit.mk0 _ (by simpa using hc)))).mpr
      (f.isPrimitive_primPart.irreducible_iff_irreducible_map_fraction_map.mp hprim)

/-- Irreducibility over the fraction field is invariant under isomorphisms of the domain of
coefficients. -/
theorem irreducible_map_map_ringEquiv_iff {R S K L : Type*} [CommRing R] [CommRing S]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra S L] [IsFractionRing S L]
    (e : R ≃+* S) {f : R[X]} :
    Irreducible ((f.map (e : R →+* S)).map (algebraMap S L)) ↔
      Irreducible (f.map (algebraMap R K)) := by
  have h : (f.map (e : R →+* S)).map (algebraMap S L) =
      mapEquiv (IsFractionRing.ringEquivOfRingEquiv (K := K) (L := L) e)
        (f.map (algebraMap R K)) := by
    ext n
    simp
  rw [h, MulEquiv.irreducible_iff]

/-- A polynomial over a GCD domain is irreducible over the fraction field if it has an
irreducible specialization to a field that preserves its degree. -/
theorem irreducible_map_algebraMap_of_irreducible_map_of_leadingCoeff_ne_zero
    {R K k : Type*} [CommRing R] [IsGCDMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field k] (φ : R →+* k) {f : R[X]} (hlc : φ f.leadingCoeff ≠ 0)
    (hirr : Irreducible (f.map φ)) :
    Irreducible (f.map (algebraMap R K)) := by
  have : IsDomain R := (IsFractionRing.injective R K).isDomain
  refine irreducible_map_algebraMap_iff_natDegree.mpr
    ⟨hirr.natDegree_pos.trans_le natDegree_map_le, fun g h hgh ↦ ?_⟩
  rw [hgh, leadingCoeff_mul, map_mul, mul_ne_zero_iff] at hlc
  rw [← natDegree_map_of_leadingCoeff_ne_zero φ hlc.1,
    ← natDegree_map_of_leadingCoeff_ne_zero φ hlc.2]
  exact (hirr.isUnit_or_isUnit (by rw [hgh, Polynomial.map_mul])).imp
    natDegree_eq_zero_of_isUnit natDegree_eq_zero_of_isUnit

/-- A polynomial over a GCD domain that splits over its fraction field splits after
specialization to any field, even when the degree drops. -/
theorem Splits.map_of_isFractionRing {R K k : Type*} [CommRing R] [IsGCDMonoid R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field k] {f : R[X]}
    (hf : (f.map (algebraMap R K)).Splits) (φ : R →+* k) : (f.map φ).Splits := by
  have : IsDomain R := (IsFractionRing.injective R K).isDomain
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hd : f.natDegree ≤ 1
    · exact .of_natDegree_le_one (natDegree_map_le.trans hd)
    have hne : f ≠ 0 := by rintro rfl; simp at hd
    have hirr : ¬ Irreducible (f.map (algebraMap R K)) := fun h ↦ hd <| by
      simpa only [natDegree_map_eq_of_injective (IsFractionRing.injective R K)] using
        hf.natDegree_le_one_of_irreducible h
    rw [irreducible_map_algebraMap_iff_natDegree, and_iff_right (by omega)] at hirr
    push Not at hirr
    obtain ⟨g, h, rfl, hg, hh⟩ := hirr
    have hmap := (Polynomial.map_ne_zero_iff (IsFractionRing.injective R K)).mpr hne
    rw [natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)] at hn
    rw [Polynomial.map_mul]
    exact (ih g.natDegree (by omega) (hf.of_dvd hmap (map_dvd _ (dvd_mul_right g h))) rfl).mul
      (ih h.natDegree (by omega) (hf.of_dvd hmap (map_dvd _ (dvd_mul_left h g))) rfl)

end Polynomial
