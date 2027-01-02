/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.Int.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Primitive polynomial criteria, degree-bounded divisors, and fraction-ring irreducibility

This file collects general criteria and properties for primitive polynomials, degree-bounded
divisors, specialization of relative primality, and irreducibility over fraction rings:

- **Reflection and reversal**: `Polynomial.isPrimitive_reflect_iff` and
  `Polynomial.isPrimitive_reverse_iff` show that reflection and reversal preserve primitivity.
- **Primitivity and units**: a polynomial with two relatively prime coefficients
  (`Polynomial.isPrimitive_of_isRelPrime_coeff`), a unit coefficient
  (`Polynomial.isPrimitive_of_isUnit_coeff`), or a unit leading coefficient
  (`Polynomial.isPrimitive_of_isUnit_leadingCoeff`) is primitive. A primitive polynomial of degree
  zero is a unit (`Polynomial.IsPrimitive.isUnit_of_natDegree_eq_zero`), so a nonunit primitive
  polynomial has positive degree (`Polynomial.IsPrimitive.natDegree_pos_of_not_isUnit`).
- **Values and prime ideals**: an integer polynomial with no fixed prime divisor is primitive
  (`Polynomial.isPrimitive_of_forall_exists_not_dvd_eval`): it is enough that every prime fails to
  divide some value. A nonzero prime ideal of `R[X]` which meets the GCD domain `R` in zero contains
  a primitive polynomial (`Ideal.exists_isPrimitive_mem`).
- **Divisors of maximal degree**: if `q ∣ p` and `p.natDegree ≤ q.natDegree` over a semiring
  without zero divisors, then `p = q * C c` (`Polynomial.exists_eq_mul_C_of_dvd_of_natDegree_le`),
  with `c` a unit when `p` is primitive
  (`Polynomial.IsPrimitive.exists_eq_mul_C_unit_of_dvd_of_natDegree_le`).
- **Specialization**: for a primitive `p` whose leading coefficient survives `φ : R →+* S`,
  being a unit is preserved and reflected by `φ`
  (`Polynomial.IsPrimitive.isUnit_iff_isUnit_map_of_leadingCoeff_ne_zero`), and relative primality
  of the images `p.map φ`, `q.map φ` implies relative primality of `p` and `q`
  (`Polynomial.IsPrimitive.isRelPrime_of_isRelPrime_map`).
- **Irreducibility over fraction rings**: irreducibility over a fraction ring is invariant under
  isomorphisms of the coefficient ring (`Polynomial.irreducible_map_map_ringEquiv_iff`), and by
  Gauss's lemma over a GCD monoid `R`, a polynomial is irreducible over a fraction ring `K` iff
  it has positive degree and every factorization over `R` has a degree-zero factor
  (`Polynomial.irreducible_map_algebraMap_iff_natDegree`). Irreducibility over the fraction field
  descends from any field containing the domain
  (`Polynomial.irreducible_map_algebraMap_of_irreducible_map`).
- **Clearing denominators**: `Polynomial.exists_C_mul_eq_C_mul_prod_irreducible_map` factors a
  nonzero constant multiple into a constant and polynomials irreducible over the fraction field.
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

/-- A nonzero prime ideal of `R[X]` which meets the GCD domain `R` in zero contains a primitive
polynomial. -/
theorem _root_.Ideal.exists_isPrimitive_mem {R : Type*} [CommRing R] [NormalizedGCDMonoid R]
    {P : Ideal R[X]} [hP : P.IsPrime] (h0 : P ≠ ⊥) (hR : P.comap C = ⊥) :
    ∃ f ∈ P, f.IsPrimitive := by
  obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  refine ⟨g.primPart, ?_, g.isPrimitive_primPart⟩
  rw [g.eq_C_content_mul_primPart] at hg
  refine (hP.mem_or_mem hg).resolve_left fun hc ↦ hg0 (content_eq_zero_iff.mp ?_)
  rwa [← Ideal.mem_bot, ← hR, Ideal.mem_comap]

section Primitive

variable {R : Type*} [CommSemiring R]

/-- Reflection preserves primitivity for every index bound `n`. -/
@[simp]
theorem isPrimitive_reflect_iff (p : R[X]) (n : ℕ) :
    (p.reflect n).IsPrimitive ↔ p.IsPrimitive := by
  simp only [isPrimitive_iff_isUnit_of_C_dvd, C_dvd_iff_dvd_coeff]
  refine ⟨fun h r hr ↦ h r fun i ↦ ?_, fun h r hr ↦ h r fun i ↦ ?_⟩
  · simpa only [coeff_reflect] using hr (revAt n i)
  · simpa only [coeff_reflect, revAt_invol] using hr (revAt n i)

/-- Reversal preserves primitivity, including for polynomials with zero constant term. -/
@[simp]
theorem isPrimitive_reverse_iff (p : R[X]) :
    p.reverse.IsPrimitive ↔ p.IsPrimitive := by
  rw [reverse, isPrimitive_reflect_iff]

/-- A polynomial with two relatively prime coefficients is primitive. -/
theorem isPrimitive_of_isRelPrime_coeff {p : R[X]} {i j : ℕ}
    (h : IsRelPrime (p.coeff i) (p.coeff j)) : p.IsPrimitive := fun r hr ↦
  h ((C_dvd_iff_dvd_coeff r p).1 hr i) ((C_dvd_iff_dvd_coeff r p).1 hr j)

/-- A polynomial with a unit coefficient is primitive. -/
theorem isPrimitive_of_isUnit_coeff {p : R[X]} {i : ℕ}
    (h : IsUnit (p.coeff i)) : p.IsPrimitive :=
  isPrimitive_of_isRelPrime_coeff (j := i) h.isRelPrime_left

/-- A polynomial whose leading coefficient is a unit is primitive. -/
theorem isPrimitive_of_isUnit_leadingCoeff {p : R[X]}
    (h : IsUnit p.leadingCoeff) : p.IsPrimitive :=
  isPrimitive_of_isUnit_coeff (i := p.natDegree) (by rwa [← leadingCoeff])

/-- A primitive polynomial of degree zero is a unit. -/
theorem IsPrimitive.isUnit_of_natDegree_eq_zero {p : R[X]}
    (hp : p.IsPrimitive) (h0 : p.natDegree = 0) : IsUnit p := by
  rw [eq_C_of_natDegree_eq_zero h0] at hp ⊢
  exact isUnit_C.2 (isPrimitive_iff_isUnit_of_C_dvd.1 hp _ dvd_rfl)

/-- A primitive polynomial that is not a unit has positive degree. -/
theorem IsPrimitive.natDegree_pos_of_not_isUnit {p : R[X]}
    (hp : p.IsPrimitive) (hu : ¬IsUnit p) : 0 < p.natDegree :=
  Nat.pos_of_ne_zero fun h0 ↦ hu (hp.isUnit_of_natDegree_eq_zero h0)

end Primitive

/-- An integer polynomial with no fixed prime divisor is primitive: a constant `r` dividing it
divides every value, so a prime factor of a nonunit `r` would be a fixed prime divisor. -/
theorem isPrimitive_of_forall_exists_not_dvd_eval {f : ℤ[X]}
    (h : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬(p : ℤ) ∣ f.eval n) : f.IsPrimitive := by
  refine isPrimitive_iff_isUnit_of_C_dvd.2 fun r hr ↦ ?_
  by_contra hu
  obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd fun h ↦ hu (Int.isUnit_iff_natAbs_eq.2 h)
  obtain ⟨n, hn⟩ := h p hp
  exact hn ((Int.natCast_dvd.2 hpr).trans (by simpa only [eval_C] using eval_dvd (x := n) hr))

section Divisors

/-- **A divisor of the highest possible degree is a constant multiple.** If `q ∣ p` and `p` has
degree at most that of `q`, then `p = q * C c` for some `c : R`. With `p` primitive in addition,
`c` is a unit (`Polynomial.IsPrimitive.exists_eq_mul_C_unit_of_dvd_of_natDegree_le`). -/
theorem exists_eq_mul_C_of_dvd_of_natDegree_le {R : Type*} [Semiring R] [NoZeroDivisors R]
    {p q : R[X]} (hdvd : q ∣ p) (hdeg : p.natDegree ≤ q.natDegree) :
    ∃ c : R, p = q * C c := by
  obtain ⟨r, rfl⟩ := hdvd
  by_cases hq : q = 0
  · exact ⟨0, by simp [hq]⟩
  by_cases hr : r = 0
  · exact ⟨0, by simp [hr]⟩
  have hrdeg : r.natDegree = 0 := by
    rw [natDegree_mul hq hr] at hdeg
    omega
  exact ⟨r.coeff 0, by rw [← eq_C_of_natDegree_eq_zero hrdeg]⟩

/-- A primitive polynomial divisible by a polynomial of at least its degree
is the latter times a constant unit. -/
theorem IsPrimitive.exists_eq_mul_C_unit_of_dvd_of_natDegree_le
    {R : Type*} [CommSemiring R] [NoZeroDivisors R] {p q : R[X]} (hp : p.IsPrimitive)
    (hdvd : q ∣ p) (hdeg : p.natDegree ≤ q.natDegree) :
    ∃ u : Rˣ, p = q * C (u : R) := by
  obtain ⟨c, hc⟩ := exists_eq_mul_C_of_dvd_of_natDegree_le hdvd hdeg
  obtain ⟨u, rfl⟩ := isPrimitive_iff_isUnit_of_C_dvd.mp (hc ▸ hp) c (dvd_mul_left (C c) q)
  exact ⟨u, hc⟩

end Divisors

section Specialization

variable {R S : Type*} [CommSemiring R] [Semiring S] [NoZeroDivisors S]

/-- A primitive polynomial whose leading coefficient is not annihilated by `φ : R →+* S` is a unit
iff its image under `φ` is a unit. -/
theorem IsPrimitive.isUnit_iff_isUnit_map_of_leadingCoeff_ne_zero {p : R[X]} (hp : p.IsPrimitive)
    {φ : R →+* S} (hφ : φ p.leadingCoeff ≠ 0) : IsUnit p ↔ IsUnit (p.map φ) := by
  refine ⟨(mapRingHom φ).isUnit_map, fun hu ↦ hp.isUnit_of_natDegree_eq_zero ?_⟩
  rw [← natDegree_map_of_leadingCoeff_ne_zero φ hφ]
  exact natDegree_eq_zero_of_isUnit hu

/-- **Relative primality by specialization.** Let `p` be primitive and let `φ : R →+* S` keep its
leading coefficient nonzero. If the images of `p` and `q` under `φ` are relatively prime, then `p`
and `q` are relatively prime. -/
theorem IsPrimitive.isRelPrime_of_isRelPrime_map [NoZeroDivisors R] {p q : R[X]}
    (hp : p.IsPrimitive) (φ : R →+* S) (hφ : φ p.leadingCoeff ≠ 0)
    (h : IsRelPrime (p.map φ) (q.map φ)) : IsRelPrime p q := by
  -- As `φ` keeps the leading coefficient of `p` nonzero, it keeps that of a common divisor `g`
  -- nonzero, so the primitive polynomial `g` is a unit because its image is.
  intro g hgp hgq
  have hlc : φ g.leadingCoeff ≠ 0 := by
    obtain ⟨r, rfl⟩ := hgp
    exact fun h0 ↦ hφ (by rw [leadingCoeff_mul, map_mul, h0, zero_mul])
  exact ((isPrimitive_of_dvd hp hgp).isUnit_iff_isUnit_map_of_leadingCoeff_ne_zero hlc).mpr
    (h (map_dvd φ hgp) (map_dvd φ hgq))

end Specialization

section FractionRing

/-- If a polynomial becomes irreducible under an embedding of its coefficient ring into a field,
it is irreducible over the fraction field of the coefficient ring. -/
theorem irreducible_map_algebraMap_of_irreducible_map {R K L : Type*} [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Field L] {j : R →+* L} (hj : Function.Injective j)
    {f : R[X]} (h : Irreducible (f.map j)) : Irreducible (f.map (algebraMap R K)) := by
  let ψ : K →+* L := IsFractionRing.lift hj
  have he : ψ.comp (algebraMap R K) = j := RingHom.ext (IsFractionRing.lift_algebraMap hj)
  have hψ : Irreducible ((f.map (algebraMap R K)).map ψ) := by
    rwa [Polynomial.map_map, he]
  have h0 := (Polynomial.map_ne_zero_iff ψ.injective).1 hψ.ne_zero
  exact ((isPrimitive_iff_ne_zero _).2 h0).irreducible_of_irreducible_map_of_injective
    ψ.injective hψ

/-- Irreducibility over the fraction ring is invariant under isomorphisms of the ring of
coefficients. -/
theorem irreducible_map_map_ringEquiv_iff {R S K L : Type*} [CommRing R] [CommRing S]
    [CommRing K] [Algebra R K] [IsFractionRing R K]
    [CommRing L] [Algebra S L] [IsFractionRing S L]
    (e : R ≃+* S) {f : R[X]} :
    Irreducible ((f.map (e : R →+* S)).map (algebraMap S L)) ↔
      Irreducible (f.map (algebraMap R K)) := by
  have h : (f.map (e : R →+* S)).map (algebraMap S L) =
      mapEquiv (IsFractionRing.ringEquivOfRingEquiv (K := K) (L := L) e)
        (f.map (algebraMap R K)) := by
    ext n
    simp
  rw [h, MulEquiv.irreducible_iff]

/-- **Gauss's lemma without primitivity.** Over a commutative GCD monoid `R` with fraction ring
`K`, a polynomial is irreducible in `K[X]` exactly when it has positive degree and in every
factorization over `R` one of the two factors has degree zero. -/
theorem irreducible_map_algebraMap_iff_natDegree {R K : Type*} [CommRing R] [IsGCDMonoid R]
    [CommRing K] [Algebra R K] [IsFractionRing R K] {f : R[X]} :
    Irreducible (f.map (algebraMap R K)) ↔
      0 < f.natDegree ∧ ∀ g h, f = g * h → g.natDegree = 0 ∨ h.natDegree = 0 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton K := subsingleton_of_zero_eq_one <| by
      rw [← map_zero (algebraMap R K), ← map_one (algebraMap R K), Subsingleton.elim (0 : R) 1]
    simp [Subsingleton.elim f 0]
  let _ : NormalizedGCDMonoid R := Classical.arbitrary _
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  have hK : Irreducible (f.map (algebraMap R K)) ↔
      Irreducible (f.map (algebraMap R (FractionRing R))) := by
    simpa using (irreducible_map_map_ringEquiv_iff (K := K) (L := FractionRing R)
      (RingEquiv.refl R) (f := f)).symm
  rw [hK]
  have hdeg (g : R[X]) : (g.map (algebraMap R (FractionRing R))).natDegree = g.natDegree :=
    natDegree_map_eq_of_injective (IsFractionRing.injective R (FractionRing R)) g
  refine ⟨fun hf ↦ ⟨hdeg f ▸ hf.natDegree_pos, fun g h hgh ↦ ?_⟩, fun ⟨hpos, hf⟩ ↦ ?_⟩
  · exact (hf.isUnit_or_isUnit (by rw [hgh, Polynomial.map_mul])).imp
      (fun h ↦ hdeg _ ▸ natDegree_eq_zero_of_isUnit h)
      fun h ↦ hdeg _ ▸ natDegree_eq_zero_of_isUnit h
  · have hc : f.content ≠ 0 := content_eq_zero_iff.not.mpr (ne_zero_of_natDegree_gt hpos)
    -- A factorization of the primitive part gives one of `f`, with the content in one factor.
    have hprim : Irreducible f.primPart := by
      refine ⟨fun h ↦ hpos.ne' (natDegree_primPart f ▸ natDegree_eq_zero_of_isUnit h),
        fun g h hgh ↦ ?_⟩
      refine (hf (C f.content * g) h (by
        rw [mul_assoc, ← hgh, ← f.eq_C_content_mul_primPart])).imp (fun h0 ↦ ?_) fun h0 ↦ ?_
      · exact (isPrimitive_of_dvd f.isPrimitive_primPart ⟨h, hgh⟩).isUnit_of_natDegree_eq_zero
          (by rwa [natDegree_C_mul hc] at h0)
      · exact (isPrimitive_of_dvd f.isPrimitive_primPart ⟨g, by rw [hgh, mul_comm]⟩)
          |>.isUnit_of_natDegree_eq_zero h0
    rw [f.eq_C_content_mul_primPart, Polynomial.map_mul, map_C]
    exact (irreducible_isUnit_mul (isUnit_C.mpr (IsUnit.mk0 _ (by simpa using hc)))).mpr
      (f.isPrimitive_primPart.irreducible_iff_irreducible_map_fraction_map.mp hprim)

/-- **Factorization over the fraction field, without denominators.** Over any domain `D` with
fraction field `K`, every polynomial has a multiple by a nonzero constant that is a constant times a
product of polynomials over `D` irreducible over `K`. The zero polynomial is included by taking the
second constant zero. -/
theorem exists_C_mul_eq_C_mul_prod_irreducible_map {D : Type*} [CommRing D]
    (K : Type*) [Field K] [Algebra D K]
    [IsFractionRing D K] (f : D[X]) :
    ∃ (b c : D) (s : Multiset D[X]), b ≠ 0 ∧ (∀ q ∈ s, Irreducible (q.map (algebraMap D K))) ∧
      C b * f = C c * s.prod := by
  classical
  have hinj : Function.Injective (algebraMap D K) := IsFractionRing.injective D K
  have : IsDomain D := hinj.isDomain
  have key (N : Multiset K[X]) (hN : ∀ p ∈ N, Irreducible p) : ∃ (b : D) (s : Multiset D[X]),
      b ≠ 0 ∧ (∀ q ∈ s, Irreducible (q.map (algebraMap D K))) ∧
        s.prod.map (algebraMap D K) = C (algebraMap D K b) * N.prod := by
    induction N using Multiset.induction_on with
    | empty => exact ⟨1, 0, one_ne_zero, by simp, by simp⟩
    | cons p N ih =>
      rw [Multiset.forall_mem_cons] at hN
      obtain ⟨b, s, hb, hs, h⟩ := ih hN.2
      obtain ⟨d, hd, hdp⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors D) p
      have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
      rw [algebra_compatible_smul K, smul_eq_C_mul] at hdp
      refine ⟨d * b, IsLocalization.integerNormalization (nonZeroDivisors D) p ::ₘ s,
        mul_ne_zero hd0 hb, Multiset.forall_mem_cons.mpr ⟨?_, hs⟩, ?_⟩
      · rw [hdp]
        exact (irreducible_isUnit_mul (isUnit_C.mpr ((map_ne_zero_iff _ hinj).mpr hd0).isUnit)).mpr
          hN.1
      · rw [Multiset.prod_cons, Multiset.prod_cons, Polynomial.map_mul, hdp, h, map_mul, C_mul,
          mul_mul_mul_comm]
  by_cases hf : f = 0
  · exact ⟨1, 0, 0, one_ne_zero, by simp, by simp [hf]⟩
  obtain ⟨b, s, hb, hs, h⟩ := key
    (UniqueFactorizationMonoid.normalizedFactors (f.map (algebraMap D K)))
    fun p hp ↦ UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp
  refine ⟨b, f.leadingCoeff, s, hb, hs, Polynomial.map_injective _ hinj ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, h, mul_left_comm,
    ← leadingCoeff_map_of_injective hinj, leadingCoeff_mul_prod_normalizedFactors]

end FractionRing

end Polynomial
