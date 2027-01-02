/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.RingTheory.DedekindDomain.SInteger.Basic
import TauCeti.RingTheory.Ideal.CoprimeCoset

/-!
# Reduction of locally integral elements modulo an ideal

Let `R` be a Dedekind domain with fraction field `K` and `I` an ideal. An element of `K`
integral at every prime dividing `I` admits a denominator congruent to one modulo `I`.
Its numerator therefore has a well-defined residue class modulo `I`.

`Ideal.sIntegerToQuotient` packages this reduction as a surjective ring homomorphism from
Mathlib's ring of `S`-integers, where `S` is the complement of the primes dividing `I`,
to `R ⧸ I`. Its kernel is the extension of `I`. Its restriction to units enters the
ray-class exact sequence, without imposing a number-field or finite-residue-ring hypothesis.

Local integrality makes the denominator ideal coprime to `I`.
The construction includes the unit ideal, where the
residue ring is the zero ring. The numerator construction generalizes the existing
`TauCeti.GlobalNumberFields.residueHom` for number-field moduli.

The same denominators describe the quotients of the ring of `S`-integers for an arbitrary set `S`
of primes: `R` maps onto its quotients by nonzero ideals
(`IsDedekindDomain.quotientMk_comp_algebraMap_integer_surjective`). So if `R` has finite quotients,
then so does `S.integer K` (`IsDedekindDomain.hasFiniteQuotients_integer`).

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
* S. Lang, *Algebraic Number Theory*, Chapter VI, §1.
-/

public section
noncomputable section

open IsDedekindDomain

namespace Ideal

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- An element integral at the primes dividing `I` has a denominator congruent to one
modulo `I`. The numerator and denominator need not be globally invertible. -/
theorem exists_algebraMap_eq_mul_and_sub_one_mem_of_valuation_le_one (I : Ideal R) {x : K}
    (hx : ∀ v : HeightOneSpectrum R, v.asIdeal ∣ I → v.valuation K x ≤ 1) :
    ∃ a b : R, b - 1 ∈ I ∧ algebraMap R K a = algebraMap R K b * x := by
  have hcop : IsCoprime (Algebra.denIdeal K x) I := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra h
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ h
    have hden : Algebra.denIdeal K x ≤ P := le_sup_left.trans hle
    have hP0 : P ≠ ⊥ := fun h0 ↦
      Algebra.denIdeal_ne_bot K (nonZeroDivisors R) x (le_bot_iff.mp (h0 ▸ hden))
    let v : HeightOneSpectrum R := ⟨P, hP.isPrime, hP0⟩
    exact denIdeal_not_le K (hx v (Ideal.dvd_iff_le.mpr (le_sup_right.trans hle))) hden
  obtain ⟨b, hb, hbI⟩ := Ideal.isCoprime_iff_exists_mem_and_sub_one_mem.mp hcop
  obtain ⟨a, ha⟩ := (Algebra.mem_denIdeal_iff K).mp hb
  exact ⟨a, b, hbI, ha.symm⟩

/-- Every fraction that is a unit at all primes dividing `I` is a quotient of two elements of
`R` whose images in `K` are also units at all primes dividing `I`. -/
theorem exists_unit_eq_mul (I : Ideal R)
    (x : ({v : HeightOneSpectrum R | v.asIdeal ∣ I}ᶜ).unit K) :
    ∃ (a b : R) (xa xb : ({v : HeightOneSpectrum R | v.asIdeal ∣ I}ᶜ).unit K),
      algebraMap R K a = ((xa : Kˣ) : K) ∧ algebraMap R K b = ((xb : Kˣ) : K) ∧
        xa = xb * x := by
  obtain ⟨a, b, hb, hab⟩ :=
    I.exists_algebraMap_eq_mul_and_sub_one_mem_of_valuation_le_one
      (fun v hv ↦ (x.property v (by simpa using hv)).le)
  by_cases hb0 : b = 0
  · have htop : I = ⊤ := by
      rw [hb0, zero_sub] at hb
      exact Ideal.eq_top_of_isUnit_mem _ (by simpa using I.neg_mem hb) isUnit_one
    obtain ⟨p, q, hq, hpq⟩ := IsFractionRing.div_surjective (A := R) ((x : Kˣ) : K)
    have hq0 : algebraMap R K q ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero hq)
    have hpqx : algebraMap R K p = algebraMap R K q * ((x : Kˣ) : K) := by
      rw [← hpq, mul_div_cancel₀ _ hq0]
    have hp0 : algebraMap R K p ≠ 0 := by
      rw [hpqx]
      exact mul_ne_zero hq0 (x : Kˣ).ne_zero
    have hmem_all (y : Kˣ) : y ∈ ({v : HeightOneSpectrum R | v.asIdeal ∣ I}ᶜ).unit K :=
      fun v hv ↦ absurd (top_le_iff.mp (Ideal.le_of_dvd (htop ▸ (by simpa using hv))))
        v.isPrime.ne_top
    refine ⟨p, q, ⟨Units.mk0 _ hp0, hmem_all _⟩, ⟨Units.mk0 _ hq0, hmem_all _⟩, rfl, rfl,
      Subtype.ext (Units.ext hpqx)⟩
  · have hxb0 : algebraMap R K b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb0
    let xb_u : Kˣ := Units.mk0 (algebraMap R K b) hxb0
    have hxb : xb_u ∈ ({v : HeightOneSpectrum R | v.asIdeal ∣ I}ᶜ).unit K := by
      intro v hv
      have hv' : v.asIdeal ∣ I := by simpa using hv
      rw [Units.val_mk0, v.valuation_of_algebraMap]
      refine v.intValuation_eq_one_iff.mpr fun hbv ↦ v.isPrime.ne_top ?_
      have h1 : (1 : R) ∈ v.asIdeal := by
        have hsub : b - 1 ∈ v.asIdeal := Ideal.le_of_dvd hv' hb
        simpa using v.asIdeal.sub_mem hbv hsub
      exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
    have hxa0 : algebraMap R K a ≠ 0 := by
      rw [hab]
      exact mul_ne_zero hxb0 (x : Kˣ).ne_zero
    let xa_u : Kˣ := Units.mk0 (algebraMap R K a) hxa0
    have hxeq : xa_u = xb_u * (x : Kˣ) := Units.ext hab
    exact ⟨a, b, ⟨xa_u, hxeq ▸ mul_mem hxb x.property⟩, ⟨xb_u, hxb⟩, rfl, rfl, Subtype.ext hxeq⟩

private def sIntegerResidue (I : Ideal R)
    (x : ({v : HeightOneSpectrum R | v.asIdeal ∣ I}ᶜ).integer K) : R ⧸ I :=
  Ideal.Quotient.mk I (I.exists_algebraMap_eq_mul_and_sub_one_mem_of_valuation_le_one
    (fun v hv ↦ x.property v (by simpa using hv))).choose

private theorem exists_sIntegerResidue_eq (I : Ideal R)
    (x : ({v : HeightOneSpectrum R | v.asIdeal ∣ I}ᶜ).integer K) :
    ∃ a b : R, b - 1 ∈ I ∧ algebraMap R K a = algebraMap R K b * (x : K) ∧
      sIntegerResidue I x = Ideal.Quotient.mk I a := by
  obtain ⟨b, hb, hab⟩ := (I.exists_algebraMap_eq_mul_and_sub_one_mem_of_valuation_le_one
    (fun v hv ↦ x.property v (by simpa using hv))).choose_spec
  exact ⟨_, b, hb, hab, rfl⟩

private theorem sIntegerResidue_eq (I : Ideal R)
    (x : ({v : HeightOneSpectrum R | v.asIdeal ∣ I}ᶜ).integer K) {a b : R}
    (hb : b - 1 ∈ I) (hab : algebraMap R K a = algebraMap R K b * (x : K)) :
    sIntegerResidue I x = Ideal.Quotient.mk I a := by
  obtain ⟨a', b', hb', hab', hr⟩ := exists_sIntegerResidue_eq I x
  have hmk {y : R} (hy : y - 1 ∈ I) : Ideal.Quotient.mk I y = 1 :=
    (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr hy
  have key : a * b' = a' * b :=
    IsFractionRing.injective R K (by rw [map_mul, map_mul, hab, hab']; ring)
  have h := congrArg (Ideal.Quotient.mk I) key
  rw [map_mul, map_mul, hmk hb, hmk hb', mul_one, mul_one] at h
  exact hr.trans h.symm

/-- Reduction modulo `I` on the ring of fraction-field elements integral at all primes
dividing `I`. Its kernel is the extension of `I` to that ring. -/
def sIntegerToQuotient (I : Ideal R) :
    ({v : HeightOneSpectrum R | v.asIdeal ∣ I}ᶜ).integer K →+* R ⧸ I where
  toFun := sIntegerResidue I
  map_zero' := by
    rw [sIntegerResidue_eq I 0 (a := 0) (b := 1) (by simp) (by simp), map_zero]
  map_one' := by
    rw [sIntegerResidue_eq I 1 (a := 1) (b := 1) (by simp) (by simp), map_one]
  map_add' x y := by
    obtain ⟨a, b, hb, hab, hr⟩ := exists_sIntegerResidue_eq I x
    obtain ⟨c, d, hd, hcd, hs⟩ := exists_sIntegerResidue_eq I y
    have hbd : b * d - 1 ∈ I := by
      simpa using I.mul_sub_mul_mem hb hd
    rw [sIntegerResidue_eq I (x + y) (a := a * d + c * b) (b := b * d) hbd
      (by simp only [map_add, map_mul, Subalgebra.coe_add, hab, hcd]; ring),
      map_add, map_mul, map_mul, ← hr, ← hs]
    have hbm : Ideal.Quotient.mk I b = 1 :=
      (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr hb
    have hdm : Ideal.Quotient.mk I d = 1 :=
      (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr hd
    simp [hbm, hdm]
  map_mul' x y := by
    obtain ⟨a, b, hb, hab, hr⟩ := exists_sIntegerResidue_eq I x
    obtain ⟨c, d, hd, hcd, hs⟩ := exists_sIntegerResidue_eq I y
    have hbd : b * d - 1 ∈ I := by
      simpa using I.mul_sub_mul_mem hb hd
    rw [sIntegerResidue_eq I (x * y) (a := a * c) (b := b * d) hbd
      (by simp only [map_mul, Subalgebra.coe_mul, hab, hcd]; ring), map_mul, hr, hs]

/-- Any denominator congruent to one computes the reduction. -/
theorem sIntegerToQuotient_eq (I : Ideal R)
    (x : ({v : HeightOneSpectrum R | v.asIdeal ∣ I}ᶜ).integer K) {a b : R}
    (hb : b - 1 ∈ I) (hab : algebraMap R K a = algebraMap R K b * (x : K)) :
    I.sIntegerToQuotient x = Ideal.Quotient.mk I a :=
  sIntegerResidue_eq I x hb hab

/-- On elements of the base ring, reduction is the ordinary quotient map. -/
@[simp]
theorem sIntegerToQuotient_algebraMap (I : Ideal R) (a : R) :
    I.sIntegerToQuotient (algebraMap R
      (({v : HeightOneSpectrum R | v.asIdeal ∣ I}ᶜ).integer K) a) = Ideal.Quotient.mk I a :=
  I.sIntegerToQuotient_eq _ (b := 1) (by simp) (by simp)

/-- Reduction from the locally integral ring onto the residue ring is surjective. -/
theorem sIntegerToQuotient_surjective (I : Ideal R) :
    Function.Surjective (I.sIntegerToQuotient (K := K)) := by
  intro y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨algebraMap R _ a, I.sIntegerToQuotient_algebraMap a⟩

/-- The kernel of reduction is precisely the extension of the ideal. -/
@[simp]
theorem ker_sIntegerToQuotient (I : Ideal R) :
    RingHom.ker (I.sIntegerToQuotient (K := K)) = Ideal.map
      (algebraMap R (({v : HeightOneSpectrum R | v.asIdeal ∣ I}ᶜ).integer K)) I := by
  have hcomap : Ideal.comap
      (algebraMap R (({v : HeightOneSpectrum R | v.asIdeal ∣ I}ᶜ).integer K))
      (RingHom.ker (I.sIntegerToQuotient (K := K))) = I := by
    ext a
    simp only [Ideal.mem_comap, RingHom.mem_ker, sIntegerToQuotient_algebraMap,
      Ideal.Quotient.eq_zero_iff_mem]
  rw [← integer_map_comap_eq K _ (RingHom.ker (I.sIntegerToQuotient (K := K))), hcomap]

/-- Every residue unit lifts to a unit of the locally integral ring.
The lift need not be a unit of the base ring. -/
theorem units_map_sIntegerToQuotient_surjective (I : Ideal R) :
    Function.Surjective (Units.map (I.sIntegerToQuotient (K := K)).toMonoidHom) := by
  by_cases hI : I = ⊤
  · subst I
    exact Function.surjective_to_subsingleton _
  let : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  intro u
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u : R ⧸ I)
  have ha0 : a ≠ 0 := fun h ↦ u.ne_zero (by rw [← ha, h, map_zero])
  have haK : algebraMap R K a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha0
  have hav (v : HeightOneSpectrum R) (hv : v.asIdeal ∣ I) :
      v.valuation K (algebraMap R K a) = 1 := by
    let : v.asIdeal.IsMaximal := v.isMaximal
    have hu : IsUnit (Ideal.Quotient.mk v.asIdeal a) := by
      rw [← Ideal.Quotient.factor_mk (Ideal.le_of_dvd hv), ha]
      exact u.isUnit.map (Ideal.Quotient.factor (Ideal.le_of_dvd hv))
    exact v.valuation_eq_one_iff_notMem.mpr
      (fun h ↦ hu.ne_zero (Ideal.Quotient.eq_zero_iff_mem.mpr h))
  let z : ({v : HeightOneSpectrum R | v.asIdeal ∣ I}ᶜ).unit K :=
    ⟨Units.mk0 _ haK, fun v hv ↦ hav v (by simpa using hv)⟩
  refine ⟨Set.unitEquivUnitsInteger _ K z, Units.ext ?_⟩
  simp only [Units.coe_map]
  exact (I.sIntegerToQuotient_eq _ (b := 1) (by simp) (by simp [z])).trans ha

end Ideal

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (S : Set (HeightOneSpectrum R))

/-- **`R` maps onto the proper quotients of the ring of `S`-integers**: for a nonzero ideal `J` of
`S.integer K`, every element of `S.integer K ⧸ J` is represented by an element of `R`. -/
theorem quotientMk_comp_algebraMap_integer_surjective {J : Ideal (S.integer K)} (hJ : J ≠ ⊥) :
    Function.Surjective ((Ideal.Quotient.mk J).comp (algebraMap R (S.integer K))) := by
  set f := algebraMap R (S.integer K)
  -- no prime of `S` contains `J ∩ R`: it could be cancelled, as it generates the unit ideal
  have hS (v : HeightOneSpectrum R) (hv : v ∈ S) : ¬ v.asIdeal ∣ J.comap f := fun ⟨L, hL⟩ ↦ by
    have hLJ : L ≤ J.comap f := by
      rw [← Ideal.map_le_iff_le_comap, ← integer_map_comap_eq K S J, hL, Ideal.map_mul,
        integer_map_asIdeal_eq_top K S hv, Ideal.top_mul]
    have hL0 : L ≠ 0 := right_ne_zero_of_mul (hL ▸ integer_comap_ne_bot K S hJ)
    refine v.isPrime.ne_top (Ideal.one_eq_top.symm.trans (mul_right_cancel₀ hL0 ?_)).symm
    rw [one_mul, ← hL]
    exact le_antisymm hLJ (hL ▸ Ideal.mul_le_right)
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  -- so `x` is integral at the primes dividing `J ∩ R` and has a denominator that is `1` modulo `J`
  obtain ⟨r, d, hd, hr⟩ := (J.comap f).exists_algebraMap_eq_mul_and_sub_one_mem_of_valuation_le_one
    (x := (x : K)) fun v hv ↦ x.property v fun hvS ↦ hS v hvS hv
  have hrx : f r = f d * x := Subtype.ext hr
  refine ⟨r, Ideal.Quotient.eq.2 ?_⟩
  rw [hrx, ← sub_one_mul, ← map_one f, ← map_sub]
  exact J.mul_mem_right x hd

/-- If the Dedekind domain `R` has finite quotients, then so does every ring of `S`-integers. -/
instance hasFiniteQuotients_integer [Ring.HasFiniteQuotients R] :
    Ring.HasFiniteQuotients (S.integer K) where
  finiteQuotient {J} hJ := by
    have := Ring.HasFiniteQuotients.finiteQuotient (integer_comap_ne_bot K S hJ)
    exact .of_surjective _ (Ideal.Quotient.lift_surjective_of_surjective (J.comap (algebraMap R _))
      (f := (Ideal.Quotient.mk J).comp (algebraMap R (S.integer K)))
      (fun _ h ↦ Ideal.Quotient.eq_zero_iff_mem.2 h)
      (quotientMk_comp_algebraMap_integer_surjective K S hJ))

end IsDedekindDomain
