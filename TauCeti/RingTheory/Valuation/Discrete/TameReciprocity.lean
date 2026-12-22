/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import TauCeti.RingTheory.KrullDimension.Quotient
public import TauCeti.RingTheory.Valuation.Discrete.LocalizationAtCenter
public import TauCeti.RingTheory.Valuation.Discrete.TameSymbol.Basic
public import TauCeti.RingTheory.Valuation.LocalizationAtCenter
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.RingTheory.Intersection.PrincipalDivisor
import TauCeti.RingTheory.OrderOfVanishing
import TauCeti.RingTheory.Valuation.Discrete.SteinbergPairing

/-!
# Tame reciprocity on a two-dimensional domain

Let `A` be a Noetherian domain of dimension at most two with fraction field `K`, whose localization
`A_q` at every prime `q` of height one is a discrete valuation ring. For `x, y ∈ Kˣ` the tame symbol
`∂_q{x, y}` at `q` is a nonzero element of the residue field `κ(q)`, the fraction field of the
domain `A ⧸ q` of dimension at most one, so it has an order of vanishing `ord_{A/q}(∂_q{x, y})`.
This file proves the reciprocity law

`Σ_q ord_{A/q}(∂_q{x, y}) = 0`,

the sum running over the primes of height one.

When `x` and `y` have no common zeros and poles, `∂_q{x, y}` is a power of the residue of `x` or of
`y`, and the law is the commutativity of the intersection of the divisors of `x` and `y`: writing
`D` and `E` for these divisors, `D · E = E · D`. In general `D · E` and `E · D`, formed by choosing
local equations, differ as cycles, and the divisors of the tame symbols on the common components of
`D` and `E` account for the difference. This is the local computation behind the canonical rational
equivalence between the two intersections of two divisors. The general case follows from the
disjoint one by the Steinberg relation
(`TauCeti.IsSteinbergPairing.eq_zero_of_forall_ord_eq_zero_or_ord_eq_zero`).

## Main results

* `TauCeti.finsum_log_ordFrac_tameSymbol_eq_zero`: the reciprocity law, for any surjective
  valuations `v q : K → ℤᵐ⁰` centred at the primes `q` of height one.
* `TauCeti.finite_support_log_ordFrac_tameSymbol`: the sum in the reciprocity law is finite.
* `TauCeti.finsum_log_ordFrac_tameSymbol_fractionRing_eq_zero`: the reciprocity law for the
  valuations of the discrete valuation rings `A_q` on `FractionRing A`.

## References

* A. Kresch, *Canonical rational equivalence of intersections of divisors*, Invent. Math. 136
  (1999), 483-496.
* [Stacks, Lemma 42.6.3 (0EAX)](https://stacks.math.columbia.edu/tag/0EAX), the key lemma on tame
  symbols. The proof here goes through the commutativity of the intersection of principal
  divisors and the Steinberg relation.
-/

public section

open Ideal IsLocalRing
open scoped WithZero nonZeroDivisors

namespace TauCeti

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]

/-- The term `ord_{A_q}(a) · ord_{A/q}(b)` at a prime `q` of the intersection number of the
divisors of `a` and `b`. -/
private noncomputable def divisorTerm (a b : A) (q : PrimeSpectrum A) : ℕ∞ :=
  Ring.ord (Localization.AtPrime q.asIdeal) (algebraMap A _ a) *
    Ring.ord (A ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal b)

omit [IsDomain A] [IsNoetherianRing A] in
private lemma divisorTerm_eq_zero {a : A} (b : A) {q : PrimeSpectrum A} (ha : a ∉ q.asIdeal) :
    divisorTerm a b q = 0 := by
  rw [divisorTerm, Ring.ord_of_isUnit (IsLocalization.map_units (M := q.asIdeal.primeCompl) _
    ⟨a, ha⟩), zero_mul]

private lemma finite_support_toNat_divisorTerm {a : A} (ha : a ≠ 0) (b : A) :
    (Function.support fun q : {q : PrimeSpectrum A // q.asIdeal.height = 1} ↦
      (divisorTerm a b q.val).toNat).Finite :=
  (finite_setOf_height_eq_one_and_mem_of_ne_zero ha).subset fun q hq ↦
    not_not.1 fun h ↦ hq (by simp [divisorTerm_eq_zero b h])

/-- The intersection number of the divisors of `a` and `b`, as a sum over the primes of height
one. -/
private lemma finsum_divisorTerm {a : A} (ha : a ≠ 0) (b : A) :
    ∑ᶠ q : {q : PrimeSpectrum A // q.asIdeal.height = 1}, divisorTerm a b q.val =
      ∑ᶠ (p : PrimeSpectrum A) (_ : p.asIdeal ∈ (span {a}).minimalPrimes),
        Module.length (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal ⧸
          (span {a}).map (algebraMap A (Localization.AtPrime p.asIdeal))) *
        Ring.ord (A ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal b) := by
  have h (p : PrimeSpectrum A) : Module.length (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal ⧸
        (span {a}).map (algebraMap A (Localization.AtPrime p.asIdeal))) *
      Ring.ord (A ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal b) = divisorTerm a b p := by
    rw [divisorTerm, Ideal.map_span, Set.image_singleton, Ring.ord, Ring.ord]
  simp_rw [h]
  have hmin := forall_mem_minimalPrimes_notMem_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero ha)
  refine (finsum_set_coe_eq_finsum_mem {q : PrimeSpectrum A | q.asIdeal.height = 1}).trans
    (finsum_mem_inter_support_eq' _ {q : PrimeSpectrum A | q.asIdeal.height = 1}
      {q | q.asIdeal ∈ (span {a}).minimalPrimes} fun q hq ↦ ⟨fun hq₁ ↦ ?_, fun hq' ↦
      height_eq_one_of_mem_minimalPrimes_span_singleton hmin hq'⟩)
  exact mem_minimalPrimes_span_singleton_of_height_eq_one hmin
    (not_not.1 fun h ↦ hq (divisorTerm_eq_zero b h)) hq₁

variable [Ring.KrullDimLE 2 A]

private lemma divisorTerm_ne_top {a b : A} (ha : a ≠ 0)
    (q : {q : PrimeSpectrum A // q.asIdeal.height = 1})
    [IsDiscreteValuationRing (Localization.AtPrime q.val.asIdeal)]
    (hab : a ∉ q.val.asIdeal ∨ b ∉ q.val.asIdeal) : divisorTerm a b q.val ≠ ⊤ := by
  by_cases haq : a ∈ q.val.asIdeal
  · refine WithTop.mul_ne_top (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero ?_))
      (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero ?_))
    · exact (map_ne_zero_iff _
        (IsLocalization.injective _ q.val.asIdeal.primeCompl_le_nonZeroDivisors)).2 ha
    · simpa [Ideal.Quotient.eq_zero_iff_mem] using hab.resolve_left (not_not.2 haq)
  · simp [divisorTerm_eq_zero b haq]

/-- The intersection numbers of the divisors of `a` and `b` in the two orders agree, when no prime
of height one contains both. -/
private lemma finsum_toNat_divisorTerm_comm {a b : A} (ha : a ≠ 0) (hb : b ≠ 0)
    [∀ q : {q : PrimeSpectrum A // q.asIdeal.height = 1},
      IsDiscreteValuationRing (Localization.AtPrime q.val.asIdeal)]
    (hab : ∀ q : {q : PrimeSpectrum A // q.asIdeal.height = 1},
      a ∉ q.val.asIdeal ∨ b ∉ q.val.asIdeal) :
    ∑ᶠ q : {q : PrimeSpectrum A // q.asIdeal.height = 1}, (divisorTerm a b q.val).toNat =
      ∑ᶠ q : {q : PrimeSpectrum A // q.asIdeal.height = 1}, (divisorTerm b a q.val).toNat := by
  have hcast {a b : A} (ha : a ≠ 0) (hab : ∀ q : {q : PrimeSpectrum A // q.asIdeal.height = 1},
      a ∉ q.val.asIdeal ∨ b ∉ q.val.asIdeal) :
      ((∑ᶠ q : {q : PrimeSpectrum A // q.asIdeal.height = 1}, (divisorTerm a b q.val).toNat : ℕ) :
        ℕ∞) = ∑ᶠ q : {q : PrimeSpectrum A // q.asIdeal.height = 1}, divisorTerm a b q.val := by
    refine ((Nat.castAddMonoidHom ℕ∞).map_finsum (finite_support_toNat_divisorTerm ha b)).trans
      (finsum_congr fun q ↦ ?_)
    exact ENat.natCast_toNat (divisorTerm_ne_top ha q (hab q))
  have hdim {a : A} (ha : a ≠ 0) : Ring.KrullDimLE 1 (A ⧸ span {a}) :=
    krullDimLE_quotient_of_one_le_height
      (one_le_height_span_singleton_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha))
  have := hdim ha
  have := hdim hb
  rw [← Nat.cast_inj (R := ℕ∞), hcast ha hab, hcast hb fun q ↦ (hab q).symm, finsum_divisorTerm ha,
    finsum_divisorTerm hb]
  exact finsum_length_mul_ord_comm (mem_nonZeroDivisors_of_ne_zero ha)
    (mem_nonZeroDivisors_of_ne_zero hb) fun p hp ↦
      (hab ⟨⟨p, hp.isPrime⟩, height_eq_one_of_mem_minimalPrimes_span_singleton
        (forall_mem_minimalPrimes_notMem_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero ha)) hp⟩).resolve_left
            (not_not.2 (hp.le (mem_span_singleton_self a)))

section Reciprocity

variable [∀ q : {q : PrimeSpectrum A // q.asIdeal.height = 1},
    IsDiscreteValuationRing (Localization.AtPrime q.val.asIdeal)]
  {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
  {v : {q : PrimeSpectrum A // q.asIdeal.height = 1} → Valuation K ℤᵐ⁰}
  (hv : ∀ q, (v q).valuationSubring.IsCenteredAt q.val.asIdeal)

/-- The order of vanishing of a unit of the residue field of `v q` in the domain `A ⧸ q`. -/
private noncomputable def residueOrd (q : {q : PrimeSpectrum A // q.asIdeal.height = 1})
    (u : (ResidueField (v q).valuationSubring)ˣ) : ℤ :=
  WithZero.log (Ring.ordFrac (A ⧸ q.val.asIdeal)
    ((hv q).residueFieldEquiv.symm (u : ResidueField (v q).valuationSubring)))

private lemma residueOrd_def (q) (u : (ResidueField (v q).valuationSubring)ˣ) :
    residueOrd hv q u = WithZero.log (Ring.ordFrac (A ⧸ q.val.asIdeal)
      ((hv q).residueFieldEquiv.symm (u : ResidueField (v q).valuationSubring))) := rfl

private lemma residueOrd_one (q) : residueOrd hv q 1 = 0 := by simp [residueOrd]

private lemma residueOrd_mul (q) (u w : (ResidueField (v q).valuationSubring)ˣ) :
    residueOrd hv q (u * w) = residueOrd hv q u + residueOrd hv q w := by
  rw [residueOrd, Units.val_mul, map_mul, map_mul, WithZero.log_mul] <;> simp [residueOrd]

private lemma residueOrd_zpow (q) (u : (ResidueField (v q).valuationSubring)ˣ) (n : ℤ) :
    residueOrd hv q (u ^ n) = n * residueOrd hv q u := by
  simp [residueOrd, map_zpow₀, WithZero.log_zpow]

/-- The order of vanishing in `A ⧸ q` of the residue of an element of `A` outside `q`. -/
private lemma residueOrd_unitGroupToResidueFieldUnits (q) {a : A} (ha : a ∉ q.val.asIdeal)
    (u : (v q).valuationSubring.unitGroup) (hu : ((u : Kˣ) : K) = algebraMap A K a) :
    residueOrd hv q ((v q).valuationSubring.unitGroupToResidueFieldUnits u) =
      ((Ring.ord (A ⧸ q.val.asIdeal) (Ideal.Quotient.mk q.val.asIdeal a)).toNat : ℤ) := by
  have h : (hv q).residueFieldEquiv.symm
      ((v q).valuationSubring.unitGroupToResidueFieldUnits u :
        ResidueField (v q).valuationSubring) =
      algebraMap (A ⧸ q.val.asIdeal) q.val.asIdeal.ResidueField (Ideal.Quotient.mk _ a) := by
    have hu' : ((v q).valuationSubring.unitGroupMulEquiv u : (v q).valuationSubring) =
        ⟨algebraMap A K a, (hv q).algebraMap_mem a⟩ :=
      Subtype.ext ((ValuationSubring.coe_unitGroupMulEquiv_apply _ _).trans hu)
    rw [ValuationSubring.coe_unitGroupToResidueFieldUnits_apply, ← residue_def, hu',
      (hv q).residueFieldEquiv_symm_residue_algebraMap,
      IsScalarTower.algebraMap_apply A (A ⧸ q.val.asIdeal), Ideal.Quotient.algebraMap_eq]
  rw [residueOrd, h, Ring.log_ordFrac_algebraMap (mt Ideal.Quotient.eq_zero_iff_mem.1 ha)]

variable (K) in
/-- A nonzero element of `A` as a unit of `K`. -/
private noncomputable def fracUnit {a : A} (ha : a ≠ 0) : Kˣ :=
  Units.mk0 (algebraMap A K a) ((map_ne_zero_iff _ (IsFractionRing.injective A K)).2 ha)

omit [IsDomain A] [Ring.KrullDimLE 2 A] [IsNoetherianRing A]
  [∀ q : {q : PrimeSpectrum A // q.asIdeal.height = 1},
    IsDiscreteValuationRing (Localization.AtPrime q.val.asIdeal)] in
private lemma coe_fracUnit {a : A} (ha : a ≠ 0) : (fracUnit K ha : K) = algebraMap A K a :=
  Units.val_mk0 _

omit [IsDomain A] [Ring.KrullDimLE 2 A] [IsNoetherianRing A]
  [∀ q : {q : PrimeSpectrum A // q.asIdeal.height = 1},
    IsDiscreteValuationRing (Localization.AtPrime q.val.asIdeal)] in
include hv in
private lemma ord_fracUnit_eq_zero {q} {a : A} (ha : a ≠ 0) (haq : a ∉ q.val.asIdeal) :
    (v q).ord (fracUnit K ha : K) = 0 := by
  rw [Valuation.ord_def, coe_fracUnit, (hv q).apply_algebraMap_eq_one_iff.2 haq,
    WithZero.log_one, neg_zero]

omit [IsDomain A] [Ring.KrullDimLE 2 A] [IsNoetherianRing A]
  [∀ q : {q : PrimeSpectrum A // q.asIdeal.height = 1},
    IsDiscreteValuationRing (Localization.AtPrime q.val.asIdeal)] in
private lemma eq_fracUnit_div {x : Kˣ} {a b : A} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : (x : K) = algebraMap A K a / algebraMap A K b) : x = fracUnit K ha / fracUnit K hb :=
  Units.ext (by rw [Units.val_div_eq_div_val, coe_fracUnit, coe_fracUnit, h])

/-- The order of the tame symbol of `a` and `b` at `q`, when `b` is a unit at `q`. -/
private lemma residueOrd_tameSymbol_of_notMem (hsurj : ∀ q, Function.Surjective (v q)) (q)
    {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (hbq : b ∉ q.val.asIdeal) :
    residueOrd hv q ((v q).tameSymbol (fracUnit K ha) (fracUnit K hb)) =
      -((divisorTerm a b q.val).toNat : ℤ) := by
  have hmem : fracUnit K hb ∈ (v q).valuationSubring.unitGroup :=
    ((v q).mem_unitGroup_iff_ord_eq_zero _).2 (ord_fracUnit_eq_zero hv hb hbq)
  have ho := (v q).ord_algebraMap_eq_toNat_ringOrd (hsurj q) (hv q) ha
  rw [← coe_fracUnit (K := K) ha] at ho
  rw [(v q).tameSymbol_coe_right _ ⟨_, hmem⟩, residueOrd_zpow,
    residueOrd_unitGroupToResidueFieldUnits hv q hbq _ (coe_fracUnit hb), ho, divisorTerm,
    ENat.toNat_mul]
  push_cast
  ring

/-- **The reciprocity law for two elements of `A` without common zeros.** -/
private lemma finsum_residueOrd_tameSymbol_of_disjoint (hsurj : ∀ q, Function.Surjective (v q))
    {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (hab : ∀ q : {q : PrimeSpectrum A // q.asIdeal.height = 1},
      a ∉ q.val.asIdeal ∨ b ∉ q.val.asIdeal) :
    ∑ᶠ q, residueOrd hv q ((v q).tameSymbol (fracUnit K ha) (fracUnit K hb)) = 0 := by
  have hterm (q) : residueOrd hv q ((v q).tameSymbol (fracUnit K ha) (fracUnit K hb)) =
      ((divisorTerm b a q.val).toNat : ℤ) - ((divisorTerm a b q.val).toNat : ℤ) := by
    by_cases hbq : b ∈ q.val.asIdeal
    · have haq := (hab q).resolve_right (not_not.2 hbq)
      rw [Valuation.tameSymbol_swap, ← zpow_neg_one, residueOrd_zpow,
        residueOrd_tameSymbol_of_notMem hv hsurj q hb ha haq, divisorTerm_eq_zero b haq]
      simp
    · rw [residueOrd_tameSymbol_of_notMem hv hsurj q ha hb hbq, divisorTerm_eq_zero a hbq]
      simp
  have hcast {a : A} (ha : a ≠ 0) (b : A) :
      ∑ᶠ q : {q : PrimeSpectrum A // q.asIdeal.height = 1}, ((divisorTerm a b q.val).toNat : ℤ) =
        ((∑ᶠ q : {q : PrimeSpectrum A // q.asIdeal.height = 1}, (divisorTerm a b q.val).toNat : ℕ) :
          ℤ) := ((Nat.castAddMonoidHom ℤ).map_finsum (finite_support_toNat_divisorTerm ha b)).symm
  simp_rw [hterm]
  rw [finsum_sub_distrib, hcast ha, hcast hb, finsum_toNat_divisorTerm_comm ha hb hab, sub_self]
  · exact (finite_support_toNat_divisorTerm hb a).subset fun q hq h ↦ hq (by simpa using h)
  · exact (finite_support_toNat_divisorTerm ha b).subset fun q hq h ↦ hq (by simpa using h)

/-- The sum in the reciprocity law `TauCeti.finsum_log_ordFrac_tameSymbol_eq_zero` is finite: the
tame symbol of `x` and `y` has order of vanishing zero in `A ⧸ q` for all but finitely many primes
`q` of height one. -/
theorem finite_support_log_ordFrac_tameSymbol (x y : Kˣ) :
    (Function.support fun q ↦ WithZero.log (Ring.ordFrac (A ⧸ q.val.asIdeal)
      ((hv q).residueFieldEquiv.symm
        ((v q).tameSymbol x y : ResidueField (v q).valuationSubring)))).Finite :=
  (finite_setOf_tameSymbol_ne_one (finite_setOf_ord_ne_zero_of_isCenteredAt hv) x y).subset
    fun q hq h ↦ hq (by simp only [← residueOrd_def, h, residueOrd_one])

/-- **Tame reciprocity on a two-dimensional domain.** Let `A` be a Noetherian domain of dimension
at most two whose localization `A_q` at every prime `q` of height one is a discrete valuation ring,
and let `K` be its fraction field. Let `v q : K → ℤᵐ⁰` be surjective and centred at `q`, so that it
is the valuation of `A_q`. Then for `x, y ∈ Kˣ` the orders of vanishing in `A ⧸ q` of the tame
symbols `∂_q{x, y} ∈ κ(q)ˣ` add up to zero over all `q`. The sum is finite by
`TauCeti.finite_support_log_ordFrac_tameSymbol`. -/
theorem finsum_log_ordFrac_tameSymbol_eq_zero (hsurj : ∀ q, Function.Surjective (v q))
    (x y : Kˣ) :
    ∑ᶠ q, WithZero.log (Ring.ordFrac (A ⧸ q.val.asIdeal) ((hv q).residueFieldEquiv.symm
      ((v q).tameSymbol x y : ResidueField (v q).valuationSubring))) = 0 := by
  let c (x y : Kˣ) : ℤ := ∑ᶠ q, residueOrd hv q ((v q).tameSymbol x y)
  have hfin (x y : Kˣ) :
      (Function.support fun q ↦ residueOrd hv q ((v q).tameSymbol x y)).Finite := by
    simpa only [residueOrd_def] using finite_support_log_ordFrac_tameSymbol hv x y
  have hc : IsSteinbergPairing c :=
    { map_mul_left x x' y := by
        simp only [c, Valuation.tameSymbol_mul_left, residueOrd_mul]
        exact finsum_add_distrib (hfin x y) (hfin x' y)
      map_mul_right x y y' := by
        simp only [c, Valuation.tameSymbol_mul_right, residueOrd_mul]
        exact finsum_add_distrib (hfin x y) (hfin x y')
      map_one_left y := by simp [c, residueOrd_one]
      map_one_right x := by simp [c, residueOrd_one]
      map_add_eq_one x y h := by
        simp [c, Valuation.tameSymbol_of_add_eq_one _ h, residueOrd_one] }
  have hord := finite_setOf_ord_ne_zero_of_isCenteredAt hv
  simp_rw [← residueOrd_def]
  refine hc.eq_zero_of_forall_ord_eq_zero_or_ord_eq_zero (v := v) hord
    (fun T q hT ↦ ?_) (fun x y hxy ↦ ?_) x y
  · exact exists_ord_eq_one_of_isCenteredAt hv (hsurj q) hT
  · -- write `x = a / b` and `y = d / e` with numerators and denominators without common zeros
    obtain ⟨a, b, ha, hb, hx, hab⟩ := exists_eq_div_of_isCenteredAt hv x (hord y)
      fun q hq ↦ (hxy q).resolve_right hq
    obtain rfl := eq_fracUnit_div ha hb hx
    -- the case of a numerator or denominator of `x`
    have key {a : A} (ha : a ≠ 0) (h : ∀ q, (v q).ord (y : K) ≠ 0 → a ∉ q.val.asIdeal) :
        c (fracUnit K ha) y = 0 := by
      obtain ⟨d, e, hd, he, hy, hde⟩ := exists_eq_div_of_isCenteredAt hv y
        (finite_setOf_height_eq_one_and_mem_of_ne_zero ha) fun q hq ↦
          not_not.1 fun h' ↦ h q h' hq
      obtain rfl := eq_fracUnit_div hd he hy
      have hz {d : A} (hd : d ≠ 0) (h' : ∀ q ∈ {q : {q : PrimeSpectrum A // q.asIdeal.height = 1} |
          a ∈ q.val.asIdeal}, d ∉ q.val.asIdeal) : c (fracUnit K ha) (fracUnit K hd) = 0 :=
        finsum_residueOrd_tameSymbol_of_disjoint hv hsurj ha hd
          fun q ↦ or_iff_not_imp_left.2 fun haq ↦ h' q (not_not.1 haq)
      rw [div_eq_mul_inv, hc.map_mul_right, hc.map_inv_right,
        hz hd fun q hq ↦ (hde q hq).1, hz he fun q hq ↦ (hde q hq).2, neg_zero, add_zero]
    rw [div_eq_mul_inv, hc.map_mul_left, hc.map_inv_left,
      key ha fun q hq ↦ (hab q hq).1, key hb fun q hq ↦ (hab q hq).2, neg_zero, add_zero]

end Reciprocity

/-- **Tame reciprocity on a two-dimensional domain, for the valuations of the local rings.** This
is `TauCeti.finsum_log_ordFrac_tameSymbol_eq_zero` with `K = FractionRing A` and `v q` the
valuation of the discrete valuation ring `A_q`. The hypothesis on the local rings holds when `A`
is integrally closed (`IsDiscreteValuationRing.localization_of_height_eq_one`). -/
theorem finsum_log_ordFrac_tameSymbol_fractionRing_eq_zero
    [∀ q : {q : PrimeSpectrum A // q.asIdeal.height = 1},
      IsDiscreteValuationRing (Localization.AtPrime q.val.asIdeal)] (x y : (FractionRing A)ˣ) :
    ∑ᶠ q : {q : PrimeSpectrum A // q.asIdeal.height = 1},
      WithZero.log (Ring.ordFrac (A ⧸ q.val.asIdeal)
        ((IsDiscreteValuationRing.isCenteredAt_valuationSubring_valuation_maximalIdeal
          (FractionRing A) q.val.asIdeal
          (Localization.AtPrime q.val.asIdeal)).residueFieldEquiv.symm
          (((IsDiscreteValuationRing.maximalIdeal (Localization.AtPrime q.val.asIdeal)).valuation
            (FractionRing A)).tameSymbol x y).val)) = 0 :=
  finsum_log_ordFrac_tameSymbol_eq_zero
    (fun q ↦ IsDiscreteValuationRing.isCenteredAt_valuationSubring_valuation_maximalIdeal
      (FractionRing A) q.val.asIdeal (Localization.AtPrime q.val.asIdeal))
    (fun _ ↦ IsDedekindDomain.HeightOneSpectrum.valuation_surjective _ _) x y

end TauCeti
