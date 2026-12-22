/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import TauCeti.RingTheory.Valuation.Discrete.LocalizationAtCenter
public import TauCeti.RingTheory.Valuation.Discrete.TameSymbol
public import TauCeti.RingTheory.Valuation.LocalizationAtCenter
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.Length.PrincipalDivisor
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
* `TauCeti.finsum_log_ordFrac_tameSymbol_fractionRing_eq_zero`: the reciprocity law for the
  valuations of the discrete valuation rings `A_q` on `FractionRing A`.

## References

* A. Kresch, *Canonical rational equivalence of intersections of divisors*, Invent. Math. 136
  (1999), 483-496.
-/

public section

open Ideal IsLocalRing
open scoped WithZero nonZeroDivisors

namespace TauCeti

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]

omit [IsNoetherianRing A] in
/-- In a domain of dimension at most two, the quotient by a prime of height one has dimension at
most one. -/
instance krullDimLE_one_quotient_of_height_eq_one [Ring.KrullDimLE 2 A]
    (q : {q : PrimeSpectrum A // q.asIdeal.height = 1}) :
    Ring.KrullDimLE 1 (A ⧸ q.val.asIdeal) := by
  obtain ⟨a, haq, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot_of_height_eq_one q.property)
  exact krullDimLE_quotient_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha) haq

omit [IsNoetherianRing A] in
private lemma forall_mem_minimalPrimes_notMem {a : A} (ha : a ≠ 0) :
    ∀ q ∈ minimalPrimes A, a ∉ q := by
  simpa [IsDomain.minimalPrimes_eq_singleton_bot] using ha

/-- Only finitely many primes of height one contain a given nonzero element. -/
private lemma finite_setOf_mem {a : A} (ha : a ≠ 0) :
    {q : {q : PrimeSpectrum A // q.asIdeal.height = 1} | a ∈ q.val.asIdeal}.Finite :=
  Set.Finite.of_finite_image (f := fun q ↦ q.val.asIdeal)
    ((finite_minimalPrimes_of_isNoetherianRing A (span {a})).subset <| by
      rintro _ ⟨q, hq, rfl⟩
      exact mem_minimalPrimes_span_singleton_of_height_eq_one
        (forall_mem_minimalPrimes_notMem ha) hq q.property)
    fun q _ q' _ h ↦ Subtype.ext (PrimeSpectrum.ext h)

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
    rw [divisorTerm, Ideal.map_span, Set.image_singleton]
    rfl
  simp_rw [h]
  have hmin := forall_mem_minimalPrimes_notMem ha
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
    refine ((Nat.castAddMonoidHom ℕ∞).map_finsum ((finite_setOf_mem ha).subset fun q hq ↦
      not_not.1 fun h ↦ hq (by simp [divisorTerm_eq_zero b h]))).trans (finsum_congr fun q ↦ ?_)
    exact ENat.natCast_toNat (divisorTerm_ne_top ha q (hab q))
  have hdim {a : A} (ha : a ≠ 0) : Ring.KrullDimLE 1 (A ⧸ span {a}) :=
    krullDimLE_quotient_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha)
      (mem_span_singleton_self a)
  have := hdim ha
  have := hdim hb
  rw [← Nat.cast_inj (R := ℕ∞), hcast ha hab, hcast hb fun q ↦ (hab q).symm, finsum_divisorTerm ha,
    finsum_divisorTerm hb]
  exact finsum_length_mul_ord_comm (mem_nonZeroDivisors_of_ne_zero ha)
    (mem_nonZeroDivisors_of_ne_zero hb) fun p hp ↦
      (hab ⟨⟨p, hp.isPrime⟩, height_eq_one_of_mem_minimalPrimes_span_singleton
        (forall_mem_minimalPrimes_notMem ha) hp⟩).resolve_left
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
    refine Eq.trans ?_ ((hv q).residueFieldEquiv_symm_residue_algebraMap a)
    exact congrArg _ (congrArg (residue _) (Subtype.ext hu))
  have ha' : Ideal.Quotient.mk q.val.asIdeal a ∈ (A ⧸ q.val.asIdeal)⁰ :=
    mem_nonZeroDivisors_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.1 ha)
  rw [residueOrd, h, Ring.ordFrac_eq_ord, Ring.ordMonoidWithZeroHom_eq_coe _ ha'
    (ENat.natCast_toNat (Ring.ord_ne_top ha')).symm]
  rfl

omit [Ring.KrullDimLE 2 A] [∀ q : {q : PrimeSpectrum A // q.asIdeal.height = 1},
    IsDiscreteValuationRing (Localization.AtPrime q.val.asIdeal)] in
include hv in
/-- Only finitely many of the valuations `v q` are nontrivial at a given element. -/
private lemma finite_setOf_ord_ne_zero (x : Kˣ) : {q | (v q).ord (x : K) ≠ 0}.Finite := by
  obtain ⟨a, b, hb, hx⟩ := IsFractionRing.div_surjective (A := A) (x : K)
  have hb₀ := nonZeroDivisors.ne_zero hb
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact x.ne_zero (by rw [← hx, map_zero, zero_div])
  refine ((finite_setOf_mem ha₀).union (finite_setOf_mem hb₀)).subset fun q hq ↦ ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at h
  refine hq ?_
  rw [Valuation.ord_def, ← hx, map_div₀, (hv q).apply_algebraMap_eq_one_iff.2 h.1,
    (hv q).apply_algebraMap_eq_one_iff.2 h.2]
  simp

variable (K) in
/-- A nonzero element of `A` as a unit of `K`. -/
private noncomputable def fracUnit {a : A} (ha : a ≠ 0) : Kˣ :=
  Units.mk0 (algebraMap A K a) ((map_ne_zero_iff _ (IsFractionRing.injective A K)).2 ha)

omit [IsDomain A] [Ring.KrullDimLE 2 A] [IsNoetherianRing A]
  [∀ q : {q : PrimeSpectrum A // q.asIdeal.height = 1},
    IsDiscreteValuationRing (Localization.AtPrime q.val.asIdeal)] in
include hv in
private lemma ord_fracUnit_eq_zero {q} {a : A} (ha : a ≠ 0) (haq : a ∉ q.val.asIdeal) :
    (v q).ord (fracUnit K ha : K) = 0 := by
  rw [Valuation.ord_def, fracUnit, Units.val_mk0, (hv q).apply_algebraMap_eq_one_iff.2 haq,
    WithZero.log_one, neg_zero]

/-- The order of the tame symbol of `a` and `b` at `q`, when `b` is a unit at `q`. -/
private lemma residueOrd_tameSymbol_of_notMem (hsurj : ∀ q, Function.Surjective (v q)) (q)
    {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (hbq : b ∉ q.val.asIdeal) :
    residueOrd hv q ((v q).tameSymbol (fracUnit K ha) (fracUnit K hb)) =
      -((divisorTerm a b q.val).toNat : ℤ) := by
  have hmem : fracUnit K hb ∈ (v q).valuationSubring.unitGroup :=
    ((v q).mem_unitGroup_iff_ord_eq_zero _).2 (ord_fracUnit_eq_zero hv hb hbq)
  have ho : (v q).ord (fracUnit K ha : K) = _ :=
    Valuation.ord_algebraMap_eq_toNat_ringOrd (hsurj q) (hv q) ha
  rw [(v q).tameSymbol_coe_right _ ⟨_, hmem⟩, residueOrd_zpow,
    residueOrd_unitGroupToResidueFieldUnits hv q hbq _ rfl, ho, divisorTerm, ENat.toNat_mul]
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
  have hfin {a : A} (ha : a ≠ 0) (b : A) :
      (Function.support fun q : {q : PrimeSpectrum A // q.asIdeal.height = 1} ↦
        (divisorTerm a b q.val).toNat).Finite :=
    (finite_setOf_mem ha).subset fun q hq ↦
      not_not.1 fun h ↦ hq (by simp [divisorTerm_eq_zero b h])
  have hcast {a : A} (ha : a ≠ 0) (b : A) :
      ∑ᶠ q : {q : PrimeSpectrum A // q.asIdeal.height = 1}, ((divisorTerm a b q.val).toNat : ℤ) =
        ((∑ᶠ q : {q : PrimeSpectrum A // q.asIdeal.height = 1}, (divisorTerm a b q.val).toNat : ℕ) :
          ℤ) := ((Nat.castAddMonoidHom ℤ).map_finsum (hfin ha b)).symm
  simp_rw [hterm]
  rw [finsum_sub_distrib, hcast ha, hcast hb, finsum_toNat_divisorTerm_comm ha hb hab, sub_self]
  · exact (hfin hb a).subset fun q hq h ↦ hq (by simpa using h)
  · exact (hfin ha b).subset fun q hq h ↦ hq (by simpa using h)

omit [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 2 A]
  [∀ q : {q : PrimeSpectrum A // q.asIdeal.height = 1},
    IsDiscreteValuationRing (Localization.AtPrime q.val.asIdeal)] in
/-- Prime avoidance for one further ideal, which need not be prime. -/
private lemma exists_mem_notMem_of_finite {I J : Ideal A}
    {T : Set {q : PrimeSpectrum A // q.asIdeal.height = 1}} (hT : T.Finite) (hJ : ¬ I ≤ J)
    (hI : ∀ q ∈ T, ¬ I ≤ q.val.asIdeal) : ∃ a ∈ I, a ∉ J ∧ ∀ q ∈ T, a ∉ q.val.asIdeal := by
  classical
  let f : Option {q : PrimeSpectrum A // q.asIdeal.height = 1} → Ideal A :=
    fun o ↦ o.elim J fun q ↦ q.val.asIdeal
  have h : ¬ (I : Set A) ⊆ ⋃ i ∈ (↑(Finset.insertNone hT.toFinset) : Set (Option _)), f i := by
    rw [Ideal.subset_union_prime (f := f) none none (fun i _ hi _ ↦ by
      cases i with
      | none => exact absurd rfl hi
      | some q => exact q.val.isPrime)]
    rintro ⟨_ | q, hq, hle⟩
    · exact hJ hle
    · exact hI q (by simpa using hq) hle
  obtain ⟨a, ha, ha'⟩ := Set.not_subset.1 h
  simp only [Set.mem_iUnion, not_exists] at ha'
  exact ⟨a, ha, ha' none (by simp), fun q hq ↦ ha' (some q) (by simpa using hq)⟩

omit [Ring.KrullDimLE 2 A] [IsNoetherianRing A] in
include hv in
/-- An element of `K` without zeros or poles at finitely many given primes is a fraction of
elements of `A` outside these primes. -/
private lemma exists_eq_fracUnit_div (x : Kˣ)
    {T : Set {q : PrimeSpectrum A // q.asIdeal.height = 1}} (hT : T.Finite)
    (hx : ∀ q ∈ T, (v q).ord (x : K) = 0) :
    ∃ (a b : A) (ha : a ≠ 0) (hb : b ≠ 0), x = fracUnit K ha / fracUnit K hb ∧
      ∀ q ∈ T, a ∉ q.val.asIdeal ∧ b ∉ q.val.asIdeal := by
  have hv1 (q) (hq : q ∈ T) : v q (x : K) = 1 := by
    rw [(v q).valuation_eq_exp_neg_ord ((v q).ne_zero_iff.2 x.ne_zero), hx q hq, neg_zero,
      WithZero.exp_zero]
  -- the ideal of denominators of `x`
  let I : Ideal A :=
    { carrier := {b | ∃ a, (x : K) * algebraMap A K b = algebraMap A K a}
      add_mem' := by
        rintro b b' ⟨a, ha⟩ ⟨a', ha'⟩
        exact ⟨a + a', by rw [map_add, map_add, mul_add, ha, ha']⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c b ⟨a, ha⟩
        exact ⟨c * a, by rw [smul_eq_mul, map_mul, map_mul, mul_left_comm, ha]⟩ }
  have hfrac {a s : A} (hs : s ≠ 0) (h : (x : K) = algebraMap A K a / algebraMap A K s) :
      s ∈ I := ⟨a, (eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hs)).1 h⟩
  -- it is contained neither in zero nor in the given primes
  obtain ⟨b, ⟨a, hab⟩, hb₀, hbT⟩ := exists_mem_notMem_of_finite (I := I) (J := ⊥) hT (fun hle ↦ by
      obtain ⟨a, s, hs, h⟩ := IsFractionRing.div_surjective (A := A) (x : K)
      exact nonZeroDivisors.ne_zero hs (hle (hfrac (nonZeroDivisors.ne_zero hs) h.symm)))
    fun q hq hle ↦ by
      obtain ⟨a, s, hs, h⟩ := (hv q).exists_eq_mul_inv (hv1 q hq).le
      exact hs (hle (hfrac (fun h ↦ hs (h ▸ zero_mem _)) (h.trans (div_eq_mul_inv _ _).symm)))
  have hbK : algebraMap A K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hb₀
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact mul_ne_zero x.ne_zero hbK (by rw [hab, map_zero])
  refine ⟨a, b, ha₀, hb₀, Units.ext ?_, fun q hq ↦ ⟨?_, hbT q hq⟩⟩
  · rw [Units.val_div_eq_div_val]
    exact eq_div_of_mul_eq hbK hab
  · rw [← (hv q).apply_algebraMap_eq_one_iff, ← hab, map_mul, hv1 q hq,
      (hv q).apply_algebraMap_eq_one_iff.2 (hbT q hq), one_mul]

omit [Ring.KrullDimLE 2 A] [IsNoetherianRing A] in
include hv in
/-- There is an element of `A` of order one at a given prime of height one and of order zero at
finitely many others. -/
private lemma exists_fracUnit_ord_eq_one (hsurj : ∀ q, Function.Surjective (v q))
    {T : Set {q : PrimeSpectrum A // q.asIdeal.height = 1}} (hT : T.Finite)
    (q : {q : PrimeSpectrum A // q.asIdeal.height = 1}) :
    ∃ (a : A) (ha : a ≠ 0), (v q).ord (fracUnit K ha : K) = 1 ∧
      ∀ p ∈ T, p ≠ q → a ∉ p.val.asIdeal := by
  -- the ideal of the elements of order at least two at `q`
  let I : Ideal A :=
    { carrier := {a | v q (algebraMap A K a) < WithZero.exp (-1)}
      add_mem' := fun ha hb ↦ by
        rw [Set.mem_ofPred_eq, map_add]
        exact (v q).map_add_lt ha hb
      zero_mem' := by simp
      smul_mem' := fun c a ha ↦ by
        rw [Set.mem_ofPred_eq, smul_eq_mul, map_mul, map_mul]
        exact (mul_le_of_le_one_left' ((hv q).apply_algebraMap_le_one c)).trans_lt ha }
  -- `q` is contained neither in `I` nor in the other primes
  obtain ⟨a, haq, haI, haT⟩ := exists_mem_notMem_of_finite (I := q.val.asIdeal) (J := I)
    (hT.subset Set.sdiff_subset : (T \ {q}).Finite) (fun hle ↦ by
      obtain ⟨x, hx⟩ := hsurj q (WithZero.exp (-1))
      have hx1 : v q x < 1 := by rw [hx, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
      obtain ⟨a, s, hs, rfl⟩ := (hv q).exists_eq_mul_inv hx1.le
      rw [map_mul, map_inv₀, (hv q).apply_algebraMap_eq_one_iff.2 hs, inv_one, mul_one] at hx hx1
      exact (hle ((hv q).apply_algebraMap_lt_one_iff.1 hx1)).ne hx)
    fun p hp hle ↦ by
      refine hp.2 (Subtype.ext (PrimeSpectrum.ext ?_))
      refine (eq_of_le_of_height_le_one (fun h ↦ ?_) hle p.property.le).symm
      rw [IsDomain.minimalPrimes_eq_singleton_bot] at h
      exact ne_bot_of_height_eq_one q.property h
  replace haI : ¬ v q (algebraMap A K a) < WithZero.exp (-1) := haI
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact haI (by simp)
  refine ⟨a, ha₀, ?_, fun p hp hpq ↦ haT p ⟨hp, hpq⟩⟩
  have ha₁ := (hv q).apply_algebraMap_lt_one_iff.2 haq
  have ha₂ : v q (algebraMap A K a) ≠ 0 := fun h ↦ haI (by simp [h])
  rw [fracUnit, Units.val_mk0, Valuation.ord_def]
  rw [← WithZero.exp_log ha₂, WithZero.exp_lt_exp] at haI
  rw [← WithZero.exp_log ha₂, ← WithZero.exp_zero, WithZero.exp_lt_exp] at ha₁
  omega

/-- **Tame reciprocity on a two-dimensional domain.** Let `A` be a Noetherian domain of dimension
at most two whose localization `A_q` at every prime `q` of height one is a discrete valuation ring,
and let `K` be its fraction field. Let `v q : K → ℤᵐ⁰` be surjective and centred at `q`, so that it
is the valuation of `A_q`. Then for `x, y ∈ Kˣ` the orders of vanishing in `A ⧸ q` of the tame
symbols `∂_q{x, y} ∈ κ(q)ˣ` add up to zero over all `q`. -/
theorem finsum_log_ordFrac_tameSymbol_eq_zero (hsurj : ∀ q, Function.Surjective (v q))
    (x y : Kˣ) :
    ∑ᶠ q, WithZero.log (Ring.ordFrac (A ⧸ q.val.asIdeal) ((hv q).residueFieldEquiv.symm
      ((v q).tameSymbol x y : ResidueField (v q).valuationSubring))) = 0 := by
  let c (x y : Kˣ) : ℤ := ∑ᶠ q, residueOrd hv q ((v q).tameSymbol x y)
  have hfin (x y : Kˣ) :
      (Function.support fun q ↦ residueOrd hv q ((v q).tameSymbol x y)).Finite :=
    (finite_setOf_tameSymbol_ne_one (finite_setOf_ord_ne_zero hv) x y).subset fun q hq h ↦
      hq ((congrArg _ h).trans (residueOrd_one hv q))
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
  refine hc.eq_zero_of_forall_ord_eq_zero_or_ord_eq_zero (v := v) (finite_setOf_ord_ne_zero hv)
    (fun T q hT ↦ ?_) (fun x y hxy ↦ ?_) x y
  · obtain ⟨a, ha, haq, haT⟩ := exists_fracUnit_ord_eq_one hv hsurj hT q
    refine ⟨fracUnit K ha, fun p ↦ ?_, haq, fun p hp hpq ↦ ?_⟩
    · exact (Valuation.ord_algebraMap_eq_toNat_ringOrd (hsurj p) (hv p) ha).symm ▸ by positivity
    · exact ord_fracUnit_eq_zero hv ha (haT p hp hpq)
  · -- write `x = a / b` and `y = d / e` with numerators and denominators without common zeros
    obtain ⟨a, b, ha, hb, rfl, hab⟩ := exists_eq_fracUnit_div hv x (finite_setOf_ord_ne_zero hv y)
      fun q hq ↦ (hxy q).resolve_right hq
    -- the case of a numerator or denominator of `x`
    have key {a : A} (ha : a ≠ 0) (h : ∀ q, (v q).ord (y : K) ≠ 0 → a ∉ q.val.asIdeal) :
        c (fracUnit K ha) y = 0 := by
      obtain ⟨d, e, hd, he, rfl, hde⟩ := exists_eq_fracUnit_div hv y (finite_setOf_mem ha)
        fun q hq ↦ not_not.1 fun h' ↦ h q h' hq
      have hz {d : A} (hd : d ≠ 0) (h' : ∀ q ∈ {q : {q : PrimeSpectrum A // q.asIdeal.height = 1} |
          a ∈ q.val.asIdeal}, d ∉ q.val.asIdeal) : c (fracUnit K ha) (fracUnit K hd) = 0 :=
        finsum_residueOrd_tameSymbol_of_disjoint hv hsurj ha hd
          fun q ↦ or_iff_not_imp_left.2 fun haq ↦ h' q (not_not.1 haq)
      rw [div_eq_mul_inv, hc.map_mul_right, hc.map_inv_right,
        hz hd fun q hq ↦ (hde q hq).1, hz he fun q hq ↦ (hde q hq).2, neg_zero, add_zero]
    rw [div_eq_mul_inv, hc.map_mul_left, hc.map_inv_left,
      key ha fun q hq ↦ (hab q hq).1, key hb fun q hq ↦ (hab q hq).2, neg_zero, add_zero]

end Reciprocity

omit [Ring.KrullDimLE 2 A] in
/-- The localization of a Noetherian integrally closed domain at a prime of height one is a
discrete valuation ring. -/
instance isDiscreteValuationRing_localization_of_height_eq_one [IsIntegrallyClosed A]
    (q : {q : PrimeSpectrum A // q.asIdeal.height = 1}) :
    IsDiscreteValuationRing (Localization.AtPrime q.val.asIdeal) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one q.property _

/-- **Tame reciprocity on a two-dimensional domain, for the valuations of the local rings.** This
is `TauCeti.finsum_log_ordFrac_tameSymbol_eq_zero` with `K = FractionRing A` and `v q` the
valuation of the discrete valuation ring `A_q`. The hypothesis on the local rings holds when `A`
is integrally closed (`TauCeti.isDiscreteValuationRing_localization_of_height_eq_one`). -/
theorem finsum_log_ordFrac_tameSymbol_fractionRing_eq_zero
    [∀ q : {q : PrimeSpectrum A // q.asIdeal.height = 1},
      IsDiscreteValuationRing (Localization.AtPrime q.val.asIdeal)] (x y : (FractionRing A)ˣ) :
    ∑ᶠ q : {q : PrimeSpectrum A // q.asIdeal.height = 1},
      WithZero.log (Ring.ordFrac (A ⧸ q.val.asIdeal)
        ((Valuation.isCenteredAt_valuationSubring_of_isLocalization (FractionRing A) q.val.asIdeal
          (Localization.AtPrime q.val.asIdeal)).residueFieldEquiv.symm
          (((IsDiscreteValuationRing.maximalIdeal (Localization.AtPrime q.val.asIdeal)).valuation
            (FractionRing A)).tameSymbol x y).val)) = 0 :=
  finsum_log_ordFrac_tameSymbol_eq_zero
    (fun q ↦ Valuation.isCenteredAt_valuationSubring_of_isLocalization (FractionRing A)
      q.val.asIdeal (Localization.AtPrime q.val.asIdeal))
    (fun _ ↦ IsDedekindDomain.HeightOneSpectrum.valuation_surjective _ _) x y

end TauCeti
