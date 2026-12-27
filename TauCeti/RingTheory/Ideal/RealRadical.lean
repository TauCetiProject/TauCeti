/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Algebra.Ring.Semireal.Defs
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Ring.Semireal.Basic
import TauCeti.Algebra.Ring.IsFormallyReal
import TauCeti.Algebra.Ring.Semireal
import TauCeti.Algebra.Ring.SumsOfSquares
import TauCeti.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.RingTheory.Localization.FormallyReal

/-!
# Real ideals and the real radical

An ideal `I` of a commutative ring is *real* if a sum of squares lies in `I` only when each of the
squared elements does. Equivalently the quotient by `I` is formally real. A real ideal is radical,
the minimal primes over a real ideal are real, and a prime ideal is real exactly when the fraction
field of its quotient is semireal, that is, `-1` is not a sum of squares in it.

The *real radical* of `I` is the intersection of the real ideals containing `I`. It is the least
real ideal containing `I`. It consists of the elements `a` for which `a ^ (2 * m) + s ∈ I` for some
`m` and some sum of squares `s`, and it is the intersection of the real prime ideals containing
`I`; if there are none, it is the unit ideal.

The last two descriptions rest on the fact that an ideal which is maximal among those that contain
no element of the form `a ^ (2 * m) + s` is a real prime ideal. No noetherian hypothesis is needed.

## Main definitions

* `Ideal.IsReal`: the predicate that an ideal is real.
* `Ideal.realRadical`: the real radical of an ideal.

## Main results

* `Ideal.isReal_iff_forall_isSumSq`: the definition in terms of `IsSumSq`.
* `Ideal.isReal_iff_isFormallyReal_quotient`: an ideal is real exactly when its quotient is
  formally real.
* `Ideal.IsReal.isRadical`, `Ideal.IsReal.of_mem_minimalPrimes`: a real ideal is radical, and the
  minimal primes over it are real.
* `Ideal.isReal_iff_isSemireal`, `Ideal.isReal_iff_isSemireal_fractionRing`: a prime ideal is real
  exactly when the fraction field of its quotient is semireal.
* `Ideal.isReal_realRadical`, `Ideal.realRadical_le_iff`: the real radical is the least real ideal
  containing the given one.
* `Ideal.mem_realRadical_iff`: the description of the members of the real radical.
* `Ideal.realRadical_eq_self_iff`, `Ideal.IsReal.realRadical_eq`: an ideal equals its real
  radical exactly when it is real.
* `Ideal.realRadical_mono`, `Ideal.realRadical_realRadical`: the real radical is a monotone and
  idempotent operation on ideals.
* `Ideal.realRadical_eq_sInf`: the real radical is the intersection of the real primes containing
  the ideal.

## References

* J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, §4.1:
  Definition 4.1.3, p. 84, Lemmas 4.1.5 and 4.1.6, p. 84, and Proposition 4.1.7, p. 85.

The definitions and parts of the API are adapted from B. Braams, `lean-POLY`,
<https://github.com/bjbraams/lean-POLY>, `POLY/Positivity/Positivstellensatz.lean`.
-/

public section

namespace Ideal

section Semiring

variable {A : Type*} [Semiring A] {I J : Ideal A}

/-- An ideal is *real* if a sum of squares lies in it only when each of the squared elements does
(Bochnak–Coste–Roy, Definition 4.1.3, p. 84). The unit ideal is real. Over a noncommutative
semiring this is a property of left ideals. -/
def IsReal (I : Ideal A) : Prop :=
  ∀ (n : ℕ) (a : Fin n → A), ∑ i, a i ^ 2 ∈ I → ∀ i, a i ∈ I

/-- The definition of a real ideal. -/
theorem isReal_def :
    I.IsReal ↔ ∀ (n : ℕ) (a : Fin n → A), ∑ i, a i ^ 2 ∈ I → ∀ i, a i ∈ I := .rfl

/-- An ideal `I` is real exactly when `a ^ 2 + s ∈ I`, with `s` a sum of squares, implies
`a ∈ I`. -/
theorem isReal_iff_forall_isSumSq :
    I.IsReal ↔ ∀ ⦃a s : A⦄, IsSumSq s → a ^ 2 + s ∈ I → a ∈ I := by
  refine ⟨fun hI a s hs h ↦ ?_, fun hI n a h i ↦ ?_⟩
  · obtain ⟨n, b, rfl⟩ := TauCeti.isSumSq_iff_exists_eq_sum_sq.1 hs
    simpa only [Fin.cons_zero] using
      hI (n + 1) (Fin.cons a b) (by simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]) 0
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
    exact hI (by simpa only [sq] using .sum_mul_self _ _) h

/-- A real ideal contains `a` if it contains `a ^ 2 + s` for a sum of squares `s`. -/
theorem IsReal.mem_of_sq_add_mem (hI : I.IsReal) {a s : A} (hs : IsSumSq s)
    (h : a ^ 2 + s ∈ I) : a ∈ I :=
  isReal_iff_forall_isSumSq.1 hI hs h

/-- The unit ideal is real. -/
@[simp]
theorem isReal_top : (⊤ : Ideal A).IsReal := fun _ _ _ _ ↦ Submodule.mem_top

/-- An intersection of real ideals is real. -/
theorem isReal_sInf {s : Set (Ideal A)} (hs : ∀ J ∈ s, J.IsReal) : (sInf s).IsReal :=
  fun n a h i ↦ mem_sInf.2 fun {_} hJ ↦ hs _ hJ n a (mem_sInf.1 h hJ) i

/-- The *real radical* of an ideal `I`: the intersection of the real ideals containing `I`
(Bochnak–Coste–Roy, Proposition 4.1.7, p. 85). It is the unit ideal if no proper real ideal
contains `I`. -/
def realRadical (I : Ideal A) : Ideal A :=
  sInf {J : Ideal A | I ≤ J ∧ J.IsReal}

/-- The definition of the real radical. -/
theorem realRadical_def (I : Ideal A) :
    I.realRadical = sInf {J : Ideal A | I ≤ J ∧ J.IsReal} := (rfl)

/-- The real radical of an ideal is a real ideal. -/
theorem isReal_realRadical (I : Ideal A) : I.realRadical.IsReal :=
  isReal_sInf fun _ hJ ↦ hJ.2

/-- An ideal is contained in its real radical. -/
theorem le_realRadical (I : Ideal A) : I ≤ I.realRadical :=
  le_sInf fun _ hJ ↦ hJ.1

/-- The real radical of `I` is the least real ideal containing `I`. -/
theorem realRadical_le_iff (hJ : J.IsReal) : I.realRadical ≤ J ↔ I ≤ J :=
  ⟨I.le_realRadical.trans, fun h ↦ sInf_le ⟨h, hJ⟩⟩

/-- An ideal equals its real radical exactly when it is real. -/
theorem realRadical_eq_self_iff : I.realRadical = I ↔ I.IsReal :=
  ⟨fun h ↦ h ▸ I.isReal_realRadical,
    fun h ↦ le_antisymm ((realRadical_le_iff h).2 le_rfl) I.le_realRadical⟩

/-- A real ideal is its own real radical. -/
theorem IsReal.realRadical_eq (hI : I.IsReal) : I.realRadical = I :=
  realRadical_eq_self_iff.2 hI

/-- The real radical is monotone. -/
theorem realRadical_mono (h : I ≤ J) : I.realRadical ≤ J.realRadical :=
  (realRadical_le_iff J.isReal_realRadical).2 (h.trans J.le_realRadical)

/-- The real radical is idempotent. -/
@[simp]
theorem realRadical_realRadical (I : Ideal A) : I.realRadical.realRadical = I.realRadical :=
  I.isReal_realRadical.realRadical_eq

/-- The real radical of the unit ideal is the unit ideal. -/
@[simp]
theorem realRadical_top : (⊤ : Ideal A).realRadical = ⊤ :=
  isReal_top.realRadical_eq

end Semiring

section CommSemiring

variable {A : Type*} [CommSemiring A] {I : Ideal A}

/-- A real ideal is radical (Bochnak–Coste–Roy, Lemma 4.1.5, p. 84). -/
theorem IsReal.isRadical (hI : I.IsReal) : I.IsRadical :=
  (I.isRadical_iff_pow_one_lt 2 one_lt_two).2 fun a ha ↦
    hI.mem_of_sq_add_mem .zero (by rwa [add_zero])

/-- The minimal primes over a real ideal are real (Bochnak–Coste–Roy, Lemma 4.1.5, p. 84, for
noetherian rings). -/
theorem IsReal.of_mem_minimalPrimes {P : Ideal A} (hI : I.IsReal) (hP : P ∈ I.minimalPrimes) :
    P.IsReal := by
  refine isReal_iff_forall_isSumSq.2 fun a s hs h ↦ ?_
  -- Some `c ∉ P` carries `a ^ 2 + s` into `I`, since `I` is radical.
  obtain ⟨c, hc, n, hn⟩ := exists_mul_pow_mem_of_mem_minimalPrimes hP h
  have hmem : c * (a ^ 2 + s) ∈ I := hI.isRadical ⟨n + 1, by
    have hpow (x : A) : (c * x) ^ (n + 1) = c ^ n * x * (c * x ^ n) := by ring
    exact hpow _ ▸ I.mul_mem_left _ hn⟩
  have hca : c * a ∈ I := hI.mem_of_sq_add_mem ((IsSumSq.mul_self c).mul hs) <| by
    rw [show (c * a) ^ 2 + c * c * s = c * (c * (a ^ 2 + s)) by ring]
    exact I.mul_mem_left _ hmem
  exact (hP.isPrime.mem_or_mem (hP.1.2 hca)).resolve_left hc

/-- The radical of an ideal is contained in its real radical. -/
theorem radical_le_realRadical (I : Ideal A) : I.radical ≤ I.realRadical :=
  I.isReal_realRadical.isRadical.radical_le_iff.2 I.le_realRadical

/-- The submonoid of the elements `a ^ (2 * m) + s` with `s` a sum of squares. -/
private def evenPowAddSumSq (a : A) : Submonoid A where
  carrier := {x | ∃ m : ℕ, ∃ s : A, IsSumSq s ∧ a ^ (2 * m) + s = x}
  one_mem' := ⟨0, 0, .zero, by rw [mul_zero, pow_zero, add_zero]⟩
  mul_mem' := by
    rintro _ _ ⟨m, s, hs, rfl⟩ ⟨k, t, ht, rfl⟩
    have hpow (j : ℕ) : IsSumSq (a ^ (2 * j)) := by
      rw [two_mul, pow_add]
      exact .mul_self _
    exact ⟨m + k, a ^ (2 * m) * t + (a ^ (2 * k) + t) * s,
      ((hpow m).mul ht).add (((hpow k).add ht).mul hs), by ring⟩

private theorem mem_evenPowAddSumSq {a x : A} :
    x ∈ evenPowAddSumSq a ↔ ∃ m : ℕ, ∃ s : A, IsSumSq s ∧ a ^ (2 * m) + s = x := .rfl

/-- An ideal that is maximal among those disjoint from `evenPowAddSumSq a` is real. -/
private theorem isReal_of_maximal_disjoint {a : A} {P : Ideal A}
    (hP : Maximal (· ∈ {J : Ideal A | Disjoint (J : Set A) (evenPowAddSumSq a)}) P) :
    P.IsReal := by
  refine isReal_iff_forall_isSumSq.2 fun b s hs hbs ↦ ?_
  by_contra hb
  have h := hP.not_prop_of_gt (Submodule.lt_sup_iff_notMem.2 hb)
  simp only [Set.mem_ofPred_eq, Set.not_disjoint_iff, SetLike.mem_coe, Submodule.mem_sup,
    mem_span_singleton] at h
  obtain ⟨_, ⟨p, hp, _, ⟨r, rfl⟩, rfl⟩, hM⟩ := h
  -- The square of `p + b * r`, plus `r ^ 2 * s`, lies both in `P` and in the submonoid.
  obtain ⟨m, t, ht, hmt⟩ := mem_evenPowAddSumSq.1 (mul_mem hM hM)
  have hmem : (p + b * r) * (p + b * r) + r * r * s ∈ P := by
    rw [show (p + b * r) * (p + b * r) + r * r * s =
      (p + 2 * (b * r)) * p + r * r * (b ^ 2 + s) by ring]
    exact P.add_mem (P.mul_mem_left _ hp) (P.mul_mem_left _ hbs)
  exact Set.disjoint_left.1 hP.prop hmem <| mem_evenPowAddSumSq.2
    ⟨m, t + r * r * s, ht.add ((IsSumSq.mul_self r).mul hs), by rw [← hmt, add_assoc]⟩

/-- If `I` contains no element of the form `a ^ (2 * m) + s` with `s` a sum of squares, then some
real prime ideal containing `I` does not contain `a`. -/
private theorem exists_isPrime_isReal_notMem {a : A}
    (ha : ¬ ∃ m : ℕ, ∃ s : A, IsSumSq s ∧ a ^ (2 * m) + s ∈ I) :
    ∃ P : Ideal A, I ≤ P ∧ P.IsPrime ∧ P.IsReal ∧ a ∉ P := by
  have hI : Disjoint (I : Set A) (evenPowAddSumSq a) := Set.disjoint_right.2 <| by
    rintro _ ⟨m, s, hs, rfl⟩ h
    exact ha ⟨m, s, hs, h⟩
  obtain ⟨P, hIP, hP⟩ := zorn_le_nonempty₀ {J : Ideal A | Disjoint (J : Set A) (evenPowAddSumSq a)}
    (fun c hc hc' K hK ↦ ⟨sSup c, Set.disjoint_left.2 fun x hx ↦ by
      obtain ⟨J, hJ, hxJ⟩ := (Submodule.mem_sSup_of_directed ⟨K, hK⟩ hc'.directedOn).1 hx
      exact Set.disjoint_left.1 (hc hJ) hxJ, fun _ ↦ le_sSup⟩) I hI
  exact ⟨P, hIP, isPrime_of_maximally_disjoint P _ hP.prop fun _ ↦ hP.not_prop_of_gt,
    isReal_of_maximal_disjoint hP, fun haP ↦
      Set.disjoint_left.1 hP.prop (P.pow_mem_of_mem haP (2 * 1) (by simp))
        (mem_evenPowAddSumSq.2 ⟨1, 0, .zero, add_zero _⟩)⟩

/-- **Membership in the real radical.** An element `a` lies in the real radical of `I` exactly when
`a ^ (2 * m) + s ∈ I` for some `m` and some sum of squares `s` (Bochnak–Coste–Roy,
Proposition 4.1.7, p. 85). -/
theorem mem_realRadical_iff {a : A} :
    a ∈ I.realRadical ↔ ∃ m : ℕ, ∃ s : A, IsSumSq s ∧ a ^ (2 * m) + s ∈ I := by
  refine ⟨fun ha ↦ ?_, fun ⟨m, s, hs, h⟩ ↦ ?_⟩
  · by_contra hI
    obtain ⟨P, hIP, -, hP, haP⟩ := exists_isPrime_isReal_notMem hI
    exact haP ((realRadical_le_iff hP).2 hIP ha)
  · rw [pow_mul'] at h
    exact I.isReal_realRadical.isRadical
      ⟨m, I.isReal_realRadical.mem_of_sq_add_mem hs (I.le_realRadical h)⟩

/-- The real radical of `I` is the intersection of the real prime ideals containing `I`
(Bochnak–Coste–Roy, Proposition 4.1.7, p. 85). It is the unit ideal if there are none. -/
theorem realRadical_eq_sInf (I : Ideal A) :
    I.realRadical = sInf {P : Ideal A | I ≤ P ∧ P.IsPrime ∧ P.IsReal} := by
  refine le_antisymm (le_sInf fun P hP ↦ (realRadical_le_iff hP.2.2).2 hP.1) fun a ha ↦ ?_
  rw [mem_realRadical_iff]
  by_contra hI
  obtain ⟨P, hIP, hP, hPr, haP⟩ := exists_isPrime_isReal_notMem hI
  exact haP (mem_sInf.1 ha ⟨hIP, hP, hPr⟩)

end CommSemiring

/-- An ideal, two-sided if the ring is not commutative, is real exactly when the quotient by it is
formally real. -/
theorem isReal_iff_isFormallyReal_quotient {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided] :
    I.IsReal ↔ IsFormallyReal (A ⧸ I) := by
  rw [isReal_iff_forall_isSumSq]
  refine ⟨fun hI ↦ .of_eq_zero_of_mul_self_add fun {s b} hs h ↦ ?_, fun hF a s hs h ↦ ?_⟩
  · obtain ⟨n, q, rfl⟩ := TauCeti.isSumSq_iff_exists_eq_sum_sq.1 hs
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective b
    choose c hc using fun i ↦ Quotient.mk_surjective (q i)
    refine Quotient.eq_zero_iff_mem.2 (hI (by simpa only [sq] using .sum_mul_self Finset.univ c) ?_)
    rw [← Quotient.eq_zero_iff_mem, ← h]
    simp only [map_add, map_mul, map_sum, hc, sq]
  · rw [← Quotient.eq_zero_iff_mem, map_add, map_pow, sq] at h
    exact Quotient.eq_zero_iff_mem.1 <|
      IsFormallyReal.eq_zero_of_mul_self_add (hs.map (Quotient.mk I)) h

section CommRing

variable {A : Type*} [CommRing A]

/-- A real principal ideal generated by a non-zero-divisor with zero intersection of powers
implies that the ring is formally real. -/
theorem IsReal.isFormallyReal_of_span_singleton {x : A} (hx : x ∈ nonZeroDivisors A)
    (hreal : (span {x}).IsReal) (hsep : (⨅ n : ℕ, span {x} ^ n) = (⊥ : Ideal A)) :
    IsFormallyReal A := by
  have hbot : (⊥ : Ideal A).IsReal := by
    intro m a ha i
    have hsum : ∑ j, a j ^ 2 = 0 := Ideal.mem_bot.mp ha
    have hpow (n : ℕ) : ∀ j, x ^ n ∣ a j := by
      induction n with
      | zero => simp
      | succ n ih =>
        choose b hb using ih
        have hprod : (x ^ n) ^ 2 * ∑ j, b j ^ 2 = 0 := by
          simpa only [Finset.mul_sum, ← mul_pow, ← hb] using hsum
        have hsumB : ∑ j, b j ^ 2 = 0 :=
          (mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem (pow_mem hx n) 2)).mp hprod
        have hdiv (j : Fin m) : x ∣ b j :=
          mem_span_singleton.mp (hreal m b (hsumB ▸ zero_mem _) j)
        intro j
        rw [hb j, pow_succ]
        exact mul_dvd_mul_left _ (hdiv j)
    rw [← hsep, Submodule.mem_iInf]
    intro n
    simpa only [span_singleton_pow, mem_span_singleton] using hpow n i
  refine IsFormallyReal.of_eq_zero_of_mul_self_add fun {s a} hs h ↦ Ideal.mem_bot.mp ?_
  exact hbot.mem_of_sq_add_mem hs (by simpa only [sq, Ideal.mem_bot] using h)

variable (P : Ideal A)

/-- A prime ideal `P` is real exactly when a fraction field `K` of `A ⧸ P` is semireal
(Bochnak–Coste–Roy, Lemma 4.1.6, p. 84). That `P` is prime follows from the existence of `K`. -/
theorem isReal_iff_isSemireal (K : Type*) [Field K] [Algebra (A ⧸ P) K]
    [IsFractionRing (A ⧸ P) K] : P.IsReal ↔ IsSemireal K := by
  rw [isReal_iff_isFormallyReal_quotient, IsFractionRing.isFormallyReal_iff (A ⧸ P) K,
    isFormallyReal_iff_isSemireal]

/-- A prime ideal `P` is real exactly when the fraction field of `A ⧸ P` is semireal
(Bochnak–Coste–Roy, Lemma 4.1.6, p. 84). -/
theorem isReal_iff_isSemireal_fractionRing [P.IsPrime] :
    P.IsReal ↔ IsSemireal (FractionRing (A ⧸ P)) :=
  P.isReal_iff_isSemireal _

end CommRing

end Ideal
