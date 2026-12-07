/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Relation
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.RootsOfUnity.Closeness

/-!
# Adjacency of roots of unity

Habiro's rigidity theorem for the cyclotomic completions `R[q]^S` passes from a completion at the
order `n` to a single linear factor `q - ζ` at a primitive `n`-th root of unity `ζ`, along chains
of *adjacent* roots. Two elements `ζ`, `ζ'` of a commutative ring `R` are adjacent
(`TauCeti.RootAdjacent R ζ ζ'`) when they are equal, or when `ζ ^ p ^ e = ζ' ^ p ^ e` for a prime
`p` at which `R` is separated, that is `⋂ₖ pᵏR = 0` (Mathlib's `IsHausdorff`). For roots of unity
the second condition says that the ratio `ζ' / ζ` has `p`-power order.

Adjacent elements have a difference at which `R` is separated, since then
`(ζ - ζ') ^ p ^ e ∈ (p)`. For roots of unity in a domain the converse holds: if the ratio of the
roots has an order `d > 1` that is not a prime power, then `1 - ζ' / ζ` is a unit, and if
`d = p ^ e` then `p` is a multiple of `1 - ζ' / ζ`.

A set of elements is connected (`TauCeti.IsRootAdjConnected R Z`) when it is nonempty and any two
of its members are joined by a chain of adjacent elements inside it. The primitive `n`-th roots of
unity in a domain containing one are connected when the domain is separated at every odd prime
dividing `n`, and at `2` when `4 ∣ n`: one changes the prime-power parts of the exponent of a
primitive root one at a time. A factor `2` of `n` to the first power needs no hypothesis, since
changing the `2`-part of an exponent prime to `n` then changes nothing.

## Main definitions

* `TauCeti.RootAdjacent R ζ ζ'`: adjacency of two elements of `R`.
* `TauCeti.IsRootAdjConnected R Z`: connectedness of a set of elements of `R`.

## Main results

* `TauCeti.RootAdjacent.isHausdorff_span_sub`: `R` is separated at the difference of two adjacent
  elements.
* `TauCeti.rootAdjacent_iff_isHausdorff_span_sub`: two roots of unity in a domain are adjacent
  exactly when the domain is separated at their difference.
* `TauCeti.isRootAdjConnected_iff_exists`: a set is connected exactly when one of its members is
  joined to every other member.
* `TauCeti.isRootAdjConnected_setOf_isPrimitiveRoot`: the primitive `n`-th roots of unity in a
  domain separated at every odd prime dividing `n`, and at `2` when `4 ∣ n`, are connected.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, Lemma 5.1 and Theorem 5.1, pp. 1136–1137.
-/

public section

open Polynomial Relation

namespace TauCeti

variable (R : Type*) [CommRing R]

/-- Two elements `ζ`, `ζ'` of `R` are adjacent when they are equal, or when
`ζ ^ p ^ e = ζ' ^ p ^ e` for some `e` and some prime `p` at which `R` is separated. For roots of
unity this says that the ratio `ζ' / ζ` has order a power of a prime at which `R` is separated. -/
def RootAdjacent (ζ ζ' : R) : Prop :=
  ζ = ζ' ∨ ∃ p : ℕ, p.Prime ∧ (∃ e : ℕ, ζ ^ p ^ e = ζ' ^ p ^ e) ∧
    IsHausdorff (Ideal.span {(p : R)}) R

/-- A set of elements of `R` is connected when it is nonempty and any two of its members are
joined by a chain of adjacent elements lying in the set. -/
def IsRootAdjConnected (Z : Set R) : Prop :=
  Z.Nonempty ∧ ∀ ζ ∈ Z, ∀ ζ' ∈ Z,
    ReflTransGen (fun a b ↦ a ∈ Z ∧ b ∈ Z ∧ RootAdjacent R a b) ζ ζ'

variable {R}

/-- The defining property of `TauCeti.RootAdjacent`. -/
theorem rootAdjacent_iff {ζ ζ' : R} :
    RootAdjacent R ζ ζ' ↔ ζ = ζ' ∨ ∃ p : ℕ, p.Prime ∧ (∃ e : ℕ, ζ ^ p ^ e = ζ' ^ p ^ e) ∧
      IsHausdorff (Ideal.span {(p : R)}) R :=
  Iff.rfl

/-- Adjacency is reflexive. -/
@[refl, simp]
theorem RootAdjacent.refl (ζ : R) : RootAdjacent R ζ ζ :=
  .inl rfl

/-- Adjacency is symmetric. -/
@[symm]
theorem RootAdjacent.symm {ζ ζ' : R} (h : RootAdjacent R ζ ζ') : RootAdjacent R ζ' ζ :=
  Or.imp Eq.symm (fun ⟨p, hp, ⟨e, he⟩, hR⟩ ↦ ⟨p, hp, ⟨e, he.symm⟩, hR⟩) h

theorem rootAdjacent_comm {ζ ζ' : R} : RootAdjacent R ζ ζ' ↔ RootAdjacent R ζ' ζ :=
  ⟨.symm, .symm⟩

/-- Elements with equal `p ^ e`-th powers are adjacent when `R` is separated at the prime `p`. -/
theorem RootAdjacent.of_pow_prime_pow_eq {p e : ℕ} (hp : p.Prime) {ζ ζ' : R}
    (h : ζ ^ p ^ e = ζ' ^ p ^ e) (hR : IsHausdorff (Ideal.span {(p : R)}) R) :
    RootAdjacent R ζ ζ' :=
  .inr ⟨p, hp, ⟨e, h⟩, hR⟩

/-- The ring is separated at the difference of two adjacent elements: if
`ζ ^ p ^ e = ζ' ^ p ^ e`, then `(ζ - ζ') ^ p ^ e ∈ (p)`. -/
theorem RootAdjacent.isHausdorff_span_sub {ζ ζ' : R} (h : RootAdjacent R ζ ζ') :
    IsHausdorff (Ideal.span {ζ - ζ'}) R := by
  obtain rfl | ⟨p, hp, ⟨e, he⟩, hR⟩ := h
  · rw [sub_self, Ideal.span_singleton_eq_bot.mpr rfl]
    infer_instance
  · refine IsHausdorff.of_pow_le (I := Ideal.span {(p : R)}) (k := p ^ e) ?_
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    exact sub_pow_prime_pow_mem_span hp he

/-- Two roots of unity in a domain are adjacent exactly when the domain is separated at their
difference. -/
theorem rootAdjacent_iff_isHausdorff_span_sub [IsDomain R] {N : ℕ} (hN : N ≠ 0) {ζ ζ' : R}
    (hζ : ζ ^ N = 1) (hζ' : ζ' ^ N = 1) :
    RootAdjacent R ζ ζ' ↔ IsHausdorff (Ideal.span {ζ - ζ'}) R := by
  refine ⟨RootAdjacent.isHausdorff_span_sub, fun hR ↦ ?_⟩
  -- The ratio `ω = ζ' / ζ` is a primitive `d`-th root of unity, and `ζ - ζ' = ζ (1 - ω)`.
  obtain ⟨u, rfl⟩ : IsUnit ζ := IsUnit.of_pow_eq_one hζ hN
  set ω : R := ↑u⁻¹ * ζ' with hω
  have hζ'ω : ζ' = u * ω := by rw [hω, Units.mul_inv_cancel_left]
  have hωd : IsPrimitiveRoot ω (orderOf ω) := .orderOf ω
  have hu : u ^ N = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hζ, Units.val_one])
  have hd : 0 < orderOf ω := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨N, Nat.pos_of_ne_zero hN, by rw [hω, mul_pow, hζ', mul_one, ← Units.val_pow_eq_pow_val,
      inv_pow, hu, inv_one, Units.val_one]⟩)
  have : NeZero (orderOf ω) := ⟨hd.ne'⟩
  have : NeZero ((orderOf ω : ℕ) : R) := hωd.neZero'
  rw [hζ'ω, ← mul_one_sub, Ideal.span_singleton_mul_left_unit u.isUnit] at hR
  rcases eq_or_ne (orderOf ω) 1 with hd1 | hd1
  · exact .inl (by rw [hζ'ω, orderOf_eq_one_iff.mp hd1, mul_one])
  by_cases hpp : IsPrimePow (orderOf ω)
  · -- For `ω` of order `p ^ e`, `p = Φ_{p ^ e}(1) - Φ_{p ^ e}(ω)` is a multiple of `1 - ω`.
    obtain ⟨p, e, hp, he, hpe⟩ := (isPrimePow_nat_iff _).mp hpp
    have : Fact p.Prime := ⟨hp⟩
    refine .of_pow_prime_pow_eq hp (e := e) ?_ (hR.of_le ?_)
    · rw [hζ'ω, mul_pow, hpe, hωd.pow_eq_one, mul_one]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero he.ne'
      have hroot := (hωd.isRoot_cyclotomic hd).eq_zero
      rw [← hpe] at hroot
      rw [Ideal.span_singleton_le_span_singleton]
      simpa [eval_one_cyclotomic_prime_pow, hroot] using
        sub_dvd_eval_sub 1 ω (cyclotomic (p ^ (k + 1)) R)
  · -- Otherwise `1 - ω` is a unit, which no separation at `(1 - ω)` allows.
    exact absurd ((hωd.isRoot_cyclotomic hd).isUnit_one_sub_of_cyclotomic_of_not_isPrimePow hd1
      hpp) hR.not_isUnit_of_span_singleton

/-! ### Connected sets -/

/-- The defining property of `TauCeti.IsRootAdjConnected`. -/
theorem isRootAdjConnected_iff {Z : Set R} :
    IsRootAdjConnected R Z ↔ Z.Nonempty ∧ ∀ ζ ∈ Z, ∀ ζ' ∈ Z,
      ReflTransGen (fun a b ↦ a ∈ Z ∧ b ∈ Z ∧ RootAdjacent R a b) ζ ζ' :=
  Iff.rfl

theorem IsRootAdjConnected.nonempty {Z : Set R} (h : IsRootAdjConnected R Z) : Z.Nonempty :=
  h.1

theorem IsRootAdjConnected.reflTransGen {Z : Set R} (h : IsRootAdjConnected R Z) {ζ ζ' : R}
    (hζ : ζ ∈ Z) (hζ' : ζ' ∈ Z) :
    ReflTransGen (fun a b ↦ a ∈ Z ∧ b ∈ Z ∧ RootAdjacent R a b) ζ ζ' :=
  h.2 ζ hζ ζ' hζ'

/-- A set is connected exactly when one of its members is joined to every member by a chain of
adjacent elements inside the set. -/
theorem isRootAdjConnected_iff_exists {Z : Set R} :
    IsRootAdjConnected R Z ↔ ∃ ζ₀ ∈ Z, ∀ ζ ∈ Z,
      ReflTransGen (fun a b ↦ a ∈ Z ∧ b ∈ Z ∧ RootAdjacent R a b) ζ₀ ζ := by
  refine ⟨fun ⟨⟨ζ₀, hζ₀⟩, h⟩ ↦ ⟨ζ₀, hζ₀, fun ζ hζ ↦ h ζ₀ hζ₀ ζ hζ⟩, ?_⟩
  rintro ⟨ζ₀, hζ₀, h⟩
  -- Adjacency inside `Z` is symmetric, hence so are chains of it (`ReflTransGen.stdSymm`).
  have : Std.Symm (fun a b ↦ a ∈ Z ∧ b ∈ Z ∧ RootAdjacent R a b) :=
    ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  exact ⟨⟨ζ₀, hζ₀⟩, fun ζ hζ ζ' hζ' ↦ (symm (h ζ hζ)).trans (h ζ' hζ')⟩

@[simp]
theorem not_isRootAdjConnected_empty : ¬IsRootAdjConnected R ∅ :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

@[simp]
theorem isRootAdjConnected_singleton (ζ : R) : IsRootAdjConnected R {ζ} :=
  isRootAdjConnected_iff_exists.2 ⟨ζ, rfl, fun _ hξ ↦ Set.mem_singleton_iff.1 hξ ▸ .refl⟩

/-! ### Primitive roots of unity -/

section Primitive

variable {n : ℕ} {ζ : R}

/-- Changing the exponent of a primitive `n`-th root of unity by a multiple of the prime-to-`q`
part of `n` gives an adjacent root, when `R` is separated at `q` or `q ^ 2 ∤ n`. -/
private theorem rootAdjacent_pow_pow (hζ : IsPrimitiveRoot ζ n) {q a b : ℕ} (hq : q.Prime)
    (ha : a.Coprime n) (hb : b.Coprime n) (hab : a ≡ b [MOD n / q ^ n.factorization q])
    (hR : q ∣ n → (q ≠ 2 ∨ 4 ∣ n) → IsHausdorff (Ideal.span {(q : R)}) R) :
    RootAdjacent R (ζ ^ a) (ζ ^ b) := by
  have hpow (c d : ℕ) (h : c ≡ d [MOD n]) : ζ ^ c = ζ ^ d :=
    pow_eq_pow_of_modEq h hζ.pow_eq_one
  have hqn : n / q ^ n.factorization q * q ^ n.factorization q = n :=
    Nat.div_mul_cancel (Nat.ordProj_dvd n q)
  by_cases hsep : q ∣ n ∧ (q ≠ 2 ∨ 4 ∣ n)
  · refine .of_pow_prime_pow_eq hq (e := n.factorization q) ?_ (hR hsep.1 hsep.2)
    rw [← pow_mul, ← pow_mul]
    have h := hab.mul_right' (q ^ n.factorization q)
    rw [hqn] at h
    exact hpow _ _ h
  -- Otherwise `n` is prime to `q`, or `q = 2` divides `n` exactly once; then `a ≡ b [MOD n]`.
  refine .inl (hpow _ _ ?_)
  by_cases hqn' : q ∣ n
  · have hn0 : n ≠ 0 := by rintro rfl; simp at hsep
    obtain ⟨rfl, h4⟩ : q = 2 ∧ ¬4 ∣ n := by simpa [hqn'] using hsep
    have hv : n.factorization 2 = 1 := by
      have h1 := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp hqn'
      have h2 : ¬2 ^ 2 ∣ n := h4
      rw [Nat.prime_two.pow_dvd_iff_le_factorization hn0] at h2
      lia
    have hco : (n / 2).Coprime 2 := by
      simpa [hv] using (Nat.coprime_ordCompl Nat.prime_two hn0).symm
    rw [hv, pow_one] at hab hqn
    -- Both exponents are odd, so they also agree modulo `2`.
    have hodd (c : ℕ) (hc : c.Coprime n) : c % 2 = 1 :=
      Nat.odd_iff.mp (hc.coprime_dvd_right hqn').symm.odd_of_left
    have h2 : a ≡ b [MOD 2] := (hodd a ha).trans (hodd b hb).symm
    rw [← hqn]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨hab, h2⟩
  · rwa [Nat.factorization_eq_zero_of_not_dvd hqn', pow_zero, Nat.div_one] at hab

/-- Changing the prime-power parts of an exponent one prime of `S` at a time: if `a` is prime to
`n` and `a ≡ 1` modulo the full power of every prime dividing `n` outside `S`, then a chain of
adjacent primitive roots joins `ζ` to `ζ ^ a`. -/
private theorem reflTransGen_pow_of_modEq_one [NeZero n] (hζ : IsPrimitiveRoot ζ n)
    (hsep : ∀ p : ℕ, p.Prime → p ∣ n → (p ≠ 2 ∨ 4 ∣ n) → IsHausdorff (Ideal.span {(p : R)}) R)
    (S : Finset ℕ) (a : ℕ) (ha : a.Coprime n)
    (h : ∀ q ∈ n.primeFactors, q ∉ S → a ≡ 1 [MOD q ^ n.factorization q]) :
    ReflTransGen (fun x y ↦ x ∈ {ξ : R | IsPrimitiveRoot ξ n} ∧
      y ∈ {ξ : R | IsPrimitiveRoot ξ n} ∧ RootAdjacent R x y) ζ (ζ ^ a) := by
  have hn0 : n ≠ 0 := NeZero.ne n
  induction S using Finset.induction_on generalizing a with
  | empty =>
    -- `a ≡ 1` modulo every prime power dividing `n`, hence modulo `n`, and `ζ ^ a = ζ`.
    suffices h1 : 1 ≡ a [MOD n] by rw [pow_eq_pow_of_modEq h1.symm hζ.pow_eq_one, pow_one]
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · rw [Nat.coprime_zero_left] at ha
      exact ha ▸ Nat.modEq_one
    refine (Nat.modEq_iff_dvd' ha0).mpr ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
      fun p k hp hpk ↦ ?_)
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    have hpn : p ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p hk).trans hpk, hn0⟩
    exact (Nat.pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hn0).mp hpk)).trans
      ((Nat.modEq_iff_dvd' ha0).mp (h p hpn (by simp)).symm)
  | @insert q S hqS ih =>
    by_cases hq : q ∈ n.primeFactors
    swap
    · exact ih a ha fun p hp hpS ↦ h p hp (by simpa [hpS] using ne_of_mem_of_not_mem hp hq)
    -- Move the `q`-part of `a` to `1` by the Chinese remainder theorem, then change it back.
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hco : (n / q ^ n.factorization q).Coprime (q ^ n.factorization q) :=
      ((Nat.coprime_ordCompl hqp hn0).pow_left _).symm
    obtain ⟨a', ha'm, ha'q⟩ := Nat.chineseRemainder hco a 1
    have ha' : a'.Coprime n := by
      rw [← Nat.ordProj_mul_ordCompl_eq_self n q]
      refine Nat.Coprime.mul_right ?_ ?_ <;> rw [Nat.coprime_iff_gcd_eq_one]
      · exact (Nat.ModEq.gcd_eq ha'q).trans (Nat.gcd_one_left _)
      · exact (Nat.ModEq.gcd_eq ha'm).trans
          (Nat.coprime_iff_gcd_eq_one.mp (ha.coprime_dvd_right (Nat.ordCompl_dvd n q)))
    refine (ih a' ha' fun p hp hpS ↦ ?_).tail ⟨hζ.pow_of_coprime _ ha', hζ.pow_of_coprime _ ha,
      rootAdjacent_pow_pow hζ hqp ha' ha ha'm fun hqn hq2 ↦ hsep q hqp hqn hq2⟩
    rcases eq_or_ne p q with rfl | hpq
    · exact ha'q
    -- For `p ≠ q`, the full power of `p` dividing `n` divides `n / q ^ n.factorization q`.
    have hdvd : p ^ n.factorization p ∣ n / q ^ n.factorization q := by
      have := Nat.ordProj_dvd (n / q ^ n.factorization q) p
      rwa [Nat.factorization_ordCompl, Finsupp.erase_ne hpq] at this
    exact (Nat.ModEq.of_dvd hdvd ha'm).trans (h p hp (by simp [hpq, hpS]))

/-- **The primitive roots are connected** (Habiro, Lemma 5.1). Let `R` be a domain containing a
primitive `n`-th root of unity, with `n ≠ 0`, and separated at every odd prime dividing `n`, and
at `2` when `4 ∣ n`. Then the primitive `n`-th roots of unity in `R` form a connected set. -/
theorem isRootAdjConnected_setOf_isPrimitiveRoot [IsDomain R] [NeZero n]
    (hζ : IsPrimitiveRoot ζ n)
    (hsep : ∀ p : ℕ, p.Prime → p ∣ n → (p ≠ 2 ∨ 4 ∣ n) → IsHausdorff (Ideal.span {(p : R)}) R) :
    IsRootAdjConnected R {ξ : R | IsPrimitiveRoot ξ n} := by
  refine isRootAdjConnected_iff_exists.mpr ⟨ζ, hζ, fun ξ hξ ↦ ?_⟩
  obtain ⟨a, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ.pow_eq_one
  exact reflTransGen_pow_of_modEq_one hζ hsep n.primeFactors a
    ((hζ.pow_iff_coprime (NeZero.pos n) a).mp hξ) fun _ hq hqS ↦ absurd hq hqS

end Primitive

end TauCeti
