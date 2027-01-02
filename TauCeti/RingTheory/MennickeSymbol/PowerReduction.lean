/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import TauCeti.RingTheory.MennickeSymbol.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.LinearCombination
import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom
import TauCeti.RingTheory.MennickeSymbol.Reciprocity

/-!
# Power reduction for Mennicke symbols

A Mennicke symbol `[b/a]` depends only on `b` modulo `a`, and for `q ∈ I` dividing `a - 1` the map
`c ↦ [c q / a]` is a homomorphism on the units modulo `a` (`Ideal.MennickeGroup.unitsHom`). So
`[b/a]` is an `n`-th power as soon as `b` is congruent modulo `a` to an `n`-th power times such a
`q`.

If `A ⧸ a` is a finite field and `ℓ` is a prime number, an element `e` with `q e ^ (ℓ ^ k) ∣ a - 1`
that is not an `ℓ ^ (j + 1)`-th power modulo `a` weakens the condition on `b`. It is then enough
that `b / q` is an `ℓ ^ j`-th power modulo `a` for `[b/a]` to be an `ℓ ^ k`-th power: the group
`(A ⧸ a)ˣ` is cyclic, so `b / q` is an `ℓ ^ k`-th power times some `e ^ i` with `i < ℓ ^ k`, and
`q e ^ i` still divides `a - 1`. For `j = 0` there is no condition on `b`. Bass, Milnor and Serre
use this to show that over most arithmetic rings every symbol is trivial, and to bound the symbols
over the remaining ones.

## Main results

* `Ideal.IsMennickeSymbol.exists_eq_pow_of_dvd_snd_sub_pow_mul`: `[b/a]` is an `n`-th power if
  `b ≡ cⁿ q` modulo `a`, where `q ∈ I` divides `a - 1`.
* `Ideal.IsMennickeSymbol.exists_eq_pow_of_forall_not_dvd_pow_sub`: `[b/a]` is an `ℓ ^ k`-th power
  if `A ⧸ a` is a finite field in which `e` is not an `ℓ ^ (j + 1)`-th power, `q e ^ (ℓ ^ k)`
  divides `a - 1` for some `q ∈ I`, and `b ≡ c ^ (ℓ ^ j) q` modulo `a`.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, §3, the proof of
  Theorems 3.5 and 3.6.
-/

public section

namespace Ideal.IsMennickeSymbol

variable {A C : Type*} [CommRing A] [Group C] {I : Ideal A} {s : MennickePair I → C}

/-- **A symbol whose numerator is an `n`-th power up to a trivial factor is an `n`-th power.** If
`q ∈ I` divides `a - 1` and `b ≡ cⁿ q` modulo `a`, then `[b/a]` is the `n`-th power of a symbol with
the same denominator. -/
theorem exists_eq_pow_of_dvd_snd_sub_pow_mul (hs : IsMennickeSymbol s) {p : MennickePair I}
    {c q : A} (n : ℕ) (hq : q ∈ I) (hqa : q ∣ p.fst - 1) (hdvd : p.fst ∣ p.snd - c ^ n * q) :
    ∃ p' : MennickePair I, p'.fst = p.fst ∧ s p = s p' ^ n := by
  have hcop : IsCoprime p.fst (c ^ n * q) := by
    obtain ⟨t, ht⟩ := hdvd
    convert p.isCoprime.add_mul_left_right (-t) using 1
    linear_combination -ht
  let r : MennickePair I := ⟨p.fst, c ^ n * q, p.fst_sub_one_mem, I.mul_mem_left _ hq, hcop⟩
  rw [hs.map_eq_of_dvd_snd_sub (p := r) (q := p) rfl hdvd]
  obtain rfl | hn := eq_or_ne n 0
  · exact ⟨p, rfl, (hs.map_eq_one_of_dvd_fst_sub isUnit_one (by simpa [r] using hqa)).trans
      (pow_zero _).symm⟩
  have hc : IsCoprime p.fst c := (IsCoprime.pow_right_iff hn.pos).mp hcop.of_mul_right_left
  let p' : MennickePair I := ⟨p.fst, c * q, p.fst_sub_one_mem, I.mul_mem_left _ hq,
    hc.mul_right hcop.of_mul_right_right⟩
  refine ⟨p', rfl, ?_⟩
  -- Both symbols are values of the homomorphism `(A ⧸ a)ˣ →* C_I`, `b ↦ [b q / a]`.
  obtain ⟨u, hu⟩ := Quotient.isUnit_mk_span_singleton_iff.mpr hc
  have h : MennickeGroup.of r = MennickeGroup.of p' ^ n := by
    rw [← MennickeGroup.unitsHom_apply p.fst_sub_one_mem (p := p') hu hq hqa rfl rfl, ← map_pow]
    exact (MennickeGroup.unitsHom_apply _ (p := r) (u := u ^ n) (b := c ^ n) (by simp [hu])
      hq hqa rfl rfl).symm
  simpa using congrArg (MennickeGroup.lift ⟨s, hs⟩) h

/-- **Power reduction at a prime denominator.** Let `ℓ` be a prime number and let `(a, b)` be a pair
of level `I` such that `A ⧸ a` is a finite field. Suppose that `e ∈ A` is not an `ℓ ^ (j + 1)`-th
power modulo `a`, that `q e ^ (ℓ ^ k)` divides `a - 1` for some `q ∈ I`, and that `b` is congruent
to `c ^ (ℓ ^ j) q` modulo `a`. Then `[b/a]` is the `ℓ ^ k`-th power of a symbol with the same
denominator. For `j = 0` such a `c` always exists, as `q` is invertible modulo `a`. -/
theorem exists_eq_pow_of_forall_not_dvd_pow_sub (hs : IsMennickeSymbol s) {p : MennickePair I}
    [(span {p.fst}).IsMaximal] [Finite (A ⧸ span {p.fst})] {ℓ : ℕ} (hℓ : ℓ.Prime) {j k : ℕ}
    {c e q : A} (he : ∀ x : A, ¬ p.fst ∣ x ^ ℓ ^ (j + 1) - e) (hq : q ∈ I)
    (hqa : q * e ^ ℓ ^ k ∣ p.fst - 1) (hdvd : p.fst ∣ p.snd - c ^ ℓ ^ j * q) :
    ∃ p' : MennickePair I, p'.fst = p.fst ∧ s p = s p' ^ ℓ ^ k := by
  let := Quotient.field (span {p.fst})
  have hunit {x : A} (hx : IsCoprime p.fst x) : ∃ u : (A ⧸ span {p.fst})ˣ,
      (u : A ⧸ span {p.fst}) = Quotient.mk _ x :=
    Quotient.isUnit_mk_span_singleton_iff.mpr hx
  have hpow (n : ℕ) : ℓ ^ n ≠ 0 := pow_ne_zero n hℓ.ne_zero
  obtain ⟨uc, huc⟩ := hunit (x := c) <| (IsCoprime.pow_right_iff (hpow j).pos).mp <| by
    obtain ⟨t, ht⟩ := hdvd
    refine IsCoprime.of_mul_right_left (z := q) ?_
    convert p.isCoprime.add_mul_left_right (-t) using 1
    linear_combination -ht
  obtain ⟨ue, hue⟩ := hunit (x := e) <| by
    obtain ⟨t, ht⟩ := (dvd_pow_self e (hpow k)).trans (dvd_of_mul_left_dvd hqa)
    exact ⟨1, -t, by linear_combination ht⟩
  -- In the cyclic group `(A ⧸ a)ˣ`, write `c ^ (ℓ ^ j) = d ^ (ℓ ^ k) e ^ i` with `i < ℓ ^ k`.
  obtain ⟨i, hi, y, hy⟩ := IsCyclic.exists_pow_mul_pow_eq_pow_of_forall_pow_ne hℓ (e := ue)
    (fun y hy ↦ by
      obtain ⟨x, hx⟩ := Quotient.mk_surjective (y : A ⧸ span {p.fst})
      refine he x (mem_span_singleton.mp (Quotient.eq.mp ?_))
      rw [map_pow, hx, ← hue, ← hy, Units.val_pow_eq_pow_val]) k uc
  obtain ⟨d, hd⟩ := Quotient.mk_surjective (y : A ⧸ span {p.fst})
  refine hs.exists_eq_pow_of_dvd_snd_sub_pow_mul (c := d) (q := q * e ^ i) (ℓ ^ k)
    (I.mul_mem_right _ hq) ((mul_dvd_mul_left q (pow_dvd_pow e hi.le)).trans hqa) ?_
  have h := congrArg Units.val hy
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, huc, hue, ← hd] at h
  rw [← mem_span_singleton, ← Quotient.eq] at hdvd ⊢
  rw [hdvd, map_mul, map_pow, ← h]
  simp only [map_mul, map_pow]
  ring

end Ideal.IsMennickeSymbol
