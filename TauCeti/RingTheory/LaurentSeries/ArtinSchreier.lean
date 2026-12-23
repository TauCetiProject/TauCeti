/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.HahnSeries.Multiplication
import TauCeti.Algebra.CharP.ArtinSchreier
import TauCeti.RingTheory.LaurentSeries.PowerSubSelf
import TauCeti.RingTheory.PowerSeries.Hensel

/-!
# Reduced Artin–Schreier representatives of Laurent series

Let `R` be a commutative ring of characteristic exponent `p`. The Artin–Schreier map
`w ↦ w ^ p - w` is additive on `R⸨X⸩` (`TauCeti.pow_sub_self_add_pow_sub_self`, through
`HahnSeries.expChar`). For `p = 1` this map is zero. Over a field of positive characteristic
`p`, a root of `T ^ p - T - u` generates a cyclic extension of `R⸨X⸩` of degree `p` when the
class of `u` modulo the image is nontrivial. We study when a class has a unique reduced
representative.

A Laurent series is *Artin–Schreier reduced* (`TauCeti.LaurentSeries.artinSchreierReduced`) if
its only nonzero coefficients sit at negative exponents not divisible by `p`: it has no constant
term, no term `aₙ Xⁿ` with `n > 0`, and no polar term `a X^{-pn}`. These form an additive
subgroup of `R⸨X⸩`.

* **Uniqueness.** Over a reduced ring, a nonzero series `w ^ p - w` is never reduced. Indeed,
  for `p > 1` a pole of `w` of order `m` gives a pole of `w ^ p - w` of order `p m`. Otherwise
  `w ^ p - w` is a power series, and a reduced power series vanishes
  (`TauCeti.LaurentSeries.pow_sub_self_eq_zero_of_mem_artinSchreierReduced`). So each class
  contains at most one reduced series. No characteristic hypothesis is needed.
* **Existence.** If the Frobenius of `R` and the map `a ↦ a ^ p - a` of `R` are surjective (for
  instance if `R` is an algebraically closed field of characteristic `p`), each class contains a
  reduced series (`TauCeti.LaurentSeries.exists_sub_pow_sub_self_mem_artinSchreierReduced`).
  For `p > 1` and surjective Frobenius, the second hypothesis can be weakened to solvability
  of the Artin–Schreier equation for the constant coefficient of the given series.
  The power series part is a value `w ^ p - w` with `w ∈ R⟦X⟧`
  by Hensel's lemma for the `X`-adically complete ring `R⟦X⟧`
  (`PowerSeries.exists_pow_sub_self_eq_of_constantCoeff_eq_pow_sub_self`), since
  `w ^ p - w - a` has derivative `-1`. The finitely many polar terms `e X^{-pm}` are
  replaced termwise by `e^{1/p} X^{-m}`, using `(e^{1/p} X^{-m}) ^ p = e X^{-pm}`.

Over a perfect ring on which `a ↦ a ^ p - a` is surjective, the reduced representative of `u` is
therefore well defined, and it is additive in `u`: it is the additive map
`TauCeti.LaurentSeries.artinSchreierReduction`, whose kernel is the image of the Artin–Schreier
map. In particular each of its coefficients is an additive invariant of Artin–Schreier classes,
a class is trivial exactly when its reduced representative vanishes
(`TauCeti.LaurentSeries.artinSchreierReduction_eq_zero_iff`), and the class of an integral series
is trivial (`TauCeti.LaurentSeries.artinSchreierReduction_ofPowerSeries`).

Over a field of characteristic `p`, existence for every input requires both surjectivity
hypotheses. A constant `a` must be a value `b ^ p - b` in the field, and
`TauCeti.not_exists_reduced_representative_single_sub_pow_sub_self` shows that `a X^{-p}` has no
reduced representative when `a` is not a `p`-th power.

## Main declarations

* `TauCeti.LaurentSeries.artinSchreierReduced R p`: the additive subgroup of reduced series.
* `TauCeti.LaurentSeries.pow_sub_self_eq_zero_of_mem_artinSchreierReduced` and
  `TauCeti.LaurentSeries.eq_of_mem_artinSchreierReduced_of_sub_eq_pow_sub_self`: uniqueness of
  reduced representatives.
* `TauCeti.LaurentSeries.exists_ofPowerSeries_eq_pow_sub_self`: if `R` has characteristic
  exponent `p` and every element of `R` is of the form `b ^ p - b`, then so is every integral
  Laurent series.
* In `TauCeti.LaurentSeries`, the theorem
  `exists_sub_pow_sub_self_mem_artinSchreierReduced_of_coeff_zero_eq_pow_sub_self`
  gives existence for `p > 1` with surjective Frobenius and a solvable constant term.
* `TauCeti.LaurentSeries.exists_sub_pow_sub_self_mem_artinSchreierReduced`: existence when
  both maps are surjective.
* `TauCeti.LaurentSeries.artinSchreierReduction`: the reduced representative, as an additive
  map, characterized by `TauCeti.LaurentSeries.artinSchreierReduction_eq_iff`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 3.7.8, for the reduction of a leading pole of order divisible by `p`.
* J.-P. Serre, *Local Fields*, GTM 67, Springer, 1979, Chapter II, §4, for Hensel's lemma.
-/

public section

open scoped LaurentSeries PowerSeries
open HahnSeries

namespace TauCeti.LaurentSeries

/-! ### Reduced series -/

section Reduced

variable (R : Type*) [AddGroup R] (p : ℕ)

/-- The **Artin–Schreier reduced** Laurent series for the exponent `p`: those whose coefficients
vanish at every exponent `n` with `0 ≤ n` or `p ∣ n`, so that their only terms are polar terms
`a X^{-n}` with `p ∤ n`. -/
def artinSchreierReduced : AddSubgroup R⸨X⸩ where
  carrier := {u | ∀ n : ℤ, 0 ≤ n ∨ (p : ℤ) ∣ n → u.coeff n = 0}
  zero_mem' _ _ := HahnSeries.coeff_zero
  add_mem' hu hv n hn := by rw [HahnSeries.coeff_add, hu n hn, hv n hn, add_zero]
  neg_mem' hu n hn := by rw [HahnSeries.coeff_neg, hu n hn, neg_zero]

variable {R p}

/-- A Laurent series is Artin–Schreier reduced when its coefficients vanish at the nonnegative
exponents and at the exponents divisible by `p`. -/
theorem mem_artinSchreierReduced_iff {u : R⸨X⸩} :
    u ∈ artinSchreierReduced R p ↔ ∀ n : ℤ, 0 ≤ n ∨ (p : ℤ) ∣ n → u.coeff n = 0 :=
  Iff.rfl

/-- A monomial `a Xⁿ` is reduced when `n` is negative and not divisible by `p`. -/
theorem single_mem_artinSchreierReduced {n : ℤ} (hn : n < 0) (hpn : ¬(p : ℤ) ∣ n) (a : R) :
    single n a ∈ artinSchreierReduced R p := by
  intro m hm
  refine coeff_single_of_ne ?_
  rintro rfl
  rcases hm with hm | hm
  · omega
  · exact hpn hm

end Reduced

/-! ### Uniqueness of reduced representatives -/

section Uniqueness

variable {R : Type*} [Ring R] [IsReduced R] {p : ℕ}

/-- **A reduced series is never a nonzero Artin–Schreier value.** Over a reduced ring, if
`w ^ p - w` is Artin–Schreier reduced then it vanishes: a pole of `w` of order `m` gives
`w ^ p - w` a pole of order `p m`, divisible by `p`, and otherwise `w ^ p - w` has no polar terms
at all. -/
theorem pow_sub_self_eq_zero_of_mem_artinSchreierReduced (hp : p ≠ 0) {w : R⸨X⸩}
    (hw : w ^ p - w ∈ artinSchreierReduced R p) : w ^ p - w = 0 := by
  rcases eq_or_ne p 1 with rfl | hp1
  · rw [pow_one, sub_self]
  by_cases hneg : w.order < 0
  · -- The leading coefficient of `w ^ p - w` is that of `w ^ p`, at `p * ord w`, a multiple of `p`.
    exact absurd (hw _ (Or.inr (dvd_mul_right _ _)))
      (coeff_orderTop_ne (laurentSeries_orderTop_pow_sub_self_of_order_neg (by omega) hneg))
  · -- Otherwise `w` is a power series, and so is `w ^ p - w`.
    obtain ⟨g, rfl⟩ := TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.2 fun n hn ↦
      coeff_eq_zero_of_lt_order (hn.trans_le (not_lt.1 hneg))
    have hg := TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.1
      (⟨g ^ p - g, by rw [map_sub, map_pow]⟩ : ofPowerSeries ℤ R g ^ p - ofPowerSeries ℤ R g ∈
        Set.range (ofPowerSeries ℤ R))
    ext n
    rcases lt_or_ge n 0 with hn | hn
    · exact hg n hn
    · exact hw n (Or.inl hn)

/-- **Uniqueness of reduced representatives.** Over a reduced ring, two Artin–Schreier reduced
Laurent series in the same Artin–Schreier class are equal. -/
theorem eq_of_mem_artinSchreierReduced_of_sub_eq_pow_sub_self (hp : p ≠ 0) {u v w : R⸨X⸩}
    (hu : u ∈ artinSchreierReduced R p) (hv : v ∈ artinSchreierReduced R p)
    (h : u - v = w ^ p - w) : u = v :=
  sub_eq_zero.1 <| h.trans <|
    pow_sub_self_eq_zero_of_mem_artinSchreierReduced hp (h ▸ sub_mem hu hv)

end Uniqueness

/-- Over any Laurent series field, `x ^ p - x` cannot equal the simple pole `X⁻¹` for `p > 1`. -/
theorem pow_sub_self_ne_inv_unitX {k : Type*} [Field k] {p : ℕ} (hp : 1 < p)
    (x : k⸨X⸩) : x ^ p - x ≠ ((unitX : k⸨X⸩ˣ) : k⸨X⸩)⁻¹ := by
  intro he
  apply inv_ne_zero (unitX : k⸨X⸩ˣ).ne_zero
  rw [← he]
  apply pow_sub_self_eq_zero_of_mem_artinSchreierReduced (by omega)
  rw [he, ← Units.val_inv_eq_inv_val, val_inv_unitX]
  refine single_mem_artinSchreierReduced (by decide) ?_ _
  rw [dvd_neg, ← Int.natCast_one, Int.natCast_dvd_natCast, Nat.dvd_one]
  omega

/-- For `p > 1`, the simple pole `X⁻¹` is never `x ^ p - x` over a Laurent series field.
The form with `1 * x` supplies the field instance for the quadratic algebra when `p = 2`. -/
instance fact_pow_ne_inv_unitX_add_one_mul {k : Type*} [Field k] {p : ℕ} [hp : Fact (1 < p)] :
    Fact (∀ x : k⸨X⸩, x ^ p ≠ ((unitX : k⸨X⸩ˣ) : k⸨X⸩)⁻¹ + 1 * x) :=
  ⟨fun x h ↦ pow_sub_self_ne_inv_unitX hp.out x (by rw [h, one_mul, add_sub_cancel_right])⟩

/-! ### Existence of reduced representatives -/

section Existence

variable {R : Type*} [CommRing R] {p : ℕ} [ExpChar R p]

/-- **Integral classes are trivial.** If `R` has characteristic exponent `p` and every element of
`R` is of the form `b ^ p - b`, then so is every integral Laurent series: the Artin–Schreier
equation is solved in `R⟦X⟧` by Hensel's lemma (`PowerSeries.exists_pow_sub_self_eq`). -/
theorem exists_ofPowerSeries_eq_pow_sub_self (hR : Function.Surjective fun a : R ↦ a ^ p - a)
    (g : R⟦X⟧) : ∃ w : R⸨X⸩, ofPowerSeries ℤ R g = w ^ p - w := by
  rcases expChar_is_prime_or_one R p with hp | rfl
  · have : CharP R p := (expChar_prime_iff R hp).mp inferInstance
    obtain ⟨g', hg'⟩ := g.exists_pow_sub_self_eq hR
    exact ⟨ofPowerSeries ℤ R g', by rw [← map_pow, ← map_sub, hg']⟩
  · have := subsingleton_of_surjective_pow_one_sub_self hR
    exact ⟨0, Subsingleton.elim _ _⟩

/-- Over a ring of positive prime characteristic with surjective Frobenius, a Laurent series
whose constant term is an Artin–Schreier value has a reduced representative. -/
theorem exists_sub_pow_sub_self_mem_artinSchreierReduced_of_coeff_zero_eq_pow_sub_self
    (hp : 1 < p) (hfrob : Function.Surjective (frobenius R p)) {u : R⸨X⸩} {a : R}
    (h₀ : u.coeff 0 = a ^ p - a) :
    ∃ w : R⸨X⸩, u - (w ^ p - w) ∈ artinSchreierReduced R p := by
  -- Bound only the pole orders divisible by p, since the other terms may stay.
  have hu : ∀ n : ℤ, n < -((-u.order).toNat : ℤ) → (p : ℤ) ∣ n → u.coeff n = 0 :=
    fun _ _ _ ↦ coeff_eq_zero_of_lt_order (by omega)
  generalize (-u.order).toNat = N at hu
  induction N generalizing u with
  | zero =>
    -- Split off the power series part and solve the Artin–Schreier equation there.
    obtain ⟨v, hv⟩ := TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff (f := u - truncLT 0 u) |>.2
      fun n hn ↦ by rw [HahnSeries.coeff_sub, coeff_truncLT_of_lt hn, sub_self]
    have : CharP R p := (expChar_is_prime_or_one R p).elim
      (fun h ↦ (expChar_prime_iff R h).mp inferInstance) (by omega)
    have hv₀ : PowerSeries.constantCoeff v = a ^ p - a := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← ofPowerSeries_apply_coeff (Γ := ℤ)]
      simp [hv, coeff_sub, h₀]
    obtain ⟨w, hw, -⟩ := PowerSeries.exists_pow_sub_self_eq_of_constantCoeff_eq_pow_sub_self hv₀
    refine ⟨ofPowerSeries ℤ R w, mem_artinSchreierReduced_iff.mpr fun n hn ↦ ?_⟩
    rw [← map_pow, ← map_sub, hw, hv, sub_sub_cancel]
    rcases lt_or_ge n 0 with hn0 | hn0
    · rw [coeff_truncLT_of_lt hn0]
      exact hu n (by simpa using hn0) (hn.resolve_left (not_le.2 hn0))
    · exact coeff_truncLT_of_le hn0 u
  | succ N ih =>
    by_cases hdvd : (p : ℤ) ∣ ((N + 1 : ℕ) : ℤ)
    · -- Replace the polar term `e X^{-pm}` by `e^{1/p} X^{-m}`.
      obtain ⟨m, hm⟩ := hdvd
      have hm0 : 0 < m := by
        have : (0 : ℤ) < p * m := by rw [← hm]; positivity
        exact pos_of_mul_pos_right this (by positivity)
      obtain ⟨b, hb⟩ := hfrob (u.coeff (-((N + 1 : ℕ) : ℤ)))
      have hsingle : (single (-m) b : R⸨X⸩) ^ p = single (-((N + 1 : ℕ) : ℤ))
          (u.coeff (-((N + 1 : ℕ) : ℤ))) := by
        rw [single_pow, ← hb, frobenius_def, nsmul_eq_mul, hm, mul_neg]
      have h₀' : (u - ((single (-m) b : R⸨X⸩) ^ p - single (-m) b)).coeff 0 = u.coeff 0 := by
        simp (disch := omega) only [hsingle, coeff_sub, coeff_single_of_ne, sub_zero]
      obtain ⟨w, hw⟩ := ih (h₀'.trans h₀) fun n hn hpn ↦ by
        have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp
        have hne : n ≠ -m := by
          rintro rfl
          push_cast at hm hn
          nlinarith [hp2]
        simp only [hsingle, coeff_sub, coeff_single_of_ne hne, sub_zero]
        rcases eq_or_ne n (-((N + 1 : ℕ) : ℤ)) with rfl | hn'
        · rw [coeff_single_same, sub_self]
        · rw [coeff_single_of_ne hn', sub_zero, hu n (by omega) hpn]
      refine ⟨w + single (-m) b, ?_⟩
      rwa [← pow_sub_self_add_pow_sub_self, sub_add_eq_sub_sub_swap]
    · refine ih h₀ fun n hn hpn ↦ hu n ?_ hpn
      have hle : n ≤ -((N + 1 : ℕ) : ℤ) := by omega
      rcases hle.lt_or_eq with h | rfl
      · exact h
      · exact absurd (dvd_neg.1 hpn) hdvd

/-- **Existence of reduced representatives.** If the Frobenius of `R` and the map `a ↦ a ^ p - a`
of `R` are surjective, every Laurent series `u` over `R` differs from an Artin–Schreier reduced
series by some `w ^ p - w`. -/
theorem exists_sub_pow_sub_self_mem_artinSchreierReduced
    (hfrob : Function.Surjective (frobenius R p))
    (hR : Function.Surjective fun a : R ↦ a ^ p - a) (u : R⸨X⸩) :
    ∃ w : R⸨X⸩, u - (w ^ p - w) ∈ artinSchreierReduced R p := by
  rcases expChar_is_prime_or_one R p with hp | rfl
  · obtain ⟨b, hb⟩ := hR (u.coeff 0)
    exact exists_sub_pow_sub_self_mem_artinSchreierReduced_of_coeff_zero_eq_pow_sub_self
      hp.one_lt hfrob hb.symm
  · have := subsingleton_of_surjective_pow_one_sub_self hR
    exact ⟨0, fun _ _ ↦ Subsingleton.elim _ _⟩

end Existence

/-! ### The reduced representative -/

section Reduction

variable {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p] [PerfectRing R p]
  (hR : Function.Surjective fun a : R ↦ a ^ p - a)

/-- The reduced representative of `u`, before it is shown to be additive. -/
private noncomputable def reducedRepresentative (u : R⸨X⸩) : R⸨X⸩ :=
  u - ((exists_sub_pow_sub_self_mem_artinSchreierReduced (surjective_frobenius R p) hR u).choose ^
    p - (exists_sub_pow_sub_self_mem_artinSchreierReduced (surjective_frobenius R p) hR u).choose)

/-- The reduced representative is Artin–Schreier reduced. -/
private theorem reducedRepresentative_mem (u : R⸨X⸩) :
    reducedRepresentative p hR u ∈ artinSchreierReduced R p :=
  (exists_sub_pow_sub_self_mem_artinSchreierReduced (surjective_frobenius R p) hR u).choose_spec

/-- A series differs from its reduced representative by an Artin–Schreier value. -/
private theorem exists_sub_reducedRepresentative_eq (u : R⸨X⸩) :
    ∃ w : R⸨X⸩, u - reducedRepresentative p hR u = w ^ p - w :=
  ⟨_, by rw [reducedRepresentative, sub_sub_cancel]⟩

/-- A reduced series in the Artin–Schreier class of `u` is its reduced representative. -/
private theorem reducedRepresentative_eq {u v : R⸨X⸩} (hv : v ∈ artinSchreierReduced R p)
    (h : ∃ w : R⸨X⸩, u - v = w ^ p - w) : reducedRepresentative p hR u = v := by
  have := isReduced_of_surjective_pow_sub_self p hR
  obtain ⟨w, hw⟩ := h
  obtain ⟨w₀, hw₀⟩ := exists_sub_reducedRepresentative_eq p hR u
  refine eq_of_mem_artinSchreierReduced_of_sub_eq_pow_sub_self (expChar_pos R p).ne'
    (reducedRepresentative_mem p hR u) hv (w := w - w₀) ?_
  rw [sub_pow_expChar]
  linear_combination hw - hw₀

/-- **The reduced Artin–Schreier representative** of a Laurent series `u` over a perfect ring `R`
of characteristic exponent `p` on which `a ↦ a ^ p - a` is surjective: the unique Artin–Schreier
reduced series that differs from `u` by some `w ^ p - w`
(`TauCeti.LaurentSeries.artinSchreierReduction_eq_iff`). It is additive, and its kernel is the
image of the Artin–Schreier map (`TauCeti.LaurentSeries.artinSchreierReduction_eq_zero_iff`). -/
noncomputable def artinSchreierReduction : R⸨X⸩ →+ R⸨X⸩ :=
  AddMonoidHom.mk' (reducedRepresentative p hR) fun u v ↦ by
    obtain ⟨w, hw⟩ := exists_sub_reducedRepresentative_eq p hR u
    obtain ⟨w', hw'⟩ := exists_sub_reducedRepresentative_eq p hR v
    refine reducedRepresentative_eq p hR (add_mem (reducedRepresentative_mem p hR u)
      (reducedRepresentative_mem p hR v)) ⟨w + w', ?_⟩
    rw [← pow_sub_self_add_pow_sub_self, ← hw, ← hw']
    abel

/-- The additive map `artinSchreierReduction` evaluates to the reduced representative. -/
private theorem artinSchreierReduction_apply (u : R⸨X⸩) :
    artinSchreierReduction p hR u = reducedRepresentative p hR u := by
  rw [artinSchreierReduction, AddMonoidHom.mk'_apply]

variable {p hR}

/-- **Characterization of the reduced representative**: it is the Artin–Schreier reduced series
`v` such that `u - v` is of the form `w ^ p - w`. -/
theorem artinSchreierReduction_eq_iff {u v : R⸨X⸩} :
    artinSchreierReduction p hR u = v ↔
      v ∈ artinSchreierReduced R p ∧ ∃ w : R⸨X⸩, u - v = w ^ p - w := by
  rw [artinSchreierReduction_apply]
  refine ⟨?_, fun h ↦ reducedRepresentative_eq p hR h.1 h.2⟩
  rintro rfl
  exact ⟨reducedRepresentative_mem p hR u, exists_sub_reducedRepresentative_eq p hR u⟩

variable (p hR)

/-- The reduced representative is Artin–Schreier reduced. -/
@[simp]
theorem artinSchreierReduction_mem (u : R⸨X⸩) :
    artinSchreierReduction p hR u ∈ artinSchreierReduced R p :=
  (artinSchreierReduction_eq_iff.1 rfl).1

/-- A series differs from its reduced representative by an Artin–Schreier value. -/
theorem exists_sub_artinSchreierReduction_eq (u : R⸨X⸩) :
    ∃ w : R⸨X⸩, u - artinSchreierReduction p hR u = w ^ p - w :=
  (artinSchreierReduction_eq_iff.1 rfl).2

/-- A reduced series is its own reduced representative. -/
@[simp]
theorem artinSchreierReduction_of_mem {u : R⸨X⸩} (hu : u ∈ artinSchreierReduced R p) :
    artinSchreierReduction p hR u = u :=
  artinSchreierReduction_eq_iff.2 ⟨hu, 0, by simp [zero_pow (expChar_pos R p).ne']⟩

/-- Two Laurent series have the same reduced representative exactly when they lie in the same
Artin–Schreier class. -/
theorem artinSchreierReduction_eq_artinSchreierReduction_iff {u v : R⸨X⸩} :
    artinSchreierReduction p hR u = artinSchreierReduction p hR v ↔
      ∃ w : R⸨X⸩, u - v = w ^ p - w := by
  rw [← sub_eq_zero, ← map_sub, artinSchreierReduction_eq_iff]
  simp [(artinSchreierReduced R p).zero_mem]

/-- A Laurent series lies in the image of the Artin–Schreier map exactly when its reduced
representative vanishes. -/
theorem artinSchreierReduction_eq_zero_iff {u : R⸨X⸩} :
    artinSchreierReduction p hR u = 0 ↔ ∃ w : R⸨X⸩, u = w ^ p - w := by
  simp [artinSchreierReduction_eq_iff, (artinSchreierReduced R p).zero_mem]

/-- The Artin–Schreier values `w ^ p - w` have reduced representative zero. -/
@[simp]
theorem artinSchreierReduction_pow_sub_self (w : R⸨X⸩) :
    artinSchreierReduction p hR (w ^ p - w) = 0 :=
  (artinSchreierReduction_eq_zero_iff p hR).2 ⟨w, rfl⟩

/-- An integral Laurent series, the image of a power series, has reduced representative zero:
its Artin–Schreier class is trivial. -/
@[simp]
theorem artinSchreierReduction_ofPowerSeries (g : R⟦X⟧) :
    artinSchreierReduction p hR (ofPowerSeries ℤ R g) = 0 :=
  (artinSchreierReduction_eq_zero_iff p hR).2 (exists_ofPowerSeries_eq_pow_sub_self hR g)

end Reduction

end TauCeti.LaurentSeries
