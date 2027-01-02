/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Big.Basic
import TauCeti.RingTheory.WittVector.Big.Verschiebung

/-!
# Selecting coordinates of big Witt vectors

For a predicate `P` on the natural numbers, `select P x` keeps the coordinates `x_n` with `P n` and
replaces the others by zero. Although addition of big Witt vectors is not coordinatewise, a big Witt
vector is the sum `select P x + select (¬ P ·) x`, and more generally two big Witt vectors with
disjoint supports are added coordinate by coordinate. The truncation set may be infinite. These
facts split a big Witt vector according to divisibility properties of its indices.

## Main definitions

* `TauCeti.BigWittVector.select P x`: the coordinates of `x` at the indices satisfying `P`.

## Main results

* `TauCeti.BigWittVector.select_add_select_not`: `x` is the sum of its two complementary selections.
* `TauCeti.BigWittVector.coeff_add_of_disjoint`: big Witt vectors with disjoint supports add
  coordinatewise.
* `TauCeti.BigWittVector.coeff_add_of_forall_dvd`: the coordinates at `n` add if the supports are
  disjoint on the proper divisors of `n`.
* `TauCeti.BigWittVector.coeff_natCast_mul_of_forall_dvd`: the coordinate of `n * x` at `k` is
  `n * x_k` if the coordinates of `x` at the proper divisors of `k` vanish.
* `TauCeti.BigWittVector.isNilpotent_natCast_iff`: for a finite nonempty truncation set `S`, a
  natural number is nilpotent in `W_S(R)` exactly when it is nilpotent in `R`.

## References

The definition and the first two results are the analogues for big Witt vectors of
`WittVector.select`, `WittVector.select_add_select_not` and `WittVector.coeff_add_of_disjoint` in
Mathlib's `Mathlib/RingTheory/WittVector/InitTail.lean`, by J. Commelin and R. Y. Lewis.
-/

public section

noncomputable section

namespace TauCeti.BigWittVector

open BigWitt _root_.MvPolynomial

variable {S T : TruncationSet} {R R' : Type*} [CommRing R] [CommRing R']

open scoped Classical in
/-- The big Witt vector with the coordinates `x_n` for the indices `n` satisfying `P`, and zero at
all other indices. -/
def select (P : ℕ → Prop) (x : BigWittVector S R) : BigWittVector S R :=
  mk' fun n ↦ if P n then x.coeff n else 0

@[simp]
theorem coeff_select (P : ℕ → Prop) [DecidablePred P] (x : BigWittVector S R) (n : ℕ) :
    (select P x).coeff n = if P n then x.coeff n else 0 := by
  by_cases hn : n ∈ S
  · simp [select, hn]
  · simp [coeff_eq_zero_of_notMem _ n hn]

/-- Selecting coordinates commutes with coefficient homomorphisms. -/
theorem map_select (P : ℕ → Prop) (f : R →+* R') (x : BigWittVector S R) :
    map f (select P x) = select P (map f x) := by
  classical
  ext n
  simp [apply_ite f]

/-- Selecting coordinates commutes with restriction to smaller truncation sets. -/
theorem restrict_select (P : ℕ → Prop) (h : T ≤ S) (x : BigWittVector S R) :
    restrict h (select P x) = select P (restrict h x) := by
  classical
  ext n
  by_cases hn : n ∈ T
  · simp [hn]
  · simp [coeff_eq_zero_of_notMem _ n hn]

private theorem ghostMap_select_add_select_not (P : ℕ → Prop) (x : BigWittVector S R) :
    ghostMap (select P x + select (¬ P ·) x) = ghostMap x := by
  classical
  funext n
  rw [map_add, Pi.add_apply]
  simp only [ghostMap_apply, ghostPolynomial_eq_sum, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd₀ : (n : ℕ) / d ≠ 0 :=
    (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
  by_cases hP : P d <;> simp [hP, hd₀]

/-- A big Witt vector is the sum of its coordinates satisfying `P` and of the remaining ones. -/
@[simp]
theorem select_add_select_not (P : ℕ → Prop) (x : BigWittVector S R) :
    select P x + select (¬ P ·) x = x := by
  obtain ⟨x, rfl⟩ := map_surjective (counit R) (counit_surjective R) x
  simpa only [map_add, map_select] using
    map_counit_eq_of_ghostMap_eq (ghostMap_select_add_select_not P x)

/-- Big Witt vectors with disjoint supports are added coordinate by coordinate. -/
theorem coeff_add_of_disjoint (x y : BigWittVector S R)
    (h : ∀ n, x.coeff n = 0 ∨ y.coeff n = 0) (n : ℕ) :
    (x + y).coeff n = x.coeff n + y.coeff n := by
  classical
  let z : BigWittVector S R := mk' (x.coeff + y.coeff)
  have hz (m : ℕ) : z.coeff m = x.coeff m + y.coeff m := by
    by_cases hm : m ∈ S
    · simp [z, hm]
    · simp [coeff_eq_zero_of_notMem _ m hm]
  have hx : select (y.coeff · = 0) z = x := by
    ext m
    by_cases hm : y.coeff m = 0
    · simp [hz, hm]
    · simp [hm, (h m).resolve_right hm]
  have hy : select (¬ y.coeff · = 0) z = y := by
    ext m
    by_cases hm : y.coeff m = 0
    · simp [hm]
    · simp [hz, hm, (h m).resolve_right hm]
  rw [← hz, ← select_add_select_not (y.coeff · = 0) z, hx, hy]

/-- The `n`-th coordinate of a sum is the sum of the `n`-th coordinates if, for every proper divisor
`d` of `n`, one of the two `d`-th coordinates vanishes. -/
theorem coeff_add_of_forall_dvd {x y : BigWittVector S R} {n : ℕ}
    (h : ∀ d, d ∣ n → d ≠ n → x.coeff d = 0 ∨ y.coeff d = 0) :
    (x + y).coeff n = x.coeff n + y.coeff n := by
  classical
  by_cases hn : n ∈ S
  swap
  · simp [coeff_eq_zero_of_notMem _ n hn]
  -- Restrict to the divisors of `n` and split off the `n`-th coordinates, the values of `V_n`.
  have hle := (TruncationSet.divisors_le_iff (S.ne_zero_of_mem hn)).2 hn
  have hn' := TruncationSet.mem_divisors_self (S.ne_zero_of_mem hn)
  have h₁ : 1 ∈ TruncationSet.divisors n / n := TruncationSet.one_mem_div_iff.2 hn'
  have hV (z : BigWittVector S R) : select (· = n) (restrict hle z) =
      verschiebung n (mk' fun _ ↦ z.coeff n) := by
    ext m
    by_cases hm : m = n
    · subst hm
      simp [coeff_verschiebung, hn', h₁, Nat.div_self (S.pos_of_mem hn)]
    · by_cases hmn : m ∈ TruncationSet.divisors n
      · have : ¬ n ∣ m := fun hd ↦ hm (Nat.dvd_antisymm (TruncationSet.mem_divisors.1 hmn).1 hd)
        simp [hm, this]
      · simp [coeff_eq_zero_of_notMem _ m hmn]
  have hadd : restrict hle (x + y) =
      verschiebung n (mk' (fun _ ↦ x.coeff n) + mk' fun _ ↦ y.coeff n) +
        (select (¬ · = n) (restrict hle x) + select (¬ · = n) (restrict hle y)) := by
    rw [map_add, map_add, ← hV, ← hV, add_add_add_comm, select_add_select_not,
      select_add_select_not]
  have hlow (m : ℕ) : (select (¬ · = n) (restrict hle x)).coeff m = 0 ∨
      (select (¬ · = n) (restrict hle y)).coeff m = 0 := by
    by_cases hmn : m ∈ TruncationSet.divisors n
    · by_cases hm : m = n
      · simp [hm]
      · simpa [hm, hmn] using h m (TruncationSet.mem_divisors.1 hmn).1 hm
    · exact Or.inl (coeff_eq_zero_of_notMem _ m hmn)
  rw [← coeff_restrict_of_mem hle _ hn', hadd, coeff_add_of_disjoint _ _ fun m ↦ ?_,
    coeff_add_of_disjoint _ _ hlow]
  · have hone := congrFun (map_add ghostMap (mk' (S := TruncationSet.divisors n / n) fun _ ↦
      x.coeff n) (mk' fun _ ↦ y.coeff n)) ⟨1, h₁⟩
    rw [coeff_verschiebung, ite_eq_left dvd_rfl, Nat.div_self (S.pos_of_mem hn)]
    simpa [ghostMap_apply, h₁] using hone
  · rw [coeff_add_of_disjoint _ _ hlow]
    by_cases hm : m = n
    · simp [hm]
    · by_cases hd : n ∣ m
      · have hmn : m ∉ TruncationSet.divisors n := fun hmn ↦
          hm (Nat.dvd_antisymm (TruncationSet.mem_divisors.1 hmn).1 hd)
        exact Or.inl (coeff_eq_zero_of_notMem _ m hmn)
      · exact Or.inl (coeff_verschiebung_of_not_dvd n _ hd)

/-- If the coordinates of `x` at the proper divisors of `k` vanish, multiplication by a natural
number `n` multiplies the coordinate at `k` by `n`. -/
theorem coeff_natCast_mul_of_forall_dvd {k : ℕ} (n : ℕ) {x : BigWittVector S R}
    (h : ∀ d, d ∣ k → d ≠ k → x.coeff d = 0) : ((n : BigWittVector S R) * x).coeff k =
      n * x.coeff k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul,
      coeff_add_of_forall_dvd fun d hd hne ↦ Or.inr (h d hd hne), ih, Nat.cast_succ, add_mul,
      one_mul]

/-- If `n ^ r = 0` in `R`, then `n ^ (r * N) = 0` in `W_S(R)` for every `S` contained in
`{1, …, N}`. -/
theorem natCast_pow_mul_eq_zero {n r N : ℕ} (hn : (n : R) ^ r = 0) (hS : S ≤ TruncationSet.Ioc N) :
    (n : BigWittVector S R) ^ (r * N) = 0 := by
  -- each factor `n ^ r` kills one more coordinate
  suffices h : ∀ k, ∀ d ∈ S, d ≤ k → ((n : BigWittVector S R) ^ (r * k)).coeff d = 0 by
    refine ext fun d ↦ ?_
    by_cases hd : d ∈ S
    · rw [h N d hd (TruncationSet.mem_Ioc.1 (hS hd)).2, coeff_zero]
    · rw [coeff_eq_zero_of_notMem _ d hd, coeff_zero]
  intro k
  induction k with
  | zero => exact fun d hd hd₀ ↦ absurd hd₀ (S.pos_of_mem hd).not_ge
  | succ k ih =>
    intro d hd hdk
    rw [Nat.mul_succ, pow_add, mul_comm, ← Nat.cast_pow, coeff_natCast_mul_of_forall_dvd _
      fun e he hne ↦ ih e (S.mem_of_dvd hd he) (Nat.le_of_lt_succ
        (((Nat.le_of_dvd (S.pos_of_mem hd) he).lt_of_ne hne).trans_le hdk)),
      Nat.cast_pow, hn, zero_mul]

/-- A natural number is nilpotent in `W_S(R)`, for a finite nonempty truncation set `S`, exactly
when it is nilpotent in `R`. -/
theorem isNilpotent_natCast_iff {n : ℕ} (hS : (S : Set ℕ).Finite) (h1 : 1 ∈ S) :
    IsNilpotent (n : BigWittVector S R) ↔ IsNilpotent (n : R) := by
  refine ⟨fun h ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · simpa using h.map ((Pi.evalRingHom _ ⟨1, h1⟩).comp (ghostMap (S := S) (R := R)))
  · obtain ⟨N, hN⟩ := hS.bddAbove
    exact ⟨_, natCast_pow_mul_eq_zero hr fun d hd ↦
      TruncationSet.mem_Ioc.2 ⟨S.pos_of_mem hd, hN hd⟩⟩

end TauCeti.BigWittVector
