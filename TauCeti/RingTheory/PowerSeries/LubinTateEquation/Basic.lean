/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.Dvd
import TauCeti.RingTheory.PowerSeries.SubringCoeff
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Power series with `Y(π z) = π G(Y)`

Let `π` be an element of a local ring `R` in its maximal ideal, `G = Z + ⋯` a power series over
`R`, and `Y` a power series without constant term over an `R`-algebra `S` satisfying the
functional equation `Y(π z) = π G(Y(z))`. In degree `n ≥ 2` the equation reads
`π (π ^ (n - 1) - 1) Yₙ = π cₙ`, where `cₙ` only involves the coefficients of `Y` below degree `n`
and those of `G`; as `π ^ (n - 1) - 1` is a unit of `R`, all coefficients of `Y` are integral,
that is, lie in the image of `R`, as soon as the linear one does
(`PowerSeries.coeff_mem_range_of_rescale_eq_smul_subst`).

If moreover `G ≡ Z - Z ^ q` modulo `π`, then reading the functional equation modulo `π` gives
`Y - Y ^ q ≡ z` modulo `π` (`PowerSeries.C_dvd_sub_pow_sub_X_of_rescale_eq_smul_subst`). When `π`
divides a prime `p` and `q` is a power `p ^ f`, `f ≠ 0`, this congruence determines `Y` modulo
`π`: over a ring of characteristic `p`, the series `∑_{j ≥ 0} X ^ (q ^ j)`
(`PowerSeries.sumXPowPow`) is the only `S` without constant term with `S - S ^ q = X`, as
`S ↦ S ^ q` is additive and moves every nonzero term to a higher degree.

Equations of this shape arise for formal groups of Lubin–Tate type, on which multiplication by
a uniformiser `π` of a local field with residue field of `q` elements is a series `π Z + ⋯`
congruent to `Z ^ q` modulo `π`: the results here give the integrality of a parameter `Y` solving
such an equation, and its reduction modulo `π`.

## Main definitions

* `PowerSeries.sumXPowPow R q`: the power series `∑_{j ≥ 0} X ^ (q ^ j)`.

## Main results

* `PowerSeries.coeff_mem_range_of_rescale_eq_smul_subst`: a solution of `Y(π z) = π G(Y)` with
  integral linear coefficient is integral.
* `PowerSeries.C_dvd_sub_pow_sub_X_of_rescale_eq_smul_subst`: if `G ≡ Z - Z ^ q` modulo `π`, a
  solution `Y = z + ⋯` satisfies `Y - Y ^ q ≡ z` modulo `π`.
* `PowerSeries.sumXPowPow_sub_pow`, `PowerSeries.eq_sumXPowPow_of_sub_pow_eq_X`: in
  characteristic `p` and for `q = p ^ f`, `f ≠ 0`, the series `∑_j X ^ (q ^ j)` is the unique
  solution without constant term of `S - S ^ q = X`.
* `PowerSeries.C_dvd_sub_sumXPowPow_of_C_dvd_sub_pow_sub_X`: if `π ∣ p`, a series `S` without
  constant term with `S - S ^ q ≡ X` modulo `π` is `∑_j X ^ (q ^ j)` modulo `π`.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387, for the functional equation `Y(π z) = π G(Y)` and the congruence
  `[π](Z) ≡ Z ^ q`.
* The formal proof of the generalized Riemann hypothesis at <https://github.com/lsernau/grh-lean>
  (Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh/src/Lib/CM/FormalGroup/IntegralParameter.lean` (`New.mem_range_seriesToCp_of_rescale_eq`,
  `New.C_dvd_sub_pow_sub_X_of_rescale_eq`, `New.dvd_coeff_sub_of_C_dvd_sub_pow_sub_X`), for these
  statements; no code was copied.
-/

public section

open Finset

namespace PowerSeries

section Integrality

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- **Integrality of a solution of `Y(π z) = π G(Y)`.** Let `π` lie in the maximal ideal of a
local ring `R`, with image `π` in an `R`-algebra `S` that is not a zero divisor, and let `G` be a
power series over `R` with linear coefficient `1`. If a power series `Y` over `S` without constant
term satisfies `Y(π z) = π G(Y)` and its linear coefficient is the image of an element of `R`,
then so is every coefficient of `Y`. -/
theorem coeff_mem_range_of_rescale_eq_smul_subst [IsLocalRing R] {π : R}
    (hπ : π ∈ IsLocalRing.maximalIdeal R) (hπS : IsLeftRegular (algebraMap R S π)) {G : R⟦X⟧}
    (hG₁ : coeff 1 G = 1) {Y : S⟦X⟧} (hY₀ : constantCoeff Y = 0)
    (hY₁ : coeff 1 Y ∈ (algebraMap R S).range)
    (h : rescale (algebraMap R S π) Y = algebraMap R S π • G.subst Y) (n : ℕ) :
    coeff n Y ∈ (algebraMap R S).range := by
  set A := (algebraMap R S).range
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  match n with
  | 0 =>
    rw [coeff_zero_eq_constantCoeff_apply, hY₀]
    exact A.zero_mem
  | 1 => exact hY₁
  | n + 2 =>
    -- The equation in degree `n + 2`, with the terms of `G` of degree `0` and `1` split off.
    have hc := congr(coeff (n + 2) $h)
    rw [coeff_rescale, coeff_smul, coeff_subst_eq_sum_range G hY₀, sum_range_succ',
      sum_range_succ'] at hc
    simp only [zero_add, pow_one, hG₁, one_smul, pow_zero, coeff_one, Nat.add_eq_zero_iff,
      OfNat.ofNat_ne_zero, and_false, ↓reduceIte, smul_zero, add_zero, smul_eq_mul] at hc
    set c := ∑ d ∈ range (n + 1), coeff (d + 1 + 1) G • coeff (n + 2) (Y ^ (d + 1 + 1))
    have hcA : c ∈ A := A.sum_mem fun d _ ↦ by
      rw [Algebra.smul_def]
      exact A.mul_mem ⟨_, rfl⟩ (coeff_pow_mem_of_two_le hY₀ ih (by omega))
    -- Cancel `π`: `(π ^ (n + 1) - 1) Yₙ₊₂ = c`.
    have hcancel : (algebraMap R S π ^ (n + 1) - 1) * coeff (n + 2) Y = c :=
      hπS (by linear_combination hc)
    -- `1 - π ^ (n + 1)` is a unit of `R`, as `π` lies in the maximal ideal.
    obtain ⟨v, hv⟩ := (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
      ((IsLocalRing.mem_maximalIdeal _).mp
        (Ideal.pow_mem_of_mem _ hπ _ n.succ_pos))).exists_left_inv
    have hv' : algebraMap R S v * (1 - algebraMap R S π ^ (n + 1)) = 1 := by
      rw [← map_pow, ← map_one (algebraMap R S), ← map_sub, ← map_mul, hv]
    have hY : coeff (n + 2) Y = algebraMap R S (-v) * c := by
      rw [map_neg]
      linear_combination (-algebraMap R S v) * hcancel + (-coeff (n + 2) Y) * hv'
    rw [hY]
    exact A.mul_mem ⟨_, rfl⟩ hcA

end Integrality

section Congruence

variable {R : Type*} [CommRing R]

/-- **The congruence `Y - Y ^ q ≡ z` modulo `π`.** Let `π` be a non-zero-divisor of `R` and let
`G ≡ Z - Z ^ q` modulo `π`. If a power series `Y = z + ⋯` over `R` satisfies
`Y(π z) = π G(Y)`, then `Y - Y ^ q ≡ z` modulo `π`. -/
theorem C_dvd_sub_pow_sub_X_of_rescale_eq_smul_subst {π : R} (hπ : IsLeftRegular π) {q : ℕ}
    {G : R⟦X⟧} (hG : C π ∣ G - (X - X ^ q)) {Y : R⟦X⟧} (hY₀ : constantCoeff Y = 0)
    (hY₁ : coeff 1 Y = 1) (h : rescale π Y = π • G.subst Y) : C π ∣ Y - Y ^ q - X := by
  have hY : HasSubst Y := .of_constantCoeff_zero' hY₀
  obtain ⟨H, hH⟩ := hG
  rw [sub_eq_iff_eq_add] at hH
  -- `G(Y) = Y - Y ^ q + π H(Y)`.
  have hGY : G.subst Y = Y - Y ^ q + C π * H.subst Y := by
    rw [hH, ← smul_eq_C_mul, ← smul_eq_C_mul]
    simp only [subst_add hY, subst_sub hY, subst_pow hY, subst_smul hY, subst_X hY]
    abel
  -- `G(Y) ≡ z` modulo `π`, from the functional equation.
  have hW : C π ∣ G.subst Y - X := by
    rw [C_dvd_iff_dvd_coeff]
    intro n
    have hc := congr(coeff n $h)
    rw [coeff_rescale, coeff_smul, smul_eq_mul] at hc
    rw [map_sub, coeff_X]
    match n with
    | 0 =>
      rw [pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply, hY₀] at hc
      have h0 : coeff 0 (G.subst Y) = 0 := hπ.eq_iff.mp (by rw [mul_zero]; exact hc.symm)
      simp [h0]
    | 1 =>
      rw [pow_one, hY₁] at hc
      have h1 : coeff 1 (G.subst Y) = 1 := hπ.eq_iff.mp hc.symm
      simp [h1]
    | n + 2 =>
      have h2 : coeff (n + 2) (G.subst Y) = π ^ (n + 1) * coeff (n + 2) Y :=
        hπ.eq_iff.mp (by rw [← hc]; ring)
      simp only [h2, show n + 2 ≠ 1 by omega, ite_false, sub_zero]
      exact dvd_mul_of_dvd_left (dvd_pow_self π n.succ_ne_zero) _
  have : Y - Y ^ q - X = (G.subst Y - X) - C π * H.subst Y := by
    rw [hGY]
    ring
  rw [this]
  exact dvd_sub hW (dvd_mul_right _ _)

end Congruence

section CharP

open scoped Classical in
/-- The power series `∑_{j ≥ 0} X ^ (q ^ j)`, with coefficient `1` in the degrees that are powers
of `q` and `0` elsewhere. -/
noncomputable def sumXPowPow (R : Type*) [Semiring R] (q : ℕ) : R⟦X⟧ :=
  mk fun n ↦ if ∃ j, q ^ j = n then 1 else 0

theorem coeff_sumXPowPow {R : Type*} [Semiring R] (q n : ℕ) [Decidable (∃ j, q ^ j = n)] :
    coeff n (sumXPowPow R q) = if ∃ j, q ^ j = n then 1 else 0 := by
  rw [sumXPowPow, coeff_mk]
  congr

/-- For `q ≠ 0`, the series `∑_{j ≥ 0} X ^ (q ^ j)` has no constant term. -/
@[simp]
theorem constantCoeff_sumXPowPow {R : Type*} [Semiring R] {q : ℕ} (hq : q ≠ 0) :
    constantCoeff (sumXPowPow R q) = 0 := by
  classical
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_sumXPowPow]
  simp [hq]

@[simp]
theorem map_sumXPowPow {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (q : ℕ) :
    map φ (sumXPowPow R q) = sumXPowPow S q := by
  classical
  ext n
  rw [coeff_map, coeff_sumXPowPow, coeff_sumXPowPow]
  split_ifs <;> simp

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [CharP A p]

/-- In characteristic `p`, for `q = p ^ f` with `f ≠ 0`, the series `S = ∑_{j ≥ 0} X ^ (q ^ j)`
satisfies `S - S ^ q = X`. -/
theorem sumXPowPow_sub_pow {f : ℕ} (hf : f ≠ 0) :
    sumXPowPow A (p ^ f) - sumXPowPow A (p ^ f) ^ p ^ f = X := by
  classical
  have hp := (Fact.out : p.Prime)
  have hq : 2 ≤ p ^ f := (Nat.one_lt_pow hf hp.one_lt)
  ext n
  rw [← map_iterateFrobenius_expand p hp.ne_zero, map_sub, coeff_map, coeff_expand, coeff_X]
  by_cases h1 : n = 1
  · subst h1
    have hdvd : ¬p ^ f ∣ 1 := fun h ↦ by have := Nat.le_of_dvd one_pos h; omega
    simp [coeff_sumXPowPow, hdvd]
  simp only [h1, ite_false, coeff_sumXPowPow]
  by_cases hn : ∃ j, (p ^ f) ^ j = n
  · obtain ⟨j, rfl⟩ := hn
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 :=
      Nat.exists_eq_add_one.mpr (Nat.pos_of_ne_zero fun h ↦ h1 (by rw [h, pow_zero]))
    have hdiv : (p ^ f) ^ (j + 1) / p ^ f = (p ^ f) ^ j := by
      rw [pow_succ, Nat.mul_div_cancel _ (by omega)]
    simp [dvd_pow_self _ j.succ_ne_zero, hdiv]
  · simp only [hn, ite_false, zero_sub, neg_eq_zero]
    split_ifs with hd hn'
    · obtain ⟨j, hj⟩ := hn'
      exact absurd ⟨j + 1, by rw [pow_succ, hj, Nat.div_mul_cancel hd]⟩ hn
    all_goals exact map_zero _

/-- **Uniqueness of the solution of `S - S ^ q = X`.** In characteristic `p`, for `q = p ^ f`
with `f ≠ 0`, the series `∑_{j ≥ 0} X ^ (q ^ j)` is the only power series `S` without constant
term with `S - S ^ q = X`. -/
theorem eq_sumXPowPow_of_sub_pow_eq_X {f : ℕ} (hf : f ≠ 0) {s : A⟦X⟧}
    (hs₀ : constantCoeff s = 0) (hs : s - s ^ p ^ f = X) : s = sumXPowPow A (p ^ f) := by
  have hp := (Fact.out : p.Prime)
  have hq : 2 ≤ p ^ f := (Nat.one_lt_pow hf hp.one_lt)
  set t := sumXPowPow A (p ^ f)
  set d := s - t
  -- `d` has no constant term and `d = d ^ q`, a series in `X ^ q`.
  have hd₀ : constantCoeff d = 0 := by
    rw [map_sub, hs₀, constantCoeff_sumXPowPow (by omega), sub_zero]
  have hd : d = map (iterateFrobenius A p f) (expand (p ^ f) (pow_ne_zero f hp.ne_zero) d) := by
    rw [map_sub, map_sub, map_iterateFrobenius_expand p hp.ne_zero,
      map_iterateFrobenius_expand p hp.ne_zero]
    linear_combination hs - sumXPowPow_sub_pow (A := A) hf
  suffices d = 0 by rwa [sub_eq_zero] at this
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rw [map_zero, hd, coeff_map, coeff_expand]
  split_ifs with hdvd
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.zero_div, coeff_zero_eq_constantCoeff_apply, hd₀, map_zero]
    · rw [ih _ (Nat.div_lt_self hn (by omega)), map_zero, map_zero]
  · exact map_zero _

/-- **The congruence `S ≡ ∑_j X ^ (q ^ j)` modulo `π`.** Let `π` divide the prime `p` in `R`
and `q = p ^ f` with `f ≠ 0`. If a power series `S` without constant term satisfies
`S - S ^ q ≡ X` modulo `π`, then `S ≡ ∑_{j ≥ 0} X ^ (q ^ j)` modulo `π`. -/
theorem C_dvd_sub_sumXPowPow_of_C_dvd_sub_pow_sub_X {R : Type*} [CommRing R] {π : R}
    (hπ : π ∣ (p : R)) {f : ℕ} (hf : f ≠ 0) {s : R⟦X⟧} (hs₀ : constantCoeff s = 0)
    (hs : C π ∣ s - s ^ p ^ f - X) : C π ∣ s - sumXPowPow R (p ^ f) := by
  rw [C_dvd_iff_map_mk_eq_zero] at hs ⊢
  set φ := Ideal.Quotient.mk (Ideal.span {π})
  rcases subsingleton_or_nontrivial (R ⧸ Ideal.span {π}) with _ | _
  · exact Subsingleton.elim _ _
  have hpA : ((p : ℕ) : R ⧸ Ideal.span {π}) = 0 := by
    rw [← map_natCast φ, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact hπ
  have : CharP (R ⧸ Ideal.span {π}) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hpA
  rw [map_sub, map_sub, map_pow, map_X, sub_eq_zero] at hs
  rw [map_sub, map_sumXPowPow, sub_eq_zero]
  refine eq_sumXPowPow_of_sub_pow_eq_X hf ?_ hs
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hs₀,
    map_zero]

end CharP

end PowerSeries
