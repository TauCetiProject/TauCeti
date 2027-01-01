/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.RobbaRing.PuncturedDisc.Map

import TauCeti.Algebra.Category.ModuleCat.Tower.Normed
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.RingTheory.Coprime.Lemmas
import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Glue

/-!
# Coprime functions on the punctured disc

Let `B_(0,r]` be the ring of functions on the punctured relative period disc with exponents in
`(0, r]` (`TauCeti.RamifiedWittVector.PuncturedPeriodDiscRing`), and let `B_[s,t]` be the ring of
functions on the annulus with exponents in `[s, t]`. This file shows that two functions on the
punctured disc generate the unit ideal as soon as they do so on every annulus with exponents in
`[s, r]`. The coefficients of the identities `a x + b y = 1` over the various annuli need not be
compatible. They can be corrected to be so, because the restriction maps `B_[s,r] → B_[s',r]` have
dense image, and therefore the first derived limit of these rings vanishes.

If moreover the Frobenius `φ : B_(0,q r] → B_(0,r]` maps `x` and `y` to multiples of themselves, as
for the determinant of a matrix of Frobenius-invariant vectors, then it suffices to check that `x`
and `y` generate the unit ideal on the fundamental annulus with exponents in `[r, q r]`. The
Frobenius carries this to the annulus with exponents in `[r / q, r]`, and so on.

## Main results

* `TauCeti.RamifiedWittVector.isCoprime_puncturedPeriodDiscRing_iff`: functions on the punctured
  disc are coprime if and only if their restrictions to the annuli with exponents in `[s, r]` are.
* `TauCeti.RamifiedWittVector.isCoprime_of_puncturedDiscRestrict_dvd_puncturedDiscFrobenius`:
  the criterion on the fundamental annulus.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §5.3 and §6.2.
* R. Kiehl, *Theorem A und Theorem B in der nichtarchimedischen Funktionentheorie*,
  Invent. Math. 2 (1967), 256–273, for the passage to the limit over the annuli.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing CompactCoefficients

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r : ℝ}
  {hpow : IsPowMul f} {hπ : algebraMap O A π = 0} {hc : c ∈ Set.Ioo 0 1}

local notation "q" => Nat.card (ResidueField O)

/-- The ring of functions on the punctured disc. -/
local notation "D" => PuncturedPeriodDiscRing hpow hπ hc

/-- **Coprime functions on the punctured disc.** Two functions on the punctured disc with exponents
in `(0, r]` generate the unit ideal if and only if their restrictions to the annuli with exponents
in `[s, r]` do. -/
theorem isCoprime_puncturedPeriodDiscRing_iff {x y : D r} : IsCoprime x y ↔
    ∀ (s : ℝ) (hs : 0 < s) (hsr : s ≤ r),
      IsCoprime (puncturedDiscToInterval hs hsr le_rfl x)
        (puncturedDiscToInterval hs hsr le_rfl y) := by
  refine ⟨fun h s hs hsr ↦ by
    simpa using h.map (puncturedDiscToInterval hs hsr le_rfl).toRingHom, fun h ↦ ?_⟩
  rcases le_or_gt r 0 with hr | hr
  · have := subsingleton_puncturedPeriodDiscRing (hpow := hpow) (hπ := hπ) (hc := hc) hr
    exact ⟨0, 0, Subsingleton.elim _ _⟩
  obtain ⟨u, hu, hur, hlim⟩ := exists_seq_strictAnti_tendsto' hr
  have hu0 (n : ℕ) : 0 < u n := (hur n).1
  have hur (n : ℕ) : u n ≤ r := (hur n).2.le
  have hcof (s : ℝ) (hs : 0 < s) (_ : s ≤ r) : ∃ n, u n ≤ s :=
    (hlim.eventually_le_const hs).exists
  let B (n : ℕ) := IntervalRing hpow hπ hc (hu0 n) ((hu0 n).trans_le (hur n))
  let t (n : ℕ) : B (n + 1) →+* B n :=
    (intervalRingRestrict hpow hπ hc (hu0 (n + 1)) ((hu0 (n + 1)).trans_le (hur (n + 1)))
      (hu.antitone n.le_succ) (hur n) le_rfl).toRingHom
  choose a b hab using fun n ↦ h (u n) (hu0 n) (hur n)
  refine IsCoprime.of_map_of_forall_exists_sub_eq
    (g := RingHom.pi fun n ↦ (puncturedDiscToInterval (hu0 n) (hur n) le_rfl).toRingHom)
    (d₀ := .id (∀ n, B n)) (d₁ := RingHom.pi fun n ↦ (t n).comp (Pi.evalRingHom B (n + 1)))
    ?_ ?_ ?_ ?_ ⟨a, b, funext fun n ↦ by simpa using hab n⟩
  · exact fun x x' h ↦ puncturedDiscToInterval_injective (hu0 0) (hur 0) le_rfl
      (by simpa using congrFun h 0)
  · exact RingHom.ext fun x ↦ funext fun n ↦ by simp [B, t]
  · intro p hp
    have hpt (n : ℕ) : p n = t n (p (n + 1)) := by
      simpa only [B, RingHom.id_apply, RingHom.pi_apply, RingHom.comp_apply, Pi.evalRingHom_apply]
        using congrFun hp n
    refine (existsUnique_puncturedDiscToInterval_eq hu0 hur hcof p fun i j hij ↦ ?_).exists.imp
      fun _ h ↦ funext fun n ↦ by simpa using h n
    induction i, hu.le_iff_ge.1 hij using Nat.le_induction with
    | base => rw [intervalRingRestrict_self, AlgHom.id_apply]
    | succ i hji ih =>
      rw [← ih (hu.antitone hji), hpt i]
      simp [B, t]
  · intro w
    obtain ⟨p, hp⟩ := Tower.shift_surjective_of_denseRange (fun n ↦ (t n).toAddMonoidHom)
      (fun n ↦ by simpa [t] using continuous_intervalRingRestrict ..)
      (fun n ↦ by
        simpa only [B, t, AlgHom.toRingHom_eq_coe, RingHom.toAddMonoidHom_eq_coe,
          AddMonoidHom.coe_ofClass, RingHom.coe_coe] using
            denseRange_intervalRingRestrict (hu.antitone n.le_succ) (hur n) le_rfl) w
    exact ⟨p, funext fun n ↦ by simpa [B, Tower.shift_apply] using congrFun hp n⟩

variable (hr : 0 < r)

/-- The exponents of the fundamental annulus are in order. -/
local notation "r≤qr" =>
  (le_mul_of_one_le_left (le_of_lt hr) (Iff.mpr Nat.one_le_cast Nat.card_pos) : r ≤ (q : ℝ) * r)

/-- **Coprimality can be checked on the fundamental annulus.** Let `x` and `y` be functions on the
punctured disc with exponents in `(0, q r]` whose images under the Frobenius are multiples of `x`
and `y`. If `x` and `y` generate the unit ideal on the annulus with exponents in `[r, q r]`, then
they do so on the whole punctured disc. -/
theorem isCoprime_of_puncturedDiscRestrict_dvd_puncturedDiscFrobenius {x y : D (q * r)}
    (hx : puncturedDiscRestrict hpow hπ hc r≤qr x ∣ puncturedDiscFrobenius hpow hπ hc r x)
    (hy : puncturedDiscRestrict hpow hπ hc r≤qr y ∣ puncturedDiscFrobenius hpow hπ hc r y)
    (h : IsCoprime (puncturedDiscToInterval hr r≤qr le_rfl x)
      (puncturedDiscToInterval hr r≤qr le_rfl y)) : IsCoprime x y := by
  have hq : (1 : ℝ) < q := Nat.one_lt_cast.2 Finite.one_lt_card
  have : (0 : ℝ) < q := one_pos.trans hq
  -- The Frobenius extends the annulus by the factor `q`.
  have key (k : ℕ) (v : ℝ) (hv : 0 < v) (hvr : v ≤ r) (hvk : q ^ k * v = r) :
      IsCoprime (puncturedDiscToInterval hv (hvr.trans r≤qr) le_rfl x)
        (puncturedDiscToInterval hv (hvr.trans r≤qr) le_rfl y) := by
    induction k generalizing v with
    | zero =>
      obtain rfl : v = r := by simpa using hvk
      exact h
    | succ k ih =>
      rw [pow_succ, mul_assoc] at hvk
      have hqv : q * v ≤ r :=
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hq.le)).trans_eq hvk
      refine (isCoprime_intervalRing_iff hvr le_rfl r≤qr).2 ⟨?_, by simpa using h⟩
      have h := (ih (q * v) (by positivity) hqv hvk).map
        (intervalRingFrobenius hpow hπ hc hv hr).toRingHom
      have hdvd {z : D (q * r)}
          (hz : puncturedDiscRestrict hpow hπ hc r≤qr z ∣ puncturedDiscFrobenius hpow hπ hc r z) :=
        map_dvd (puncturedDiscToInterval hv hvr le_rfl) hz
      simp only [puncturedDiscToInterval_puncturedDiscRestrict,
        puncturedDiscToInterval_puncturedDiscFrobenius] at hdvd
      simpa using h.mono (hdvd hx) (hdvd hy)
  refine isCoprime_puncturedPeriodDiscRing_iff.2 fun s hs hsr ↦ ?_
  obtain ⟨k, hk⟩ := exists_div_pow_lt r hq hs
  have h := (key k (r / q ^ k) (by positivity) (div_le_self hr.le (one_le_pow₀ hq.le))
    (by field_simp)).map (intervalRingRestrict hpow hπ hc _ _ hk.le hsr le_rfl).toRingHom
  simpa using h

end TauCeti.RamifiedWittVector
