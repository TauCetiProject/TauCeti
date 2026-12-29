/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.DividedPowers.Padic
public import Mathlib.RingTheory.DividedPowers.SubDPIdeal
import TauCeti.Data.ZMod.Nilpotent
import TauCeti.NumberTheory.Padics.FractionField
public import TauCeti.RingTheory.DividedPowers.Compatibility
import TauCeti.RingTheory.DividedPowers.SubDPIdeal
public import TauCeti.RingTheory.Localization.Away.Basic

/-!
# Canonical divided powers on `ZMod (p ^ e)` and `p`-adic valuations

This file develops the `p`-adic valuation and evaluation API for the canonical divided power
structure `PadicInt.dividedPowers p` on `(p) ⊂ ℤ_[p]` and constructs its quotient divided power
structure `ZMod.dividedPowers p e` on `(p) ⊂ ZMod (p ^ e)`.

* For every prime `p` and every `n : ℕ`, the `p`-adic valuation of `γₙ(p) = p ^ n / n!` is
  `n - multiplicity p n.factorial`, and by Legendre's formula
  `(p - 1) * v_p(γₙ(p)) = (p - 2) * n + s_p(n)`.
* For every prime `p` and every `e : ℕ`,
  `RingHom.ker (PadicInt.toZModPow e) ⊓ Ideal.span {(p : ℤ_[p])}` is a sub-PD-ideal of `(p)`
  with `PadicInt.dividedPowers p`, so `PadicInt.dividedPowers p` descends uniquely to a divided
  power structure `ZMod.dividedPowers p e` on `(p) ⊂ ZMod (p ^ e)`.
* For `p = 2`, `(PadicInt.dividedPowers 2).dpow (2 ^ a) 2` has `2`-adic valuation `1` (`2` times
  a unit in `ℤ_[2]`), and `γ₂(2) = 2` in both `ℤ_[2]` and `ZMod (2 ^ e)`.

See `TauCeti.RingTheory.DividedPowers.Padic.Filtration` for the divided power filtrations and
PD-nilpotence classification of `PadicInt.dividedPowers p` and `ZMod.dividedPowers p e`.

## Main definitions

* `ZMod.dividedPowers`: the canonical divided power structure on `Ideal.span {(p : ZMod (p ^ e))}`
  induced from `PadicInt.dividedPowers p` along `PadicInt.toZModPow e`.

## Main results

* `PadicInt.valuation_dpow_p`: `((dividedPowers p).dpow n p).valuation = n - multiplicity p n!`.
* `PadicInt.sub_one_mul_valuation_dpow_p`: Legendre identity
  `(p - 1) * ((dividedPowers p).dpow n p).valuation = (p - 2) * n + (p.digits n).sum`.
* `PadicInt.exists_dpow_succ_natCast_eq_natCast_mul`: `p` divides `γₙ(p)` for `n ≥ 1`.
* `PadicInt.inverse_factorial_mul_pow_eq`: `x ^ n / n! = γₙ(p) (x / p) ^ n` in `A[1/p]`, for a
  `ℤ_[p]`-algebra `A`.
* `PadicInt.isSubDPIdeal_ker_toZModPow_inf`:
  `RingHom.ker (toZModPow e) ⊓ Ideal.span {(p : ℤ_[p])}` is a sub-dp-ideal.
* `PadicInt.valuation_dpow_two`: for `p = 2`, the `2`-adic valuation of `γₙ(2)` is the binary
  digit sum `(Nat.digits 2 n).sum`.
* `ZMod.toZModPow_isDPMorphism`, `ZMod.dividedPowers_dpow_p`, and `ZMod.dividedPowers_unique`:
  compatibility, evaluation on `(p)`, and uniqueness of `ZMod.dividedPowers p e`.
* `ZMod.isCompatibleWith_iff_eq_dividedPowers`: `ZMod.dividedPowers p e` is the only divided power
  structure on `(p) ⊂ ZMod (p ^ e)` compatible with `PadicInt.dividedPowers p`.
* `ZMod.dividedPowers_two_two_ne_ofSquareZero`, `ZMod.not_isCompatibleWith_ofSquareZero`: on
  `(2) ⊂ ZMod 4`, `ZMod.dividedPowers 2 2` differs from `DividedPowers.OfSquareZero.dividedPowers`,
  and the latter is not compatible with `PadicInt.dividedPowers 2`.

## References

* Mathlib's `PadicInt.dividedPowers` and `DividedPowers.Quotient.OfSurjective.dividedPowers` by
  A. Chambert-Loir and M. I. de Frutos-Fernández.
* [Stacks Project, Section 60.5 (Tag 07HL)](https://stacks.math.columbia.edu/tag/07HL),
  Definition 60.5.2 (Tag 07HM).
* P. Berthelot and A. Ogus, *Notes on crystalline cohomology*, Princeton Univ. Press, 1978, §3.
-/

public section

namespace PadicInt

section GeneralPrime

variable (p : ℕ) [hp : Fact p.Prime]

/-- The divided powers of `p` in `ℤ_p` of positive degree are multiples of `p`:
`γ_(n + 1)(p) = p g n` with `g 0 = 1`. -/
theorem exists_dpow_succ_natCast_eq_natCast_mul : ∃ g : ℕ → ℤ_[p], g 0 = 1 ∧
    ∀ n, (dividedPowers p).dpow (n + 1) (p : ℤ_[p]) = p * g n := by
  have hmem := Ideal.mem_span_singleton_self (p : ℤ_[p])
  choose g hg using fun n : ℕ ↦ Ideal.mem_span_singleton.mp
    ((dividedPowers p).dpow_mem n.succ_ne_zero hmem)
  refine ⟨g, (mul_eq_left₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)).mp ?_, hg⟩
  rw [← hg 0, Nat.succ_eq_add_one, zero_add, (dividedPowers p).dpow_one hmem]

/-- In `A[1/p]`, the fraction `x ^ n / n!` is `(p ^ n / n!) (x / p) ^ n`, with `p ^ n / n!` a
`p`-adic integer. -/
theorem inverse_factorial_mul_pow_eq {A : Type*} [CommRing A] [Algebra ℤ_[p] A] (x : A) (n : ℕ) :
    Ring.inverse (n.factorial : Localization.Away (p : A)) * algebraMap A _ x ^ n =
      algebraMap ℤ_[p] _ ((dividedPowers p).dpow n (p : ℤ_[p])) *
        TauCeti.Localization.divBy x (p : A) ^ n := by
  have hu := isUnit_factorial_localizationAway p A n
  have hc := congrArg (algebraMap ℤ_[p] (Localization.Away (p : A)))
    ((dividedPowers p).factorial_mul_dpow_eq_pow (Ideal.mem_span_singleton_self (p : ℤ_[p]))
      (n := n))
  simp only [map_mul, map_pow, map_natCast] at hc
  have hx := TauCeti.Localization.algebraMap_mul_divBy (S := Localization.Away (p : A)) x (p : A)
  rw [map_natCast] at hx
  apply hu.mul_left_cancel
  rw [Ring.mul_inverse_cancel_left _ _ hu, ← mul_assoc, hc, ← mul_pow, hx]

/-- Coercion of `(PadicInt.dividedPowers p).dpow n p` to `ℚ_[p]`. -/
theorem coe_dpow_p (n : ℕ) :
    (((dividedPowers p).dpow n (p : ℤ_[p])) : ℚ_[p]) =
      (n.factorial : ℚ_[p])⁻¹ * (p : ℚ_[p]) ^ n := by
  have hp_mem : (p : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p])} :=
    Ideal.subset_span (Set.mem_singleton _)
  rw [coe_dpow_eq p n (p : ℤ_[p])]
  simp [hp_mem, Ring.inverse_eq_inv']

/-- The divided power `(PadicInt.dividedPowers p).dpow n p` is nonzero for every `n : ℕ`. -/
@[simp]
theorem dpow_p_ne_zero (n : ℕ) : (dividedPowers p).dpow n (p : ℤ_[p]) ≠ 0 := by
  intro h
  have hcoe : (((dividedPowers p).dpow n (p : ℤ_[p])) : ℚ_[p]) = 0 := by
    rw [h, coe_zero]
  rw [coe_dpow_p p n] at hcoe
  have hfac : (n.factorial : ℚ_[p])⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hpow : (p : ℚ_[p]) ^ n ≠ 0 :=
    pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  exact mul_ne_zero hfac hpow hcoe

/-- The `p`-adic valuation of `γₙ(p) = p ^ n / n!` is `n - multiplicity p n.factorial`. -/
theorem valuation_dpow_p (n : ℕ) :
    ((dividedPowers p).dpow n (p : ℤ_[p])).valuation = n - multiplicity p n.factorial := by
  have hle : multiplicity p n.factorial ≤ n := multiplicity_factorial_le p n
  have hfac : (n.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  zify [hle]
  simp [← valuation_coe, coe_dpow_p p n, hfac, hpow]
  ring

/-- Membership of `γₙ(p)` in `(p ^ e) ⊂ ℤ_[p]` in terms of `multiplicity p n.factorial`. -/
theorem dpow_p_mem_span_pow_iff {n e : ℕ} :
    (dividedPowers p).dpow n (p : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ e} ↔
      e ≤ n - multiplicity p n.factorial := by
  rw [mem_span_pow_iff_le_valuation _ (dpow_p_ne_zero p n), valuation_dpow_p p n]

/-- Legendre's formula for the `p`-adic valuation of `γₙ(p)`:
`(p - 1) * v_p(γₙ(p)) = (p - 2) * n + s_p(n)`. -/
theorem sub_one_mul_valuation_dpow_p (n : ℕ) :
    (p - 1) * ((dividedPowers p).dpow n (p : ℤ_[p])).valuation =
      (p - 2) * n + (p.digits n).sum := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hleg := hp.out.sub_one_mul_multiplicity_factorial (n := n)
  have hdig : (p.digits n).sum ≤ n := Nat.digit_sum_le p n
  rw [valuation_dpow_p p n]
  have h1 : (p - 1) * (n - multiplicity p n.factorial) =
      (p - 1) * n - (p - 1) * multiplicity p n.factorial := Nat.mul_sub_left_distrib ..
  rw [h1, hleg]
  have h2 : (p - 1) * n = (p - 2) * n + n := by
    calc (p - 1) * n = (p - 2 + 1) * n := by congr 1; omega
      _ = (p - 2) * n + n := by ring
  omega

/-- The intersection `RingHom.ker (toZModPow e) ⊓ Ideal.span {(p : ℤ_[p])}` is a sub-dp-ideal of
`PadicInt.dividedPowers p` for every `e : ℕ`. -/
theorem isSubDPIdeal_ker_toZModPow_inf (e : ℕ) :
    (dividedPowers p).IsSubDPIdeal
      (RingHom.ker (toZModPow (p := p) e) ⊓ Ideal.span {(p : ℤ_[p])}) := by
  rw [ker_toZModPow e]
  rcases eq_or_ne e 0 with rfl | he
  · simp [Ideal.span_singleton_one, DividedPowers.IsSubDPIdeal.self]
  · have hle : Ideal.span {(p : ℤ_[p]) ^ e} ≤ Ideal.span {(p : ℤ_[p])} := by
      rw [Ideal.span_singleton_le_span_singleton]
      exact dvd_pow_self _ he
    rw [inf_of_le_left hle]
    simpa only [Ideal.span_singleton_pow] using (dividedPowers p).isSubDPIdeal_pow he

end GeneralPrime

section PrimeTwo

/-- In `ℤ_[2]`, `γ₂(2) = 2`. -/
@[simp]
theorem dpow_two_two : (dividedPowers 2).dpow 2 (2 : ℤ_[2]) = 2 := by
  apply PadicInt.ext
  have h := coe_dpow_p 2 2
  norm_num at h
  exact h

/-- For `p = 2` and every `n : ℕ`, the `2`-adic valuation of `γₙ(2)` equals the sum of the binary
digits of `n`. -/
theorem valuation_dpow_two (n : ℕ) :
    ((dividedPowers 2).dpow n (2 : ℤ_[2])).valuation = (Nat.digits 2 n).sum := by
  simpa only [Nat.cast_ofNat, Nat.reduceSub, one_mul, zero_mul, zero_add] using
    sub_one_mul_valuation_dpow_p 2 n

/-- For every `a : ℕ`, the `2`-adic valuation of `γ_(2^a)(2)` in `ℤ_[2]` is `1`. -/
theorem valuation_dpow_two_pow (a : ℕ) :
    ((dividedPowers 2).dpow (2 ^ a) (2 : ℤ_[2])).valuation = 1 := by
  rw [valuation_dpow_two, ← mul_one (2 ^ a), Nat.digits_base_pow_mul (by decide) one_pos]
  simp

/-- For every `a : ℕ`, `γ_(2^a)(2)` in `ℤ_[2]` is `2` times a unit of `ℤ_[2]`. -/
theorem exists_unit_mul_two_eq_dpow_two_pow (a : ℕ) :
    ∃ u : ℤ_[2]ˣ, (dividedPowers 2).dpow (2 ^ a) (2 : ℤ_[2]) = (u : ℤ_[2]) * 2 := by
  have hne : (dividedPowers 2).dpow (2 ^ a) (2 : ℤ_[2]) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using dpow_p_ne_zero 2 (2 ^ a)
  refine ⟨unitCoeff hne, ?_⟩
  have hspec := unitCoeff_spec hne
  rw [valuation_dpow_two_pow a, pow_one] at hspec
  simpa only [Nat.cast_ofNat] using hspec

end PrimeTwo

end PadicInt

namespace ZMod

section Canonical

variable (p : ℕ) [hp : Fact p.Prime] (e : ℕ)

/-- The image of `(p) ⊂ ℤ_[p]` under `PadicInt.toZModPow e` is `(p) ⊂ ZMod (p ^ e)`. -/
theorem map_span_p_toZModPow :
    (Ideal.span {(p : ℤ_[p])}).map (PadicInt.toZModPow e) =
      Ideal.span {(p : ZMod (p ^ e))} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

/-- The canonical divided power structure on `Ideal.span {(p : ZMod (p ^ e))}` induced from
`PadicInt.dividedPowers p` along the quotient map `PadicInt.toZModPow e`. -/
noncomputable def dividedPowers : DividedPowers (Ideal.span {(p : ZMod (p ^ e))}) :=
  DividedPowers.Quotient.OfSurjective.dividedPowers (PadicInt.dividedPowers p)
    (ZMod.ringHom_surjective (PadicInt.toZModPow e))
    (map_span_p_toZModPow p e).symm
    (PadicInt.isSubDPIdeal_ker_toZModPow_inf p e)

/-- The canonical quotient `PadicInt.toZModPow e : ℤ_[p] →+* ZMod (p ^ e)` is a divided power
morphism from `PadicInt.dividedPowers p` to `ZMod.dividedPowers p e`. -/
theorem toZModPow_isDPMorphism :
    (PadicInt.dividedPowers p).IsDPMorphism (ZMod.dividedPowers p e) (PadicInt.toZModPow e) :=
  DividedPowers.Quotient.OfSurjective.isDPMorphism (PadicInt.dividedPowers p)
    (ZMod.ringHom_surjective (PadicInt.toZModPow e))
    (map_span_p_toZModPow p e).symm
    (PadicInt.isSubDPIdeal_ker_toZModPow_inf p e)

/-- Evaluation of `ZMod.dividedPowers p e` on the generator `(p : ZMod (p ^ e))`. -/
theorem dividedPowers_dpow_p (n : ℕ) :
    (ZMod.dividedPowers p e).dpow n (p : ZMod (p ^ e)) =
      PadicInt.toZModPow e ((PadicInt.dividedPowers p).dpow n (p : ℤ_[p])) := by
  have hx : (p : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p])} := Ideal.subset_span (Set.mem_singleton _)
  simpa only [map_natCast] using (toZModPow_isDPMorphism p e).dpow_comp _ hx

/-- `ZMod.dividedPowers p e` is the unique divided power structure on `(p) ⊂ ZMod (p ^ e)` making
`PadicInt.toZModPow e` a divided power morphism. -/
theorem dividedPowers_unique (hquot : DividedPowers (Ideal.span {(p : ZMod (p ^ e))}))
    (hm : (PadicInt.dividedPowers p).IsDPMorphism hquot (PadicInt.toZModPow e)) :
    hquot = ZMod.dividedPowers p e :=
  DividedPowers.Quotient.OfSurjective.dividedPowers_unique (PadicInt.dividedPowers p)
    (ZMod.ringHom_surjective (PadicInt.toZModPow e))
    (map_span_p_toZModPow p e).symm
    (PadicInt.isSubDPIdeal_ker_toZModPow_inf p e) hquot hm

/-- A divided power structure on `(p) ⊂ ZMod (p ^ e)` is compatible with `PadicInt.dividedPowers p`
along `PadicInt.toZModPow e` if and only if it is `ZMod.dividedPowers p e`. -/
theorem isCompatibleWith_iff_eq_dividedPowers
    (δ : DividedPowers (Ideal.span {(p : ZMod (p ^ e))})) :
    δ.IsCompatibleWith (PadicInt.dividedPowers p) (PadicInt.toZModPow e) ↔
      δ = ZMod.dividedPowers p e :=
  DividedPowers.isCompatibleWith_iff_eq_of_map_eq (toZModPow_isDPMorphism p e)
    (map_span_p_toZModPow p e)

/-- `ZMod.dividedPowers p e` is compatible with `PadicInt.dividedPowers p` along
`PadicInt.toZModPow e`. -/
theorem dividedPowers_isCompatibleWith :
    (ZMod.dividedPowers p e).IsCompatibleWith (PadicInt.dividedPowers p) (PadicInt.toZModPow e) :=
  (isCompatibleWith_iff_eq_dividedPowers p e _).mpr rfl

end Canonical

section PrimeTwo

/-- In `ZMod (2 ^ e)`, `γ₂(2) = 2` for `ZMod.dividedPowers 2 e`. -/
@[simp]
theorem dividedPowers_two_dpow_two (e : ℕ) :
    (ZMod.dividedPowers 2 e).dpow 2 (2 : ZMod (2 ^ e)) = 2 := by
  have h := dividedPowers_dpow_p 2 e 2
  simpa only [Nat.cast_ofNat, PadicInt.dpow_two_two, map_ofNat] using h

/-- For every `e, a : ℕ`, `(ZMod.dividedPowers 2 e).dpow (2 ^ a) 2` is twice a unit in
`ZMod (2 ^ e)`. -/
theorem exists_unit_mul_two_eq_dpow_two_pow (e a : ℕ) :
    ∃ u : (ZMod (2 ^ e))ˣ,
      (ZMod.dividedPowers 2 e).dpow (2 ^ a) (2 : ZMod (2 ^ e)) = (u : ZMod (2 ^ e)) * 2 := by
  obtain ⟨u, hu⟩ := PadicInt.exists_unit_mul_two_eq_dpow_two_pow a
  refine ⟨Units.map (PadicInt.toZModPow (p := 2) e).toMonoidHom u, ?_⟩
  have h := dividedPowers_dpow_p 2 e (2 ^ a)
  simp only [Nat.cast_ofNat] at h
  rw [h, hu, map_mul, map_ofNat]
  simp [Units.coe_map]

/-- On the square-zero ideal `(2) ⊂ ZMod (2 ^ 2)` (`ℤ/4ℤ`), `ZMod.dividedPowers 2 2` (with
`γ₂(2) = 2`) differs from `DividedPowers.OfSquareZero.dividedPowers` (with `γ₂(2) = 0`). -/
theorem dividedPowers_two_two_ne_ofSquareZero
    [DecidablePred fun x : ZMod (2 ^ 2) ↦ x ∈ Ideal.span {((2 : ℕ) : ZMod (2 ^ 2))}] :
    ZMod.dividedPowers 2 2 ≠ DividedPowers.OfSquareZero.dividedPowers
      (by simpa only [Nat.cast_ofNat] using ZMod.span_natCast_pow_eq_zero (p := 2) (n := 2)) := by
  intro h
  have h0 : (ZMod.dividedPowers 2 2).dpow 2 (2 : ZMod (2 ^ 2)) = 0 := by
    rw [h]
    exact DividedPowers.OfSquareZero.dpow_of_two_le _ le_rfl 2
  rw [dividedPowers_two_dpow_two] at h0
  exact absurd h0 (by decide)

/-- On the square-zero ideal `(2) ⊂ ZMod (2 ^ 2)` (`ℤ/4ℤ`), the divided powers
`DividedPowers.OfSquareZero.dividedPowers` (with `γ₂(2) = 0`) are not compatible with
`PadicInt.dividedPowers 2` along `PadicInt.toZModPow 2`, although `ZMod.dividedPowers 2 2` is. -/
theorem not_isCompatibleWith_ofSquareZero
    [DecidablePred fun x : ZMod (2 ^ 2) ↦ x ∈ Ideal.span {((2 : ℕ) : ZMod (2 ^ 2))}] :
    ¬ (DividedPowers.OfSquareZero.dividedPowers (I := Ideal.span {((2 : ℕ) : ZMod (2 ^ 2))})
        (by simpa only [Nat.cast_ofNat] using ZMod.span_natCast_pow_eq_zero (p := 2) (n := 2))
      ).IsCompatibleWith (PadicInt.dividedPowers 2) (PadicInt.toZModPow 2) := fun h ↦
  dividedPowers_two_two_ne_ofSquareZero ((isCompatibleWith_iff_eq_dividedPowers 2 2 _).mp h).symm

end PrimeTwo

end ZMod
