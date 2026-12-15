/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AddPDerivation.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Additive `p`-derivations on `p`-local rings

A commutative ring `R` is `p`-local when every prime other than `p` is invertible in `R`; we
state this as the hypothesis `∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)`. An additive
`p`-derivation `δ` on `R` strongly constrains torsion:

* `δ` preserves the ideal of elements of finite additive order, since `n * x = 0` implies
  `n ^ 2 * δ x = 0`; so `δ` descends to the torsion-free quotient `R ⧸ scalarTorsionIdeal ℤ R`;
* `p`-power torsion is nilpotent: `p ^ d * x = 0` implies `x ^ (p + 1) ^ d = 0`.

If `R` is `p`-local, every element of finite additive order is killed by a power of `p`, hence is
nilpotent. So a nonzero `p`-local ring with an additive `p`-derivation has characteristic zero,
and its rational elements form a copy of `ℤ[S⁻¹]`; and the map to the torsion-free quotient
detects units.

When moreover `p` is not invertible, a rational element `t` of `R` is a unit exactly when
`t ≠ 0` and `v_p(t) = 0`. Since `δ` acts on rational elements by the Fermat quotient, which lowers
positive valuations by one, iterating `δ` on a nonzero rational element eventually produces a
rational unit. This descent is the algebraic input to the criterion of Carmeli, Schlank and
Yanovski that bootstraps `1`-semiadditivity of a stable `p`-local symmetric monoidal
`∞`-category to higher semiadditivity.

## Main results

* `TauCeti.AddPDerivation.map_mem_scalarTorsionIdeal`: `δ` preserves the torsion ideal.
* `TauCeti.AddPDerivation.pow_eq_zero_of_natCast_pow_mul_eq_zero`: `p ^ d * x = 0` implies
  `x ^ (p + 1) ^ d = 0`.
* `TauCeti.AddPDerivation.isNilpotent_of_mem_scalarTorsionIdeal`: in a `p`-local ring, torsion
  elements are nilpotent.
* `TauCeti.AddPDerivation.charZero`: a nonzero `p`-local ring with an additive `p`-derivation
  has characteristic zero.
* `TauCeti.AddPDerivation.isUnit_mk_scalarTorsionIdeal_iff`: the map to the torsion-free quotient
  detects units.
* `TauCeti.isUnit_unitDenSubringHom_iff`: rational units of a nonzero `p`-local ring in which `p`
  is not invertible are the rationals of valuation zero.
* `TauCeti.AddPDerivation.exists_isUnit_iterate`: some iterate of `δ` sends a nonzero rational
  element to a rational unit.

## References

* S. Carmeli, T. M. Schlank and L. Yanovski, *Ambidexterity in chromatic homotopy theory*,
  Invent. Math. 228 (2022), §4.1: Propositions 4.1.10, 4.1.11, 4.1.13 and 4.1.16 and
  Remark 4.1.12; the proof of Proposition 4.3.7.
-/

public section

namespace TauCeti

variable {p : ℕ} {R : Type*} [CommRing R]

section PLocal

variable (hR : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R))
include hR

/-- In a `p`-local ring, a nonzero integer is invertible if `p` is invertible whenever it divides
that integer. -/
private theorem isUnit_intCast_of_dvd_imp {m : ℤ} (hm : m ≠ 0)
    (hpm : (p : ℤ) ∣ m → IsUnit (p : R)) : IsUnit (m : R) := by
  have habs : IsUnit (m.natAbs : R) := by
    refine (isUnit_natCast_iff_forall_prime_dvd (Int.natAbs_ne_zero.mpr hm)).mpr fun q hq hqm ↦ ?_
    by_cases hqp : q = p
    · subst hqp
      exact hpm (Int.natCast_dvd.mpr hqm)
    · exact hR q hq hqp
  rcases Int.natAbs_eq m with h | h
  · rw [h, Int.cast_natCast]
    exact habs
  · rw [h, Int.cast_neg, Int.cast_natCast]
    exact habs.neg

/-- In a `p`-local ring, every element of finite additive order is killed by a power of `p`. -/
theorem exists_natCast_pow_mul_eq_zero_of_mem_scalarTorsionIdeal [hp : Fact p.Prime] {x : R}
    (hx : x ∈ scalarTorsionIdeal ℤ R) : ∃ d : ℕ, (p : R) ^ d * x = 0 := by
  obtain ⟨n, hn, hnx⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero.mp
    (mem_scalarTorsionIdeal_int_iff.mp hx))
  -- Write `n = p ^ d * m` with `p ∤ m`; then `m` is invertible.
  obtain ⟨d, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.out.ne_one
  refine ⟨d, ?_⟩
  have hm : IsUnit (m : R) := by
    have := isUnit_intCast_of_dvd_imp hR (m := m) (by exact_mod_cast (Nat.pos_of_mul_pos_left
      (Nat.pos_of_ne_zero hn.ne')).ne') fun h ↦ (hpm (Int.natCast_dvd_natCast.mp h)).elim
    exact_mod_cast this
  refine hm.mul_left_cancel ?_
  rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow] at hnx
  linear_combination hnx

/-- In a nonzero `p`-local ring in which `p` is not invertible, the image of a rational `t` is a
unit exactly when `t ≠ 0` and `v_p(t) = 0` (Carmeli, Schlank and Yanovski, Remark 4.1.12). -/
theorem isUnit_unitDenSubringHom_iff [Nontrivial R] (hpR : ¬ IsUnit (p : R))
    (t : unitDenSubring R) :
    IsUnit (unitDenSubringHom R t) ↔ (t : ℚ) ≠ 0 ∧ padicValRat p t = 0 := by
  have hden := mem_unitDenSubring_iff.mp t.property
  -- `p` does not divide the denominator, which is a unit.
  have hpden : ¬ p ∣ (t : ℚ).den := fun h ↦ hpR (hden.natCast_of_dvd h)
  have hval : padicValRat p t = padicValInt p (t : ℚ).num := by
    rw [padicValRat_def, multiplicity_eq_zero_of_not_dvd hpden, Nat.cast_zero, sub_zero]
  have hmul := den_mul_unitDenSubringHom t
  constructor
  · intro hu
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · have : t = 0 := Subtype.ext h0
      rw [this, _root_.map_zero] at hu
      exact not_isUnit_zero hu
    · -- If `p` divided the numerator, `p` would divide the unit `den * t` in `R`.
      rw [hval, Nat.cast_eq_zero, padicValInt.eq_zero_iff]
      refine Or.inr <| Or.inr fun hpnum ↦ hpR ?_
      obtain ⟨c, hc⟩ := hpnum
      have : IsUnit (((t : ℚ).num : ℤ) : R) := hmul ▸ hden.mul hu
      rw [hc, Int.cast_mul, Int.cast_natCast] at this
      exact isUnit_of_mul_isUnit_left this
  · rintro ⟨ht0, hv⟩
    have hnum0 : (t : ℚ).num ≠ 0 := Rat.num_ne_zero.mpr ht0
    have hnum : IsUnit (((t : ℚ).num : ℤ) : R) := by
      refine isUnit_intCast_of_dvd_imp hR hnum0 fun h ↦ ?_
      rw [hval, Nat.cast_eq_zero, padicValInt.eq_zero_iff] at hv
      -- `p ≠ 1`, since `1` is a unit.
      have hp1 : p ≠ 1 := by
        rintro rfl
        exact hpR (by simp)
      exact ((hv.resolve_left hp1).resolve_left hnum0 h).elim
    rw [← hmul] at hnum
    exact isUnit_of_mul_isUnit_right hnum

/-- In a `p`-local ring in which `p` is invertible, every nonzero rational element is a unit. -/
theorem isUnit_unitDenSubringHom_of_isUnit_natCast (hpR : IsUnit (p : R))
    {t : unitDenSubring R} (ht : (t : ℚ) ≠ 0) : IsUnit (unitDenSubringHom R t) := by
  have hnum : IsUnit (((t : ℚ).num : ℤ) : R) :=
    isUnit_intCast_of_dvd_imp hR (Rat.num_ne_zero.mpr ht) fun _ ↦ hpR
  rw [← den_mul_unitDenSubringHom] at hnum
  exact isUnit_of_mul_isUnit_right hnum

end PLocal

namespace AddPDerivation

variable [hp : Fact p.Prime] (δ : AddPDerivation p R)
include δ

/-- The value of `δ` at `p ^ (d + 1) * x`, by `TauCeti.AddPDerivation.map_intCast_mul`. -/
private theorem map_natCast_pow_succ_mul (d k : ℕ) (hk : p = k + 2) (x : R) :
    δ ((p : R) ^ (d + 1) * x) = (p : R) ^ (d + 1) * δ x +
      ((p : R) ^ d - (p : R) ^ (d + (d + 1) * (k + 1))) * x ^ p := by
  have h := δ.map_intCast_mul ((p : ℤ) ^ (d + 1)) x
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hq : ((p : ℤ) ^ (d + 1) - ((p : ℤ) ^ (d + 1)) ^ p) / p =
      (p : ℤ) ^ d - (p : ℤ) ^ (d + (d + 1) * (k + 1)) := by
    -- `(d + 1) * p = 1 + (d + (d + 1) * (k + 1))`, so `p` divides the numerator exactly.
    have he : ((p : ℤ) ^ (d + 1)) ^ p = p * (p : ℤ) ^ (d + (d + 1) * (k + 1)) := by
      rw [← pow_mul, ← pow_succ']
      congr 1
      rw [hk]
      ring
    rw [he, pow_succ', ← mul_sub, Int.mul_ediv_cancel_left _ hp0]
  rw [hq] at h
  push_cast at h
  exact h

/-- If `p ^ (d + 1) * x = 0`, then `p ^ d * x ^ (p + 1) = 0`: apply `δ` to `p ^ (d + 1) * x` and
multiply by `x` (Carmeli, Schlank and Yanovski, proof of Proposition 4.1.10). -/
theorem natCast_pow_mul_pow_succ_eq_zero {x : R} {d : ℕ} (h : (p : R) ^ (d + 1) * x = 0) :
    (p : R) ^ d * x ^ (p + 1) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, (Nat.sub_add_cancel hp.out.two_le).symm⟩
  have hδ := δ.map_natCast_pow_succ_mul d k hk x
  rw [h, map_zero] at hδ
  -- The term `p ^ (d + (d + 1) * (k + 1)) * x` contains the factor `p ^ (d + 1) * x`.
  have hsplit : (p : R) ^ (d + (d + 1) * (k + 1)) * x ^ (p + 1) =
      (p : R) ^ (d * (k + 1) + k) * x ^ p * ((p : R) ^ (d + 1) * x) := by
    rw [hk]
    ring
  rw [h, mul_zero] at hsplit
  linear_combination -x * hδ - δ x * h + hsplit

/-- `p`-power torsion is nilpotent in a ring with an additive `p`-derivation: if `p ^ d * x = 0`
then `x ^ (p + 1) ^ d = 0` (Carmeli, Schlank and Yanovski, Proposition 4.1.10). -/
theorem pow_eq_zero_of_natCast_pow_mul_eq_zero {x : R} {d : ℕ} (h : (p : R) ^ d * x = 0) :
    x ^ (p + 1) ^ d = 0 := by
  induction d generalizing x with
  | zero => simpa using h
  | succ d ih =>
    rw [pow_succ', pow_mul]
    exact ih (δ.natCast_pow_mul_pow_succ_eq_zero h)

/-- If `n * x = 0` for an integer `n`, then `n ^ 2 * δ x = 0`: by
`TauCeti.AddPDerivation.map_intCast_mul`, `n * δ x` is a multiple of `x ^ p`, which `n` kills
(compare Carmeli, Schlank and Yanovski, proof of Proposition 4.1.13). -/
theorem intCast_sq_mul_eq_zero {x : R} {n : ℤ} (h : (n : R) * x = 0) : (n : R) ^ 2 * δ x = 0 := by
  have hδ := δ.map_intCast_mul n x
  rw [h, map_zero] at hδ
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
  have hxp : x ^ p = x ^ k * x := by rw [hk, pow_succ]
  set c : R := (((n - n ^ p) / p : ℤ) : R)
  linear_combination (-(n : R)) * hδ - c * x ^ k * h - c * n * hxp

/-- An additive `p`-derivation preserves the ideal of elements of finite additive order
(Carmeli, Schlank and Yanovski, Proposition 4.1.13, there for `p`-local rings). Hence it induces
an additive `p`-derivation `δ.quotient (scalarTorsionIdeal ℤ R) _` on the torsion-free quotient,
compatible with the quotient map. -/
theorem map_mem_scalarTorsionIdeal {x : R} (hx : x ∈ scalarTorsionIdeal ℤ R) :
    δ x ∈ scalarTorsionIdeal ℤ R := by
  obtain ⟨n, hn, hnx⟩ := (isOfFinAddOrder_iff_zsmul_eq_zero.mp
    (mem_scalarTorsionIdeal_int_iff.mp hx))
  refine mem_scalarTorsionIdeal_int_iff.mpr (isOfFinAddOrder_iff_zsmul_eq_zero.mpr
    ⟨n ^ 2, pow_ne_zero 2 hn, ?_⟩)
  rw [zsmul_eq_mul] at hnx ⊢
  rw [Int.cast_pow]
  exact δ.intCast_sq_mul_eq_zero hnx

section PLocal

variable (hR : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R))
include hR

/-- In a `p`-local ring with an additive `p`-derivation, every element of finite additive order is
nilpotent (Carmeli, Schlank and Yanovski, Proposition 4.1.10). -/
theorem isNilpotent_of_mem_scalarTorsionIdeal {x : R} (hx : x ∈ scalarTorsionIdeal ℤ R) :
    IsNilpotent x := by
  obtain ⟨d, hd⟩ := exists_natCast_pow_mul_eq_zero_of_mem_scalarTorsionIdeal hR hx
  exact ⟨_, δ.pow_eq_zero_of_natCast_pow_mul_eq_zero hd⟩

/-- A nonzero `p`-local ring with an additive `p`-derivation has characteristic zero, so
`ℤ[S⁻¹]` embeds into it (`TauCeti.unitDenSubringHom_injective`; Carmeli, Schlank and Yanovski,
Proposition 4.1.11). -/
theorem charZero [Nontrivial R] : CharZero R := by
  refine charZero_of_inj_zero fun n hn ↦ ?_
  by_contra hn0
  -- Otherwise `1` has finite additive order, hence is nilpotent.
  have h1 : (1 : R) ∈ scalarTorsionIdeal ℤ R :=
    mem_scalarTorsionIdeal_int_iff.mpr
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_ne_zero hn0, by simpa using hn⟩)
  exact not_isNilpotent_one (δ.isNilpotent_of_mem_scalarTorsionIdeal hR h1)

/-- In a `p`-local ring with an additive `p`-derivation, the map to the torsion-free quotient
`R ⧸ scalarTorsionIdeal ℤ R` detects units, since its kernel consists of nilpotent elements
(Carmeli, Schlank and Yanovski, Proposition 4.1.16). -/
theorem isUnit_mk_scalarTorsionIdeal_iff {x : R} :
    IsUnit (Ideal.Quotient.mk (scalarTorsionIdeal ℤ R) x) ↔ IsUnit x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx.map _⟩
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  -- `x * y - 1` is torsion, hence nilpotent, so `x * y` is a unit.
  rw [← _root_.map_mul, ← _root_.map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at hy
  have hu : IsUnit (x * y) := by
    simpa using (δ.isNilpotent_of_mem_scalarTorsionIdeal hR hy).isUnit_add_one
  exact isUnit_of_mul_isUnit_left hu

/-- **Descent to a rational unit** (Carmeli, Schlank and Yanovski, proof of Proposition 4.3.7): in
a `p`-local ring with an additive `p`-derivation `δ`, some iterate of `δ` sends a nonzero rational
element to a rational unit. If `p` is invertible every nonzero rational element is a unit;
otherwise `δ` acts on rational elements by the Fermat quotient, which lowers the `p`-adic
valuation by one until it reaches zero. -/
theorem exists_isUnit_iterate {x : R} (hx : x ∈ rationalSubring R) (hx0 : x ≠ 0) :
    ∃ k : ℕ, δ^[k] x ∈ rationalSubring R ∧ IsUnit (δ^[k] x) := by
  have : Nontrivial R := nontrivial_of_ne x 0 hx0
  obtain ⟨t, rfl⟩ := mem_rationalSubring_iff_exists_unitDenSubringHom.mp hx
  have ht0 : (t : ℚ) ≠ 0 := fun h ↦ hx0 (by rw [show t = 0 from Subtype.ext h, _root_.map_zero])
  by_cases hpR : IsUnit (p : R)
  · exact ⟨0, hx, isUnit_unitDenSubringHom_of_isUnit_natCast hR hpR ht0⟩
  -- The valuation of `t` is a natural number, since `p` does not divide its denominator.
  have hden : ¬ p ∣ (t : ℚ).den := fun h ↦
    hpR ((mem_unitDenSubring_iff.mp t.property).natCast_of_dvd h)
  have hv : padicValRat p t = (padicValInt p (t : ℚ).num : ℕ) := by
    rw [padicValRat_def, multiplicity_eq_zero_of_not_dvd hden, Nat.cast_zero, sub_zero]
  -- Induct on the valuation: `δ` replaces `t` by its Fermat quotient, of valuation one less.
  suffices H : ∀ (v : ℕ) (t : unitDenSubring R), (t : ℚ) ≠ 0 → padicValRat p t = v →
      ∃ k : ℕ, δ^[k] (unitDenSubringHom R t) ∈ rationalSubring R ∧
        IsUnit (δ^[k] (unitDenSubringHom R t)) from H _ t ht0 hv
  intro v
  induction v with
  | zero =>
    intro t ht0 hv
    exact ⟨0, mem_rationalSubring_iff_exists_unitDenSubringHom.mpr ⟨t, rfl⟩,
      (isUnit_unitDenSubringHom_iff hR hpR t).mpr ⟨ht0, by simpa using hv⟩⟩
  | succ v ih =>
    intro t _ hv
    have hpos : 0 < padicValRat p t := by
      rw [hv]
      positivity
    obtain ⟨k, hk⟩ := ih ⟨fermatQuotient p t, fermatQuotient_mem_unitDenSubring t.property⟩
      (fermatQuotient_ne_zero hpos) (by rw [padicValRat_fermatQuotient hpos, hv]; push_cast; ring)
    refine ⟨k + 1, ?_⟩
    rwa [Function.iterate_succ_apply, δ.map_unitDenSubringHom t]

end PLocal

end AddPDerivation

end TauCeti
