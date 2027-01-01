/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Binomial
public import TauCeti.RingTheory.QCalculus.Plethystic.Invariants
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Data.PNat.Basic
import TauCeti.RingTheory.LaurentSeries.SimplePole
import TauCeti.RingTheory.MvPowerSeries.Dvd
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import TauCeti.RingTheory.PowerSeries.Exp.Subst

/-!
# The expansion of an admissible power series at a root of unity

Let `F(t, q)` be an admissible power series with constant coefficient `1` over a commutative
`ℚ`-algebra `R` with a unit `q`, for instance over `ℚ(q)`. Let `L_n ∈ ℤ[T;T⁻¹]` be its plethystic
coefficients. The coefficients of `F` can have poles of high order at roots of unity. This file
shows that the singular part is the exponential of a simple pole.

Let `ζ` be a root of the cyclotomic polynomial `Φ_m` with `m > 0`, in a commutative `ℚ`-algebra `K`,
for instance a primitive `m`-th root of unity in a field of characteristic zero. We substitute
`q = ζ + x` by a ring homomorphism `φ` from `R` to the Laurent series over `K` with
`φ q = ζ + x`. For `R = ℚ(q)` this is `RatFunc.laurentExpansionAt ℚ ζ`. Then

`log F(t, ζ + x) = ζ V(t ^ m) / (m ^ 2 x) + V(t ^ m) / (2 m ^ 2) - log δ(t ^ m) / 2 + log U_m(t)
  + O(x)`,

`F(t, ζ + x) = exp (V(t ^ m) / (m ^ 2 h)) δ(t ^ m) ^ (-1 / 2) U_m(t) (1 + x W)`,

where `h = log (1 + x / ζ)` and `W` is a power series in `t` and `x` without constant term in `t`.
Here `V`, `δ` and `U_m` are the potential `MvPowerSeries.plethysticPotential`, the discriminant
`MvPowerSeries.plethysticDiscriminant` and the root unit `MvPowerSeries.plethysticRootUnit`, and
`t ^ m` replaces every variable by its `m`-th power.

The proof expands each term `L_n(q ^ r) t ^ (r n) / (r (q ^ r - 1))` of `log F`. If `m ∣ r`, then
the denominator has a simple zero at `x = 0`, and the chain rule gives the constant term of the
quotient from `L_n(1)` and `L_n'(1)`. Otherwise the denominator is a unit at `x = 0`.

The homomorphism `RatFunc.laurentExpansionAt ℚ ζ` is injective, so by
`MvPowerSeries.map_injective` the expansion at one root of unity determines a series over `ℚ(q)`.

## Main results

* `MvPowerSeries.exists_map_logOf_eq`: the expansion of the logarithm.
* `MvPowerSeries.exists_map_eq_subst_exp_mul`: the expansion of the series.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, Lemma 2.3, (65)–(73).
-/

public section

open Finset LaurentPolynomial TauCeti
open HahnSeries (single ofPowerSeries)
open scoped LaurentSeries PowerSeries

namespace MvPowerSeries

variable {σ R K : Type*} [CommRing R] [Algebra ℚ R] [CommRing K] [Algebra ℚ K]

/-! ### The terms of the logarithm -/

section Terms

variable {ψ : ℕ+ →* (R →+* R)} {q : Rˣ} {F : MvPowerSeries σ R} {L : MvPowerSeries σ ℤ[T;T⁻¹]}
  {ζ : Kˣ} {u : K⟦X⟧ˣ}

/-- The coefficient of `t ^ n` in `∑ L_k(u ^ r) t ^ (r k)`. -/
private noncomputable def termNum (L : MvPowerSeries σ ℤ[T;T⁻¹]) (u : K⟦X⟧ˣ) (n : σ →₀ ℕ)
    (r : ℕ) : K⟦X⟧ :=
  coeff n (adamsExpand 1 r.toPNat'
    (map (LaurentPolynomial.eval₂ (Int.castRingHom K⟦X⟧) (u ^ r)) L))

omit [Algebra ℚ K] in
/-- The `r`-th term of the logarithm, without the denominator `q ^ r - 1`. -/
private theorem mul_map_coeff_adamsExpand_plethysticLog
    (hq : ∀ r : ℕ+, ψ r (q : R) = (q : R) ^ (r : ℕ))
    (hL : ∀ n, plethysticCoeff ψ (q : R) F n =
      LaurentPolynomial.eval₂ (Int.castRingHom R) q (coeff n L))
    {φ : R →+* K⸨X⸩} (hφ : φ q = ofPowerSeries ℤ K u) (n : σ →₀ ℕ) {r : ℕ} (hr : 0 < r) :
    ofPowerSeries ℤ K ((u : K⟦X⟧) ^ r - 1) *
        φ (coeff n (adamsExpand ψ r.toPNat' (plethysticLog ψ F))) =
      ofPowerSeries ℤ K (termNum L u n r) := by
  have hr' : (r.toPNat' : ℕ) = r := PNat.toPNat'_coe hr
  have hP : C ((q : R) - 1) * plethysticLog ψ F =
      map (LaurentPolynomial.eval₂ (Int.castRingHom R) q) L := by
    ext k
    rw [coeff_C_mul, ← plethysticCoeff_def, hL, coeff_map]
  have hu : Units.map (φ : R →* K⸨X⸩) (Units.map (ψ r.toPNat' : R →* R) q) =
      Units.map (ofPowerSeries ℤ K : K⟦X⟧ →* K⸨X⸩) (u ^ r) := by
    ext1
    simp [hq, hr', hφ]
  have h := congrArg (fun f ↦ φ (coeff n (adamsExpand ψ r.toPNat' f))) hP
  rw [map_mul, adamsExpand_C, coeff_C_mul, map_mul, map_sub, map_one, hq, hr', map_sub, map_pow,
    map_one, hφ] at h
  rw [map_sub, map_one, map_pow, h, termNum, ← coeff_map, ← coeff_map, adamsExpand_apply,
    map_expand, map_map_laurentPolynomial_eval₂, map_map_laurentPolynomial_eval₂, hu,
    adamsExpand_one_left, map_expand, map_map_laurentPolynomial_eval₂]

omit [Algebra ℚ K] in
private theorem constantCoeff_termNum
    (hu : Units.map ((PowerSeries.constantCoeff : K⟦X⟧ →+* K) : K⟦X⟧ →* K) u = ζ)
    (n : σ →₀ ℕ) (r : ℕ) : PowerSeries.constantCoeff (termNum L u n r) =
      coeff n (adamsExpand 1 r.toPNat'
        (map (LaurentPolynomial.eval₂ (Int.castRingHom K) (ζ ^ r)) L)) := by
  rw [termNum, ← coeff_map, map_adamsExpand (ψ' := 1) (by simp), map_map_laurentPolynomial_eval₂,
    map_pow, hu]

omit [Algebra ℚ K] in
/-- The chain rule for the numerators at `ζ ^ r = 1`. -/
private theorem two_mul_coeff_one_termNum (hu : (u : K⟦X⟧) = PowerSeries.C (ζ : K) + PowerSeries.X)
    (n : σ →₀ ℕ) {r : ℕ} (hr : 0 < r) (hζ : ζ ^ r = 1) :
    2 * ((ζ : K) * PowerSeries.coeff 1 (termNum L u n r)) =
      r * (coeff n (adamsExpand 1 r.toPNat'
          (map (LaurentPolynomial.eval₂ (Int.castRingHom K) 1) L)) -
        coeff n (adamsExpand 1 r.toPNat' (plethysticDiscriminantExponent K L))) := by
  obtain ⟨k, rfl⟩ | h0 := exists_nsmul_eq_or_coeff_adamsExpand_eq_zero
    (R := K⟦X⟧) (1 : ℕ+ →* (K⟦X⟧ →+* K⟦X⟧)) r.toPNat' n
  · have hu1 : Units.map ((PowerSeries.constantCoeff : K⟦X⟧ →+* K) : K⟦X⟧ →* K) (u ^ r) = 1 := by
      ext1
      simp [hu, ← hζ]
    have hpow : (ζ : K) * (ζ : K) ^ (r - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hr, ← Units.val_pow_eq_pow_val, hζ, Units.val_one]
    have hD := ((PowerSeries.derivative (R := K)).restrictScalars ℤ).map_laurentPolynomial_eval₂
      (u ^ r) (coeff k L)
    have hval : PowerSeries.constantCoeff (LaurentPolynomial.eval₂ (Int.castRingHom K⟦X⟧) (u ^ r)
        (derivative (coeff k L))) =
          LaurentPolynomial.eval₂ (Int.castRingHom K) 1 (derivative (coeff k L)) := by
      rw [LaurentPolynomial.hom_eval₂, hu1, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom K)]
    have hder : PowerSeries.constantCoeff (PowerSeries.derivative (R := K) ((u : K⟦X⟧) ^ r)) =
        r * (ζ : K) ^ (r - 1) := by
      rw [Derivation.leibniz_pow, hu]
      simp
    have hone : PowerSeries.coeff 1 (termNum L u ((r.toPNat' : ℕ) • k) r) =
        LaurentPolynomial.eval₂ (Int.castRingHom K) 1 (derivative (coeff k L)) *
          (r * (ζ : K) ^ (r - 1)) := by
      have h := congrArg PowerSeries.constantCoeff hD
      rw [smul_eq_mul, map_mul, RingHom.ext_int (algebraMap ℤ K⟦X⟧) (Int.castRingHom K⟦X⟧), hval,
        Units.val_pow_eq_pow_val, Derivation.restrictScalars_apply,
        Derivation.restrictScalars_apply, hder] at h
      rw [← h, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative,
        termNum, coeff_adamsExpand_nsmul, one_apply, RingHom.one_def, RingHom.id_apply, coeff_map]
      simp
    rw [hone, coeff_adamsExpand_nsmul, coeff_adamsExpand_nsmul]
    simp only [one_apply, RingHom.one_def, RingHom.id_apply, coeff_map,
      coeff_plethysticDiscriminantExponent]
    linear_combination (2 * r * LaurentPolynomial.eval₂ (Int.castRingHom K) 1
      (derivative (coeff k L))) * hpow
  · have h (f : MvPowerSeries σ K) : coeff n (adamsExpand 1 r.toPNat' f) = 0 := by
      have := h0 (map PowerSeries.C f)
      rw [← map_adamsExpand (ψ := 1) (by simp), coeff_map] at this
      simpa using congrArg PowerSeries.constantCoeff this
    rw [termNum, h0, h, h]
    simp

/-- Division by `r ((ζ + X) ^ r - 1)` for `ζ ^ r = 1`: the simple pole and the constant term. -/
private theorem exists_eq_single_add_of_pow_eq_one {ζ : K} {r : ℕ} (hr : 0 < r) (hζ : ζ ^ r = 1)
    {f : K⸨X⸩} {c : K⟦X⟧} {A E : K}
    (h : ofPowerSeries ℤ K ((PowerSeries.C ζ + PowerSeries.X) ^ r - 1) * f =
      ofPowerSeries ℤ K ((r : ℚ)⁻¹ • c))
    (hA : PowerSeries.constantCoeff c = A)
    (hE : 2 * (ζ * PowerSeries.coeff 1 c) = r * (A - E)) :
    ∃ g : K⟦X⟧, f = single (-1) (ζ * (r : ℚ) ^ (-2 : ℤ) • A) + ofPowerSeries ℤ K g ∧
      PowerSeries.constantCoeff g =
        (1 / 2 : ℚ) • (r : ℚ) ^ (-2 : ℤ) • A - (1 / 2 : ℚ) • (r : ℚ) ^ (-1 : ℤ) • E := by
  have hri : (r : K) * algebraMap ℚ K (r : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ K), ← map_mul, mul_inv_cancel₀ (by exact_mod_cast hr.ne'),
      map_one]
  have hsq : (r : ℚ) ^ (-2 : ℤ) • A = (r : ℚ)⁻¹ • (r : ℚ)⁻¹ • A := by
    rw [smul_smul, zpow_neg, zpow_ofNat, sq, mul_inv]
  have h22 : (2 : K) * algebraMap ℚ K (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul]
    norm_num
  obtain ⟨g, rfl⟩ := LaurentSeries.exists_eq_single_add_of_C_add_X_pow_sub_one_mul_eq
    (isUnit_natCast_of_ne_zero ℚ hr.ne') hζ h (r := ζ * (r : ℚ) ^ (-2 : ℤ) • A) (by
      rw [map_rat_smul PowerSeries.constantCoeff, hA, hsq]
      simp only [Algebra.smul_def]
      linear_combination ζ * algebraMap ℚ K (r : ℚ)⁻¹ * A * hri)
  refine ⟨g, rfl, ?_⟩
  have h2 := LaurentSeries.two_mul_natCast_mul_constantCoeff_eq hζ h
  rw [map_rat_smul PowerSeries.constantCoeff, map_rat_smul (PowerSeries.coeff 1), hA] at h2
  rw [hsq, zpow_neg_one]
  simp only [Algebra.smul_def] at h2 ⊢
  set i := algebraMap ℚ K (r : ℚ)⁻¹
  set j := algebraMap ℚ K (1 / 2)
  linear_combination j * i * h2 + j * i ^ 2 * hE -
    PowerSeries.constantCoeff g * (r * i * h22 + hri) - j * i * E * hri

/-- Division by `r ((ζ + X) ^ r - 1)` for a root `ζ` of `Φ_m` with `m ∤ r`: there is no pole. -/
private theorem exists_eq_ofPowerSeries_of_not_dvd {ζ : K} {m r : ℕ} (hm : m ≠ 0)
    (hζ : (Polynomial.cyclotomic m K).IsRoot ζ) (hmr : ¬ m ∣ r) {f : K⸨X⸩} {c : K⟦X⟧}
    (h : ofPowerSeries ℤ K ((PowerSeries.C ζ + PowerSeries.X) ^ r - 1) * f =
      ofPowerSeries ℤ K ((r : ℚ)⁻¹ • c)) :
    ∃ g : K⟦X⟧, f = ofPowerSeries ℤ K g ∧ PowerSeries.constantCoeff g =
      -((r : ℚ)⁻¹ • (Ring.inverse (1 - ζ ^ r) * PowerSeries.constantCoeff c)) := by
  obtain ⟨w, hw⟩ := PowerSeries.isUnit_C_add_X_pow_sub_one_of_isRoot_cyclotomic
    (isUnit_natCast_of_ne_zero ℚ hm) hζ hmr
  have hw0 : 1 - ζ ^ r =
      ((-Units.map ((PowerSeries.constantCoeff : K⟦X⟧ →+* K) : K⟦X⟧ →* K) w : Kˣ) : K) := by
    simp [hw]
  have hinv : PowerSeries.constantCoeff (↑w⁻¹ : K⟦X⟧) = -Ring.inverse (1 - ζ ^ r) := by
    rw [hw0, Ring.inverse_unit, inv_neg, Units.val_neg, neg_neg, ← map_inv, Units.coe_map,
      MonoidHom.coe_ofClass]
  refine ⟨↑w⁻¹ * ((r : ℚ)⁻¹ • c), ?_, ?_⟩
  · rw [map_mul, ← h, ← hw, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  · rw [map_mul, map_rat_smul PowerSeries.constantCoeff, hinv, neg_mul, mul_smul_comm]

/-- **The terms of the logarithm at a root of unity.** The term for `r` has a simple pole if
`m ∣ r`, and no pole otherwise. -/
private theorem exists_map_term_eq {m : ℕ} (hm : m ≠ 0)
    (hζ : (Polynomial.cyclotomic m K).IsRoot (ζ : K))
    (hq : ∀ r : ℕ+, ψ r (q : R) = (q : R) ^ (r : ℕ))
    (hL : ∀ n, plethysticCoeff ψ (q : R) F n =
      LaurentPolynomial.eval₂ (Int.castRingHom R) q (coeff n L))
    {φ : R →+* K⸨X⸩}
    (hφ : φ q = ofPowerSeries ℤ K (PowerSeries.C (ζ : K) + PowerSeries.X)) (n : σ →₀ ℕ) {r : ℕ}
    (hr : 0 < r) :
    ∃ g : K⟦X⟧, φ ((r : ℚ)⁻¹ • coeff n (adamsExpand ψ r.toPNat' (plethysticLog ψ F))) =
        single (-1) ((ζ : K) * if m ∣ r then (r : ℚ) ^ (-2 : ℤ) • coeff n (adamsExpand 1 r.toPNat'
          (map (LaurentPolynomial.eval₂ (Int.castRingHom K) 1) L)) else 0) +
          ofPowerSeries ℤ K g ∧
      PowerSeries.constantCoeff g =
        (1 / 2 : ℚ) • (if m ∣ r then (r : ℚ) ^ (-2 : ℤ) • coeff n (adamsExpand 1 r.toPNat'
          (map (LaurentPolynomial.eval₂ (Int.castRingHom K) 1) L)) else 0) -
        (1 / 2 : ℚ) • (if m ∣ r then (r : ℚ) ^ (-1 : ℤ) • coeff n (adamsExpand 1 r.toPNat'
          (plethysticDiscriminantExponent K L)) else 0) -
        if ¬ m ∣ r then (r : ℚ)⁻¹ • (Ring.inverse (1 - (ζ : K) ^ r) *
          coeff n (adamsExpand 1 r.toPNat'
            (map (LaurentPolynomial.eval₂ (Int.castRingHom K) (ζ ^ r)) L))) else 0 := by
  obtain ⟨u, hu⟩ : IsUnit (PowerSeries.C (ζ : K) + PowerSeries.X) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by simp)
  have hu' : Units.map ((PowerSeries.constantCoeff : K⟦X⟧ →+* K) : K⟦X⟧ →* K) u = ζ := by
    ext1
    simp [hu]
  have hc := constantCoeff_termNum (L := L) hu' n r
  have h : ofPowerSeries ℤ K ((PowerSeries.C (ζ : K) + PowerSeries.X) ^ r - 1) *
      φ ((r : ℚ)⁻¹ • coeff n (adamsExpand ψ r.toPNat' (plethysticLog ψ F))) =
        ofPowerSeries ℤ K ((r : ℚ)⁻¹ • termNum L u n r) := by
    rw [map_rat_smul φ, mul_smul_comm, ← hu,
      mul_map_coeff_adamsExpand_plethysticLog hq hL (hφ.trans (by rw [hu])) n hr,
      map_rat_smul (ofPowerSeries ℤ K)]
  by_cases hmr : m ∣ r
  · have hζr : ζ ^ r = 1 := by
      obtain ⟨c, rfl⟩ := hmr
      ext1
      rw [Units.val_pow_eq_pow_val, pow_mul, Polynomial.pow_eq_one_of_isRoot_cyclotomic hζ, one_pow,
        Units.val_one]
    simp only [ite_eq_left hmr, ite_eq_right (not_not.2 hmr), sub_zero]
    exact exists_eq_single_add_of_pow_eq_one hr (by rw [← Units.val_pow_eq_pow_val, hζr,
      Units.val_one]) h (by rw [hc, hζr]) (two_mul_coeff_one_termNum hu n hr hζr)
  · simp only [ite_eq_right hmr, ite_eq_left hmr, mul_zero, map_zero, zero_add, smul_zero, sub_zero,
      zero_sub, ← hc]
    exact exists_eq_ofPowerSeries_of_not_dvd hm hζ hmr h

end Terms

/-! ### The expansion -/

section Expansion

variable {ψ : ℕ+ →* (R →+* R)} {q : Rˣ} {F : MvPowerSeries σ R} {L : MvPowerSeries σ ℤ[T;T⁻¹]}
  {φ : R →+* K⸨X⸩} {m : ℕ} {ζ : Kˣ}

/-- **The logarithm of an admissible power series at a root of unity.** At `q = ζ + X`, where `ζ` is
a root of `Φ_m`, the coefficients of `log F` have at most simple poles, with residues
`ζ V(t ^ m) / m ^ 2`. The constant term in `X` of the rest `G` is
`V(t ^ m) / (2 m ^ 2) - log δ(t ^ m) / 2 + log U_m(t)`. -/
theorem exists_map_logOf_eq (hF : constantCoeff F = 1)
    (hq : ∀ r : ℕ+, ψ r (q : R) = (q : R) ^ (r : ℕ))
    (hL : ∀ n, plethysticCoeff ψ (q : R) F n =
      LaurentPolynomial.eval₂ (Int.castRingHom R) q (coeff n L))
    (hm : m ≠ 0) (hζ : (Polynomial.cyclotomic m K).IsRoot (ζ : K))
    (hφ : φ q = ofPowerSeries ℤ K (PowerSeries.C (ζ : K) + PowerSeries.X)) :
    ∃ G : MvPowerSeries σ K⟦X⟧,
      map φ (logOf F) =
        C (single (-1) (ζ : K)) *
            map HahnSeries.C (((m : ℚ) ^ 2)⁻¹ • expand m hm (plethysticPotential K L)) +
          map (ofPowerSeries ℤ K) G ∧
      map PowerSeries.constantCoeff G =
        (1 / 2 : ℚ) • ((m : ℚ) ^ 2)⁻¹ • expand m hm (plethysticPotential K L) -
          (1 / 2 : ℚ) • expand m hm (logOf (plethysticDiscriminant K L)) +
          logOf (plethysticRootUnit L hm ζ) := by
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  choose! g hg hg0 using fun (n : σ →₀ ℕ) (r : ℕ) (hr : r ∈ n.degree.divisors) ↦
    exists_map_term_eq hm hζ hq hL hφ n (Nat.pos_of_mem_divisors hr)
  let G : MvPowerSeries σ K⟦X⟧ := fun n ↦ ∑ r ∈ n.degree.divisors, g n r
  have hG (n : σ →₀ ℕ) : coeff n G = ∑ r ∈ n.degree.divisors, g n r := coeff_apply _ _
  have hV (n : σ →₀ ℕ) : coeff n (((m : ℚ) ^ 2)⁻¹ • expand m hm (plethysticPotential K L)) =
      ∑ r ∈ n.degree.divisors, if m ∣ r then (r : ℚ) ^ (-2 : ℤ) • coeff n (adamsExpand 1 r.toPNat'
        (map (LaurentPolynomial.eval₂ (Int.castRingHom K) 1) L)) else 0 := by
    rw [map_rat_smul (coeff n), plethysticPotential_def, coeff_expand_polylogSum, ← sum_filter,
      zpow_ofNat, inv_smul_smul₀ (pow_ne_zero 2 hm')]
  have hδ (n : σ →₀ ℕ) : (m : ℚ)⁻¹ • coeff n (expand m hm (logOf (plethysticDiscriminant K L))) =
      ∑ r ∈ n.degree.divisors, if m ∣ r then (r : ℚ) ^ (-1 : ℤ) • coeff n (adamsExpand 1 r.toPNat'
        (plethysticDiscriminantExponent K L)) else 0 := by
    rw [logOf_plethysticDiscriminant, coeff_expand_polylogSum, ← sum_filter, zpow_one,
      inv_smul_smul₀ hm']
  have hs (a : K) : single (-1 : ℤ) ((ζ : K) * a) = single (-1) (ζ : K) * HahnSeries.C a := by
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero]
  refine ⟨G, ?_, ?_⟩
  · ext1 n
    rw [coeff_map, ← adamsSum_zeta_plethysticLog ψ hF, coeff_adamsSum_zeta, map_sum,
      sum_congr rfl (hg n), sum_add_distrib, map_add, coeff_C_mul, coeff_map, coeff_map, hV, hG,
      map_sum (ofPowerSeries ℤ K), map_sum HahnSeries.C, mul_sum]
    simp only [hs]
  · ext1 n
    rw [coeff_map, hG, map_sum, sum_congr rfl (hg0 n), sum_sub_distrib, sum_sub_distrib,
      ← smul_sum, ← smul_sum, ← hV, ← hδ, ← sum_filter, ← coeff_plethysticRootSum,
      logOf_plethysticRootUnit]
    simp only [map_add, map_sub, map_rat_smul (coeff n)]
    have h : ((m - 1) / (2 * m) : ℚ) = 1 / 2 - 1 / 2 * (m : ℚ)⁻¹ := by field_simp
    rw [h]
    module

/-- The inverse of `h = log (1 + X / ζ)` is `ζ / X + 1 / 2 + O(X)`. -/
private theorem exists_inverse_log_eq (ζ : Kˣ) :
    ∃ e : K⟦X⟧, Ring.inverse (ofPowerSeries ℤ K
        (PowerSeries.rescale ((ζ⁻¹ : Kˣ) : K) (PowerSeries.log K))) =
      single (-1) (ζ : K) + ofPowerSeries ℤ K e ∧
      PowerSeries.constantCoeff e = algebraMap ℚ K (1 / 2) := by
  set h := PowerSeries.rescale ((ζ⁻¹ : Kˣ) : K) (PowerSeries.log K)
  set v : K⟦X⟧ := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) h
  have hv0 : PowerSeries.constantCoeff v = ((ζ⁻¹ : Kˣ) : K) := by
    simp [v, h, PowerSeries.coeff_rescale, PowerSeries.coeff_log,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hv1 : PowerSeries.coeff 1 v = -(((ζ⁻¹ : Kˣ) : K) ^ 2 * algebraMap ℚ K (1 / 2)) := by
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_log,
      ite_eq_right (by decide), ← mul_neg, ← map_neg]
    norm_num
  have hX : h = PowerSeries.X * v := by
    have h0 : PowerSeries.constantCoeff h = 0 := by
      simp [h, PowerSeries.coeff_rescale, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [← PowerSeries.sub_const_eq_X_mul_shift, h0, map_zero, sub_zero]
  have hv : IsUnit v := PowerSeries.isUnit_iff_constantCoeff.2 (by simp [hv0])
  have hh : IsUnit (ofPowerSeries ℤ K h) := by
    rw [hX, map_mul, HahnSeries.ofPowerSeries_X, ← LaurentSeries.val_unitX]
    exact (Units.isUnit _).mul (hv.map _)
  have hinv : ofPowerSeries ℤ K (PowerSeries.X * v) * Ring.inverse (ofPowerSeries ℤ K h) =
      ofPowerSeries ℤ K 1 := by
    rw [← hX, Ring.mul_inverse_cancel _ hh, map_one]
  obtain ⟨e, he⟩ := LaurentSeries.exists_eq_single_add_of_X_mul_mul_eq hv hinv (r := (ζ : K))
    (by simp [hv0])
  refine ⟨e, he, ?_⟩
  rw [he] at hinv
  have h1 := (LaurentSeries.constantCoeff_eq_and_coeff_one_eq_of_X_mul_mul_eq hinv).2
  rw [hv0, hv1, PowerSeries.coeff_one, ite_eq_right one_ne_zero] at h1
  have h2 : (ζ : K) * ((ζ⁻¹ : Kˣ) : K) = 1 := ζ.mul_inv
  linear_combination -(ζ : K) * h1 + (algebraMap ℚ K (1 / 2) * (ζ * ((ζ⁻¹ : Kˣ) : K) + 1) -
    PowerSeries.constantCoeff e) * h2

omit [Algebra ℚ K] in
/-- The exponential commutes with coefficient homomorphisms. -/
private theorem map_subst_exp {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →+* B) {g : MvPowerSeries σ A} (hg : constantCoeff g = 0) :
    map f ((PowerSeries.exp A).subst g) = (PowerSeries.exp B).subst (map f g) := by
  rw [PowerSeries.map_subst (.of_constantCoeff_zero hg), PowerSeries.map_exp]

/-- The exponential of a power series over `K⟦X⟧`, split into its value at `X = 0` and a factor in
`1 + X K⟦X⟧⟦t⟧`. -/
private theorem exists_subst_exp_eq_mul {G : MvPowerSeries σ K⟦X⟧} (hG : constantCoeff G = 0) :
    ∃ W : MvPowerSeries σ K⟦X⟧, constantCoeff W = 0 ∧ (PowerSeries.exp K⟦X⟧).subst G =
      map PowerSeries.C ((PowerSeries.exp K).subst (map PowerSeries.constantCoeff G)) *
        (1 + C PowerSeries.X * W) := by
  have hcancel {f W : MvPowerSeries σ K⟦X⟧} (h : f = C PowerSeries.X * W)
      (hf : constantCoeff f = 0) : constantCoeff W = 0 := by
    rw [h, map_mul, constantCoeff_C] at hf
    exact PowerSeries.X_mul_cancel (hf.trans (mul_zero _).symm)
  have hB : constantCoeff (map (PowerSeries.C (R := K)) (map PowerSeries.constantCoeff G)) = 0 := by
    simp [hG]
  obtain ⟨Y, hY⟩ := C_X_dvd_iff.2 (show map PowerSeries.constantCoeff
    (G - map PowerSeries.C (map PowerSeries.constantCoeff G)) = 0 by ext; simp)
  have hY0 : constantCoeff (C PowerSeries.X * Y) = 0 := by rw [← hY, map_sub, hG, hB, sub_zero]
  have hE0 : constantCoeff ((PowerSeries.exp K⟦X⟧).subst (C PowerSeries.X * Y)) = 1 :=
    (PowerSeries.constantCoeff_subst_of_constantCoeff_zero hY0 _).trans (by simp)
  obtain ⟨W, hW⟩ := C_X_dvd_iff.2 (show map PowerSeries.constantCoeff
    ((PowerSeries.exp K⟦X⟧).subst (C PowerSeries.X * Y) - 1) = 0 by
      rw [map_sub, map_subst_exp _ hY0, map_mul, map_C, PowerSeries.constantCoeff_X, map_zero,
        zero_mul, map_one, PowerSeries.subst_zero_eq_C_constantCoeff]
      simp)
  refine ⟨W, hcancel hW (by rw [map_sub, hE0, map_one, sub_self]), ?_⟩
  rw [← hW, add_sub_cancel, map_subst_exp _ (by simp [hG]), ← PowerSeries.subst_exp_add
    (.of_constantCoeff_zero hB) (.of_constantCoeff_zero hY0), ← hY, add_sub_cancel]

/-- The exponential of `r log f` is the binomial power `f ^ r`. -/
private theorem subst_exp_smul_logOf {f : MvPowerSeries σ K} (hf : constantCoeff f = 1) (r : ℚ) :
    (PowerSeries.exp K).subst (r • logOf f) = (PowerSeries.binomialSeries K r).subst (f - 1) := by
  have h : PowerSeries.HasSubst (f - 1) := .of_constantCoeff_zero (by simp [hf])
  rw [logOf_def, ← PowerSeries.subst_smul h, ← PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.log.smul' r) h, PowerSeries.subst_exp_smul_log]

/-- **The expansion of an admissible power series at a root of unity.** At `q = ζ + X`, where `ζ` is
a root of `Φ_m`, the series `F` is
`exp (V(t ^ m) / (m ^ 2 h)) δ(t ^ m) ^ (-1 / 2) U_m(t) (1 + X W)` with `h = log (1 + X / ζ)`. The
power `δ(t ^ m) ^ (-1 / 2)` is the binomial series, and `W` has no constant term in `t`. -/
theorem exists_map_eq_subst_exp_mul (hF : constantCoeff F = 1)
    (hq : ∀ r : ℕ+, ψ r (q : R) = (q : R) ^ (r : ℕ))
    (hL : ∀ n, plethysticCoeff ψ (q : R) F n =
      LaurentPolynomial.eval₂ (Int.castRingHom R) q (coeff n L))
    (hm : m ≠ 0) (hζ : (Polynomial.cyclotomic m K).IsRoot (ζ : K))
    (hφ : φ q = ofPowerSeries ℤ K (PowerSeries.C (ζ : K) + PowerSeries.X)) :
    ∃ W : MvPowerSeries σ K⟦X⟧, constantCoeff W = 0 ∧
      map φ F =
        (PowerSeries.exp K⸨X⸩).subst
            (C (Ring.inverse (ofPowerSeries ℤ K
                (PowerSeries.rescale ((ζ⁻¹ : Kˣ) : K) (PowerSeries.log K)))) *
              map HahnSeries.C (((m : ℚ) ^ 2)⁻¹ • expand m hm (plethysticPotential K L))) *
          map HahnSeries.C
            ((PowerSeries.binomialSeries K (-1 / 2 : ℚ)).subst
              (expand m hm (plethysticDiscriminant K L) - 1) * plethysticRootUnit L hm ζ) *
          map (ofPowerSeries ℤ K) (1 + C PowerSeries.X * W) := by
  obtain ⟨G, hG, hG0⟩ := exists_map_logOf_eq hF hq hL hm hζ hφ
  obtain ⟨e, he, he0⟩ := exists_inverse_log_eq ζ
  set V := ((m : ℚ) ^ 2)⁻¹ • expand m hm (plethysticPotential K L)
  have hV : constantCoeff V = 0 := by simp [V]
  have hC (g : MvPowerSeries σ K) :
      map HahnSeries.C g = map (ofPowerSeries ℤ K) (map PowerSeries.C g) := by
    ext1 n
    rw [coeff_map, coeff_map, coeff_map, HahnSeries.ofPowerSeries_C]
  have hlog : map φ (logOf F) = C (Ring.inverse (ofPowerSeries ℤ K
      (PowerSeries.rescale ((ζ⁻¹ : Kˣ) : K) (PowerSeries.log K)))) * map HahnSeries.C V +
        map (ofPowerSeries ℤ K) (G - C e * map PowerSeries.C V) := by
    rw [hG, he, map_sub, map_mul, map_C, ← hC, map_add]
    ring
  have hG00 : constantCoeff G = 0 := by
    have h := congrArg constantCoeff hG
    rw [constantCoeff_map, constantCoeff_logOf hF, map_zero, map_add, map_mul, constantCoeff_map,
      hV, map_zero, mul_zero, zero_add, constantCoeff_map] at h
    exact HahnSeries.ofPowerSeries_injective (h.symm.trans (map_zero _).symm)
  have hG' : constantCoeff (G - C e * map PowerSeries.C V) = 0 := by simp [hG00, hV]
  have hval : map PowerSeries.constantCoeff (G - C e * map PowerSeries.C V) =
      (-1 / 2 : ℚ) • logOf (expand m hm (plethysticDiscriminant K L)) +
        logOf (plethysticRootUnit L hm ζ) := by
    have hhalf : C (algebraMap ℚ K (1 / 2)) * V = (1 / 2 : ℚ) • V := by
      ext n
      rw [coeff_C_mul, map_rat_smul (coeff n) (1 / 2) V, Algebra.smul_def]
    have hCV : map PowerSeries.constantCoeff (map PowerSeries.C V) = V := by
      ext n
      simp
    rw [map_sub, hG0, map_mul, map_C, he0, hCV, hhalf, logOf_expand m hm (by simp)]
    module
  obtain ⟨W, hW, hexp⟩ := exists_subst_exp_eq_mul hG'
  refine ⟨W, hW, ?_⟩
  rw [← subst_exp_smul_logOf (by simp), ← subst_exp_logOf (constantCoeff_plethysticRootUnit L hm ζ),
    ← PowerSeries.subst_exp_add (.of_constantCoeff_zero (by simp))
      (.of_constantCoeff_zero (by simp)),
    ← hval, hC (PowerSeries.subst _ _), mul_assoc, ← map_mul, ← hexp, map_subst_exp _ hG',
    ← PowerSeries.subst_exp_add (.of_constantCoeff_zero (by simp [hV]))
      (.of_constantCoeff_zero (by rw [constantCoeff_map, hG', map_zero])), ← hlog,
    ← map_subst_exp _ (constantCoeff_logOf hF), subst_exp_logOf hF]

end Expansion

end MvPowerSeries
