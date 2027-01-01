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
import TauCeti.Algebra.Ring.Invertible
import TauCeti.RingTheory.HahnSeries.PowerSeries
import TauCeti.RingTheory.LaurentSeries.SimplePole
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import TauCeti.RingTheory.PowerSeries.Exp.Subst

/-!
# The expansion of an admissible power series at a root of unity

Let `R` be a commutative `ℚ`-algebra with an action `ψ : ℕ+ →* (R →+* R)` and a unit `q` with
`ψ_r q = q ^ r`, for instance `ℚ(q)` with the substitutions `q ↦ q ^ r`. Let `F(t, q)` be an
admissible power series over `R` with constant coefficient `1`. Let `L_n ∈ ℤ[T;T⁻¹]` be its
plethystic coefficients. The coefficients of `F` can have poles of high order at roots of unity.
This file shows that the singular part is the exponential of a simple pole.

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

* `MvPowerSeries.exists_map_logOf_eq_plethysticPotential_add`: the expansion of the logarithm.
* `MvPowerSeries.exists_map_eq_subst_exp_plethysticPotential_mul`: the expansion of the series.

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
  have hden : φ (ψ r.toPNat' ((q : R) - 1)) = ofPowerSeries ℤ K ((u : K⟦X⟧) ^ r - 1) := by
    simp only [map_sub, map_one, map_pow, hq, hr', hφ]
  have hnum : φ (coeff n (adamsExpand ψ r.toPNat'
      (map (LaurentPolynomial.eval₂ (Int.castRingHom R) q) L))) =
        ofPowerSeries ℤ K (termNum L u n r) := by
    rw [termNum, ← coeff_map, ← coeff_map, adamsExpand_apply, adamsExpand_one_left]
    simp only [map_expand, map_map_laurentPolynomial_eval₂, hu]
  rw [← hden, ← map_mul, ← coeff_C_mul, ← adamsExpand_C, ← map_mul, hP, hnum]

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
    (n : σ →₀ ℕ) {r : ℕ} (hζ : ζ ^ r = 1) :
    2 * ((ζ : K) * PowerSeries.coeff 1 (termNum L u n r)) =
      r * (coeff n (adamsExpand 1 r.toPNat'
          (map (LaurentPolynomial.eval₂ (Int.castRingHom K) 1) L)) -
        coeff n (adamsExpand 1 r.toPNat' (plethysticDiscriminantExponent K L))) := by
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [termNum, pow_zero, ← map_one (Units.map ((PowerSeries.C : K →+* K⟦X⟧) : K →* K⟦X⟧)),
      ← map_map_laurentPolynomial_eval₂, ← map_adamsExpand (ψ := 1) (by simp), coeff_map]
    simp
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

/-- **The terms of the logarithm at a root of unity.** The term for `r` has a simple pole if
`m ∣ r`, and no pole otherwise. -/
private theorem exists_map_term_eq {m : ℕ}
    (hζ : (Polynomial.cyclotomic m K).IsRoot (ζ : K))
    (hq : ∀ r : ℕ+, ψ r (q : R) = (q : R) ^ (r : ℕ))
    (hL : ∀ n, plethysticCoeff ψ (q : R) F n =
      LaurentPolynomial.eval₂ (Int.castRingHom R) q (coeff n L))
    {φ : R →+* K⸨X⸩}
    (hφ : φ q = ofPowerSeries ℤ K (PowerSeries.C (ζ : K) + PowerSeries.X)) (n : σ →₀ ℕ)
    (r : ℕ) :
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
  rcases r.eq_zero_or_pos with rfl | hr
  · exact ⟨0, by simp, by simp⟩
  rcases eq_or_ne m 0 with rfl | hm
  · -- The constant polynomial `Φ_0 = 1` has a root only over the zero ring.
    have := subsingleton_of_zero_eq_one (by simpa using hζ.symm : (0 : K) = 1)
    exact ⟨0, by ext; exact Subsingleton.elim _ _, Subsingleton.elim _ _⟩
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
    have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
    have h1 := two_mul_coeff_one_termNum (L := L) hu n hζr
    rw [hζr] at hc
    obtain ⟨g, hg, hg0⟩ := LaurentSeries.exists_eq_single_add_and_constantCoeff_eq hr.ne'
      (by rw [← Units.val_pow_eq_pow_val, hζr, Units.val_one]) h
    rw [map_rat_smul PowerSeries.constantCoeff, hc] at hg hg0
    have h2 : (ζ : K) * PowerSeries.coeff 1 (termNum L u n r) = (r / 2 : ℚ) •
        (coeff n (adamsExpand 1 r.toPNat'
          (map (LaurentPolynomial.eval₂ (Int.castRingHom K) 1) L)) -
        coeff n (adamsExpand 1 r.toPNat' (plethysticDiscriminantExponent K L))) := by
      rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ two_ne_zero]
      simpa [Algebra.smul_def, map_ofNat (algebraMap ℚ K) 2] using h1
    refine ⟨g, ?_, ?_⟩
    · rw [hg, mul_smul_comm, mul_smul_comm, smul_smul, zpow_neg, zpow_ofNat, sq, mul_inv]
    · rw [hg0, map_rat_smul (PowerSeries.coeff 1), mul_smul_comm, h2, zpow_neg, zpow_ofNat,
        zpow_neg_one]
      match_scalars <;> field_simp
      ring
  · simp only [ite_eq_right hmr, ite_eq_left hmr, mul_zero, map_zero, zero_add, smul_zero, sub_zero,
      zero_sub, ← hc]
    obtain ⟨g, hg, hg0⟩ := LaurentSeries.exists_eq_ofPowerSeries_of_isRoot_cyclotomic
      (isUnit_natCast_of_ne_zero ℚ hm) hζ hmr h
    refine ⟨g, hg, ?_⟩
    rw [hg0, map_rat_smul PowerSeries.constantCoeff, mul_smul_comm, ← neg_sub, ringInverse_neg,
      neg_mul, smul_neg]

end Terms

/-! ### The expansion -/

section Expansion

variable {ψ : ℕ+ →* (R →+* R)} {q : Rˣ} {F : MvPowerSeries σ R} {L : MvPowerSeries σ ℤ[T;T⁻¹]}
  {φ : R →+* K⸨X⸩} {m : ℕ} {ζ : Kˣ}

/-- **The logarithm of an admissible power series at a root of unity.** Let `ψ_r q = q ^ r` for the
action `ψ` in the plethystic coefficients of `F`. At `q = ζ + X`, where `ζ` is a root of `Φ_m`, the
coefficients of `log F` have at most simple poles, with residues `ζ V(t ^ m) / m ^ 2`. The constant
term in `X` of the rest `G` is
`V(t ^ m) / (2 m ^ 2) - log δ(t ^ m) / 2 + log U_m(t)`. -/
theorem exists_map_logOf_eq_plethysticPotential_add (hF : constantCoeff F = 1)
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
  choose g hg hg0 using exists_map_term_eq (F := F) (σ := σ) hζ hq hL hφ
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
    calc coeff n (map φ (logOf F))
      _ = ∑ r ∈ n.degree.divisors,
          φ ((r : ℚ)⁻¹ • coeff n (adamsExpand ψ r.toPNat' (plethysticLog ψ F))) := by
        rw [coeff_map, ← adamsSum_zeta_plethysticLog ψ hF, coeff_adamsSum_zeta, map_sum]
      _ = _ := by
        rw [sum_congr rfl fun r _ ↦ hg n r, sum_add_distrib]
        simp only [hs, map_add, coeff_C_mul, coeff_map, hV, hG, map_sum, mul_sum]
  · ext1 n
    have hsum : coeff n (map PowerSeries.constantCoeff G) =
        (1 / 2 : ℚ) • coeff n (((m : ℚ) ^ 2)⁻¹ • expand m hm (plethysticPotential K L)) -
          (1 / 2 : ℚ) • (m : ℚ)⁻¹ • coeff n (expand m hm (logOf (plethysticDiscriminant K L))) -
            coeff n (plethysticRootSum L m ζ) := by
      rw [hV, hδ, coeff_plethysticRootSum, sum_filter, coeff_map, hG, map_sum,
        sum_congr rfl fun r _ ↦ hg0 n r]
      simp only [sum_sub_distrib, smul_sum]
    have h : ((m - 1) / (2 * m) : ℚ) = 1 / 2 - 1 / 2 * (m : ℚ)⁻¹ := by field_simp
    rw [hsum, logOf_plethysticRootUnit, h]
    simp only [map_add, map_sub, map_rat_smul (coeff n)]
    module

/-- The logarithm of `F` at `q = ζ + X`, with the pole written as a multiple of the inverse of
`h = log (1 + X / ζ)`. This removes `V` from the constant term in `X` of the rest. -/
private theorem exists_map_logOf_eq_ringInverse_log_mul_add (hF : constantCoeff F = 1)
    (hq : ∀ r : ℕ+, ψ r (q : R) = (q : R) ^ (r : ℕ))
    (hL : ∀ n, plethysticCoeff ψ (q : R) F n =
      LaurentPolynomial.eval₂ (Int.castRingHom R) q (coeff n L))
    (hm : m ≠ 0) (hζ : (Polynomial.cyclotomic m K).IsRoot (ζ : K))
    (hφ : φ q = ofPowerSeries ℤ K (PowerSeries.C (ζ : K) + PowerSeries.X)) :
    ∃ G : MvPowerSeries σ K⟦X⟧, constantCoeff G = 0 ∧
      map φ (logOf F) =
        C (Ring.inverse (ofPowerSeries ℤ K
            (PowerSeries.rescale ((ζ⁻¹ : Kˣ) : K) (PowerSeries.log K)))) *
          map HahnSeries.C (((m : ℚ) ^ 2)⁻¹ • expand m hm (plethysticPotential K L)) +
            map (ofPowerSeries ℤ K) G ∧
      map PowerSeries.constantCoeff G =
        (-1 / 2 : ℚ) • logOf (expand m hm (plethysticDiscriminant K L)) +
          logOf (plethysticRootUnit L hm ζ) := by
  obtain ⟨G, hG, hG0⟩ := exists_map_logOf_eq_plethysticPotential_add hF hq hL hm hζ hφ
  obtain ⟨e, he, he0⟩ := LaurentSeries.exists_ringInverse_rescale_log_eq ζ
  set V := ((m : ℚ) ^ 2)⁻¹ • expand m hm (plethysticPotential K L)
  have hV : constantCoeff V = 0 := by simp [V]
  have hG00 : constantCoeff G = 0 := by
    have h := congrArg constantCoeff hG
    simp only [map_add, map_mul, constantCoeff_map, constantCoeff_logOf hF, hV, map_zero, mul_zero,
      zero_add] at h
    exact HahnSeries.ofPowerSeries_injective (h.symm.trans (map_zero _).symm)
  refine ⟨G - C e * map PowerSeries.C V, by simp [hG00, hV], ?_, ?_⟩
  · rw [hG, he, map_sub, map_mul, map_C, map_map, HahnSeries.ofPowerSeries_comp_C, map_add]
    ring
  · have hhalf : C (algebraMap ℚ K (1 / 2)) * V = (1 / 2 : ℚ) • V := by
      ext n
      rw [coeff_C_mul, map_rat_smul (coeff n) (1 / 2) V, Algebra.smul_def]
    have hCV : map PowerSeries.constantCoeff (map PowerSeries.C V) = V := by
      ext n
      simp
    rw [map_sub, hG0, map_mul, map_C, he0, hCV, hhalf, logOf_expand m hm (by simp)]
    module

/-- **The expansion of an admissible power series at a root of unity.** Let `ψ_r q = q ^ r` for the
action `ψ` in the plethystic coefficients of `F`. At `q = ζ + X`, where `ζ` is a root of `Φ_m`, the
series `F` is
`exp (V(t ^ m) / (m ^ 2 h)) δ(t ^ m) ^ (-1 / 2) U_m(t) (1 + X W)` with `h = log (1 + X / ζ)`. The
power `δ(t ^ m) ^ (-1 / 2)` is the binomial series, and `W` has no constant term in `t`. -/
theorem exists_map_eq_subst_exp_plethysticPotential_mul (hF : constantCoeff F = 1)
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
  obtain ⟨G, hG, hlog, hval⟩ := exists_map_logOf_eq_ringInverse_log_mul_add hF hq hL hm hζ hφ
  obtain ⟨W, hW, hexp⟩ := exists_subst_exp_eq_map_C_mul hG
  refine ⟨W, hW, ?_⟩
  set P := C (Ring.inverse (ofPowerSeries ℤ K
    (PowerSeries.rescale ((ζ⁻¹ : Kˣ) : K) (PowerSeries.log K)))) *
      map HahnSeries.C (((m : ℚ) ^ 2)⁻¹ • expand m hm (plethysticPotential K L))
  have hP : PowerSeries.HasSubst P := .of_constantCoeff_zero (by simp [P])
  have hG' : PowerSeries.HasSubst G := .of_constantCoeff_zero hG
  have hGmap : PowerSeries.HasSubst (map (ofPowerSeries ℤ K) G) :=
    .of_constantCoeff_zero (by simp [hG])
  have hunits : (PowerSeries.exp K).subst (map PowerSeries.constantCoeff G) =
      (PowerSeries.binomialSeries K (-1 / 2 : ℚ)).subst
        (expand m hm (plethysticDiscriminant K L) - 1) * plethysticRootUnit L hm ζ := by
    rw [hval, PowerSeries.subst_exp_add (.of_constantCoeff_zero (by simp))
      (.of_constantCoeff_zero (by simp)), subst_exp_smul_logOf (by simp), subst_exp_logOf (by simp)]
  calc map φ F
    _ = (PowerSeries.exp K⸨X⸩).subst (map φ (logOf F)) := by
      rw [← map_subst_exp φ (.of_constantCoeff_zero (constantCoeff_logOf hF)), subst_exp_logOf hF]
    _ = (PowerSeries.exp K⸨X⸩).subst P *
          map (ofPowerSeries ℤ K) ((PowerSeries.exp K⟦X⟧).subst G) := by
      rw [hlog, PowerSeries.subst_exp_add hP hGmap, map_subst_exp _ hG']
    _ = _ := by rw [hexp, hunits, map_mul, map_map, HahnSeries.ofPowerSeries_comp_C, mul_assoc]

end Expansion

end MvPowerSeries
