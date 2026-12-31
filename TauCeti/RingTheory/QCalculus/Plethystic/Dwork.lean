/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.RingTheory.QCalculus.Plethystic.Admissible
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.RingTheory.LaurentSeries.SimplePole
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# The Dwork logarithm of an admissible power series

Let `R` be a commutative `ℚ`-algebra with an action `ψ` of the positive integers by ring
endomorphisms, let `q` be a unit of `R` with `ψ_r q = q ^ r`, and let `F` be a power series over `R`
with constant coefficient `1`. For a positive integer `p`, write `F(t ^ p, q ^ p)` for `ψ_p F`. The
*Dwork logarithm* `log F(t ^ p, q ^ p) - p log F(t, q)` keeps only the terms of the plethystic
expansion of `log F` whose index `ℓ` is prime to `p`: if `q - 1` is a unit, then in terms of the
plethystic coefficients `L_n` of `F`

```
log F(t ^ p, q ^ p) - p log F(t, q) =
  p ∑ (n ≠ 0), ∑ (ℓ ≥ 1, p ∤ ℓ), L_n(q ^ ℓ) t ^ (ℓ n) / (ℓ (1 - q ^ ℓ)).
```

The terms of `p log F(t, q)` with `p ∣ ℓ` cancel against `log F(t ^ p, q ^ p)`.

If `F` is admissible, so that every `L_n` is a Laurent polynomial in `q` with integer coefficients,
this identity makes the Dwork logarithm integral at roots of unity of order prime to `p`. Let `S` be
a commutative ring in which every natural number prime to `p` is a unit, for instance `ℤ_(p)[ζ]`,
and let `ζ ∈ S` be a root of the cyclotomic polynomial `Φ_m`, where `m` is a unit of `S` (as it is
when `p ∤ m`). Expand `q = ζ + x` by a ring homomorphism `φ` from `R` to the Laurent series in `x`
over an `S`-algebra `K`, for instance from `ℚ(q)` to `ℚ(ζ)⸨x⸩`. Then the Dwork logarithm lies in
`(p / x) S⟦x⟧` in every degree in `t`. Apart from the integral `L_n(q ^ ℓ)`, the terms have the
denominators `ℓ`, a unit of `S`, and `1 - (ζ + x) ^ ℓ`, which is `x` times a unit of `S⟦x⟧` if
`m ∣ ℓ` and a unit otherwise. So a simple pole at `x = 0` remains, and it can be nonzero.

## Main results

* `MvPowerSeries.coeff_logOf_adamsExpand_sub_nsmul_logOf`: the Dwork logarithm in terms of the
  plethystic logarithm `Log F`.
* `MvPowerSeries.coeff_logOf_adamsExpand_sub_nsmul_logOf_eq_sum`: the same in terms of the
  plethystic coefficients `L_n`, the displayed identity.
* `MvPowerSeries.IsPlethysticAdmissible.exists_map_coeff_logOf_adamsExpand_sub_nsmul_logOf_eq`,
  `MvPowerSeries.IsPlethysticAdmissible.exists_map_logOf_adamsExpand_sub_nsmul_logOf_eq`: the
  integrality of the Dwork logarithm of an admissible series at `q = ζ + x`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, §2.2, Lemma 2.5, (74)–(75).
-/

public section

open Finset HahnSeries
open scoped LaurentSeries

namespace MvPowerSeries

variable {σ R : Type*} [CommRing R] [Algebra ℚ R] (ψ : ℕ+ →* (R →+* R))

/-! ### The Dwork identity -/

/-- **The Dwork identity for the plethystic logarithm.** The Dwork logarithm
`log F(t ^ p, q ^ p) - p log F(t, q)` is `-p` times the sum of the terms `ψ_r (Log F) / r` of
`log F` for which `p` does not divide `r`. -/
theorem coeff_logOf_adamsExpand_sub_nsmul_logOf {F : MvPowerSeries σ R} (hF : constantCoeff F = 1)
    (p : ℕ+) (n : σ →₀ ℕ) :
    coeff n (logOf (adamsExpand ψ p F) - (p : ℕ) • logOf F) =
      -((p : ℕ) • ∑ r ∈ n.degree.divisors with ¬ (p : ℕ) ∣ r,
        (r : ℚ)⁻¹ • coeff n (adamsExpand ψ r.toPNat' (plethysticLog ψ F))) := by
  have hp : ((p : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p.ne_zero
  rw [← coeff_logOf_sub_adamsExpand_logOf ψ hF p n, logOf_adamsExpand ψ p hF, map_sub, map_nsmul,
    smul_sub, neg_sub, ← Nat.cast_smul_eq_nsmul ℚ (p : ℕ) (((p : ℕ) : ℚ)⁻¹ • _), smul_smul,
    mul_inv_cancel₀ hp, one_smul]

/-- **The Dwork identity.** If `q - 1` is a unit and `ψ_r q = q ^ r`, and `L` collects the
plethystic coefficients `L_n` of `F`, then

`log F(t ^ p, q ^ p) - p log F(t, q) = p ∑ (ℓ ≥ 1, p ∤ ℓ), (ψ_ℓ L) / (ℓ (1 - q ^ ℓ))`.

Here `ψ_ℓ` also replaces every variable by its `ℓ`-th power, so `ψ_ℓ L` has the terms
`L_n(q ^ ℓ) t ^ (ℓ n)`, and only the divisors `ℓ` of `|n|` contribute to the coefficient of
`t ^ n`. -/
theorem coeff_logOf_adamsExpand_sub_nsmul_logOf_eq_sum {q : R} (hq1 : IsUnit (q - 1))
    (hq : ∀ r : ℕ+, ψ r q = q ^ (r : ℕ)) {F L : MvPowerSeries σ R} (hF : constantCoeff F = 1)
    (hL : ∀ n, plethysticCoeff ψ q F n = coeff n L) (p : ℕ+) (n : σ →₀ ℕ) :
    coeff n (logOf (adamsExpand ψ p F) - (p : ℕ) • logOf F) =
      (p : ℕ) • ∑ r ∈ n.degree.divisors with ¬ (p : ℕ) ∣ r,
        (r : ℚ)⁻¹ • (Ring.inverse (1 - q ^ r) * coeff n (adamsExpand ψ r.toPNat' L)) := by
  obtain ⟨u, hu⟩ := hq1
  -- `Log F = (q - 1)⁻¹ L`, and `ψ_r` sends `(q - 1)⁻¹` to `(q ^ r - 1)⁻¹ = -(1 - q ^ r)⁻¹`.
  have hlog : plethysticLog ψ F = C ((u⁻¹ : Rˣ) : R) * L := by
    ext n
    rw [coeff_C_mul, ← hL, plethysticCoeff_def, ← hu, Units.inv_mul_cancel_left]
  have hinv {r : ℕ} (hr : 0 < r) :
      ψ r.toPNat' ((u⁻¹ : Rˣ) : R) = -Ring.inverse (1 - q ^ r) := by
    have h : (1 - q ^ r : R) = ((-Units.map (ψ r.toPNat' : R →* R) u : Rˣ) : R) := by
      simp [hu, hq, PNat.toPNat'_coe hr]
    rw [h, Ring.inverse_unit, inv_neg, Units.val_neg, neg_neg, ← map_inv]
    simp
  rw [coeff_logOf_adamsExpand_sub_nsmul_logOf ψ hF, ← smul_neg, ← sum_neg_distrib]
  refine congrArg _ (sum_congr rfl fun r hr ↦ ?_)
  rw [hlog, map_mul, adamsExpand_C, coeff_C_mul,
    hinv (Nat.pos_of_mem_divisors (mem_filter.1 hr).1), neg_mul, smul_neg, neg_neg]

/-! ### Integrality at roots of unity -/

section RootOfUnity

variable {K S : Type*} [CommRing K] [CommRing S] [Algebra S K]

/-- The coefficients of `ψ_r (Log F)` of an admissible series `F`, expanded at `q = ζ + x`, have at
most a simple pole with integral coefficients, if `r` is a unit. -/
private theorem exists_X_mul_map_coeff_adamsExpand_plethysticLog_eq {q : Rˣ}
    (hq : ∀ r : ℕ+, ψ r q = (q : R) ^ (r : ℕ)) {F : MvPowerSeries σ R}
    (hF : IsPlethysticAdmissible ψ q F) {m : ℕ} (hm : IsUnit (m : S)) {ζ : S}
    (hζ : (Polynomial.cyclotomic m S).IsRoot ζ) {φ : R →+* K⸨X⸩}
    (hφ : φ q = ofPowerSeries ℤ K (PowerSeries.C (algebraMap S K ζ) + PowerSeries.X)) {r : ℕ+}
    (hr : IsUnit ((r : ℕ) : S)) (n : σ →₀ ℕ) :
    ∃ g : PowerSeries S, ofPowerSeries ℤ K PowerSeries.X *
        φ (coeff n (adamsExpand ψ r (plethysticLog ψ F))) =
      ofPowerSeries ℤ K (PowerSeries.map (algebraMap S K) g) := by
  let G : PowerSeries S →+* K⸨X⸩ := (ofPowerSeries ℤ K).comp (PowerSeries.map (algebraMap S K))
  have hG (f : PowerSeries S) : G f = ofPowerSeries ℤ K (PowerSeries.map (algebraMap S K) f) :=
    rfl
  obtain ⟨k, rfl⟩ | h := exists_nsmul_eq_or_coeff_adamsExpand_eq_zero ψ r n
  swap
  · exact ⟨0, by rw [h, map_zero, mul_zero, map_zero, map_zero]⟩
  rw [coeff_adamsExpand_nsmul]
  -- The unit `ζ + x` of `S⟦x⟧` is sent to `q`.
  have hζ1 : IsUnit ζ := by
    rcases eq_or_ne m 0 with rfl | hm0
    · have := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 (by simpa using hm))
      exact isUnit_of_subsingleton ζ
    · exact .of_pow_eq_one (Polynomial.pow_eq_one_of_isRoot_cyclotomic hζ) hm0
  have hζu : IsUnit (PowerSeries.C ζ + PowerSeries.X : PowerSeries S) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by simpa using hζ1)
  have hw : Units.map (G : PowerSeries S →* K⸨X⸩) hζu.unit = Units.map (φ : R →* K⸨X⸩) q :=
    Units.ext (by simp [G, hφ])
  -- `ψ_r L_k` is a Laurent polynomial in `q ^ r`, so its expansion is a power series `c`.
  obtain ⟨P, hP⟩ := hF.plethysticCoeff_mem k
  have hψP : φ (ψ r (plethysticCoeff ψ q F k)) =
      G (LaurentPolynomial.eval₂ (Int.castRingHom _) (hζu.unit ^ (r : ℕ)) P) := by
    rw [← hP, ← RingHom.comp_apply, LaurentPolynomial.hom_eval₂, LaurentPolynomial.hom_eval₂,
      RingHom.ext_int (G.comp _) ((φ.comp (ψ r)).comp _), map_pow, hw, ← map_pow]
    congr 2
    exact Units.ext (by simp [hq])
  -- Divide by `(ζ + x) ^ r - 1`, which divides `x`.
  obtain ⟨d, hd⟩ := PowerSeries.C_add_X_pow_sub_one_dvd_X_of_isRoot_cyclotomic hm hζ hr
  refine ⟨d * LaurentPolynomial.eval₂ (Int.castRingHom _) (hζu.unit ^ (r : ℕ)) P, ?_⟩
  have hX : ofPowerSeries ℤ K PowerSeries.X = G PowerSeries.X := by simp [G]
  rw [plethysticCoeff_def, map_mul, map_sub, map_one, hq, map_mul, map_sub, map_pow, map_one,
    hφ] at hψP
  rw [← hG, map_mul, ← hψP, hX, hd, map_mul, map_sub, map_pow, map_one]
  simp only [G, RingHom.comp_apply, map_add, PowerSeries.map_C, PowerSeries.map_X]
  ring

variable {ψ}

/-- **Integrality of the Dwork logarithm.** Let `F` be admissible, let `ζ` be a root of the
cyclotomic polynomial `Φ_m` in a commutative ring `S`, and suppose that `m` and every natural number
prime to `p` are units of `S`. If a ring homomorphism `φ` expands `q` as `ζ + x` in the Laurent
series over an `S`-algebra `K`, then the expansion of the coefficient of `t ^ n` in the Dwork
logarithm `log F(t ^ p, q ^ p) - p log F(t, q)` is `p / x` times a power series over `S`. -/
theorem IsPlethysticAdmissible.exists_map_coeff_logOf_adamsExpand_sub_nsmul_logOf_eq {q : Rˣ}
    (hq : ∀ r : ℕ+, ψ r q = (q : R) ^ (r : ℕ)) {F : MvPowerSeries σ R}
    (hF : IsPlethysticAdmissible ψ q F) {p : ℕ+} (hp : ∀ r : ℕ, ¬(p : ℕ) ∣ r → IsUnit (r : S))
    {m : ℕ} (hm : IsUnit (m : S)) {ζ : S} (hζ : (Polynomial.cyclotomic m S).IsRoot ζ)
    {φ : R →+* K⸨X⸩}
    (hφ : φ q = ofPowerSeries ℤ K (PowerSeries.C (algebraMap S K ζ) + PowerSeries.X))
    (n : σ →₀ ℕ) : ∃ g : PowerSeries S,
      φ (coeff n (logOf (adamsExpand ψ p F) - (p : ℕ) • logOf F)) =
        single (-1) ((p : ℕ) : K) * ofPowerSeries ℤ K (PowerSeries.map (algebraMap S K) g) := by
  classical
  let s := n.degree.divisors.filter fun r ↦ ¬(p : ℕ) ∣ r
  have hs {r : ℕ} (hr : r ∈ s) : 0 < r ∧ ¬(p : ℕ) ∣ r :=
    ⟨Nat.pos_of_mem_divisors (mem_filter.1 hr).1, (mem_filter.1 hr).2⟩
  -- Each term `ψ_r (Log F) / r` is `x⁻¹` times a power series `C u_r⁻¹ g_r`, with `u_r = r`.
  choose! g hg using fun r : ℕ ↦ exists_X_mul_map_coeff_adamsExpand_plethysticLog_eq ψ hq hF hm hζ
    hφ (r := r.toPNat') (n := n)
  choose! u hu using fun r : ℕ ↦ fun hr : ¬(p : ℕ) ∣ r ↦ hp r hr
  refine ⟨-∑ r ∈ s, PowerSeries.C ((u r)⁻¹ : Sˣ).val * g r, ?_⟩
  -- It suffices to show that `x` times the coefficient is `p` times a power series.
  suffices h : ofPowerSeries ℤ K PowerSeries.X *
      φ (coeff n (logOf (adamsExpand ψ p F) - (p : ℕ) • logOf F)) = ((p : ℕ) : K⸨X⸩) *
        ofPowerSeries ℤ K (PowerSeries.map (algebraMap S K)
          (-∑ r ∈ s, PowerSeries.C ((u r)⁻¹ : Sˣ).val * g r)) by
    have hsingle : single (-1) (1 : K) * ofPowerSeries ℤ K PowerSeries.X = 1 := by
      simp [single_mul_single]
    have hp' : single (-1) ((p : ℕ) : K) = single (-1) 1 * ((p : ℕ) : K⸨X⸩) := by
      rw [← map_natCast (HahnSeries.C : K →+* K⸨X⸩), HahnSeries.C_apply, single_mul_single,
        add_zero, one_mul]
    rw [hp', mul_assoc, ← h, ← mul_assoc, hsingle, one_mul]
  rw [coeff_logOf_adamsExpand_sub_nsmul_logOf ψ hF.constantCoeff_eq_one, map_neg, map_nsmul,
    map_sum, nsmul_eq_mul, mul_neg, mul_left_comm, mul_sum, map_neg, map_sum, map_neg, map_sum,
    mul_neg]
  refine congrArg (fun x ↦ -(((p : ℕ) : K⸨X⸩) * x)) (sum_congr rfl fun r hr ↦ ?_)
  have hur : ((u r : Sˣ) : S) = r := hu r (hs hr).2
  -- The image of `C u_r⁻¹` is the inverse of `r`.
  have hinv : ofPowerSeries ℤ K (PowerSeries.C (algebraMap S K ((u r)⁻¹ : Sˣ))) * (r : K⸨X⸩) =
      1 := by
    rw [← map_natCast (ofPowerSeries ℤ K) r, ← map_mul, ← map_natCast (PowerSeries.C (R := K)) r,
      ← map_mul, ← map_natCast (algebraMap S K) r, ← hur, ← map_mul, Units.inv_mul, map_one,
      map_one, map_one]
  rw [TauCeti.map_inv_natCast_smul_eq_mul φ hinv, mul_left_comm,
    hg r (by rw [PNat.toPNat'_coe (hs hr).1, ← hur]; exact Units.isUnit _), map_mul, map_mul,
    PowerSeries.map_C]

/-- **Integrality of the Dwork logarithm**, for the whole series: under the hypotheses of
`MvPowerSeries.IsPlethysticAdmissible.exists_map_coeff_logOf_adamsExpand_sub_nsmul_logOf_eq`, the
expansion of `log F(t ^ p, q ^ p) - p log F(t, q)` at `q = ζ + x` lies in `(p / x) S⟦t, x⟧`. -/
theorem IsPlethysticAdmissible.exists_map_logOf_adamsExpand_sub_nsmul_logOf_eq {q : Rˣ}
    (hq : ∀ r : ℕ+, ψ r q = (q : R) ^ (r : ℕ)) {F : MvPowerSeries σ R}
    (hF : IsPlethysticAdmissible ψ q F) {p : ℕ+} (hp : ∀ r : ℕ, ¬(p : ℕ) ∣ r → IsUnit (r : S))
    {m : ℕ} (hm : IsUnit (m : S)) {ζ : S} (hζ : (Polynomial.cyclotomic m S).IsRoot ζ)
    {φ : R →+* K⸨X⸩}
    (hφ : φ q = ofPowerSeries ℤ K (PowerSeries.C (algebraMap S K ζ) + PowerSeries.X)) :
    ∃ G : MvPowerSeries σ (PowerSeries S),
      map φ (logOf (adamsExpand ψ p F) - (p : ℕ) • logOf F) =
        C (single (-1) ((p : ℕ) : K)) *
          map ((ofPowerSeries ℤ K).comp (PowerSeries.map (algebraMap S K))) G := by
  choose g hg using hF.exists_map_coeff_logOf_adamsExpand_sub_nsmul_logOf_eq hq hp hm hζ hφ
  obtain ⟨G, hG⟩ : ∃ G : MvPowerSeries σ (PowerSeries S), ∀ n, coeff n G = g n :=
    ⟨g, coeff_apply g⟩
  refine ⟨G, MvPowerSeries.ext fun n ↦ ?_⟩
  rw [coeff_map, hg, coeff_C_mul, coeff_map, hG, RingHom.comp_apply]

end RootOfUnity

end MvPowerSeries
