/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.RingTheory.MvPowerSeries.Inverse
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Expand
import TauCeti.RingTheory.MvPowerSeries.Order

/-!
# The Dieudonné–Dwork criterion in several variables

Let `A` be a subring of a commutative ring `K`, let `p` be a prime, and let `σ` be a ring
endomorphism of `K` that lifts the Frobenius of `A / p A`, in the sense that `σ(a) ≡ a ^ p`
modulo `p A` for `a ∈ A` (so `σ` maps `A` into itself). Call a power series *integral* if its
coefficients lie in `A`. For a power series `F` in any number of variables with constant
coefficient `1`, write `F^σ(X ^ p)` for the series obtained by applying `σ` to the coefficients of
`F` and raising every variable to the `p`-th power.

The **Dieudonné–Dwork criterion** says that, when `p` is a non-zero-divisor of `K`, `F` is integral
if and only if `F^σ(X ^ p) / F ^ p ≡ 1` modulo `p A⟦X⟧`, that is
`F^σ(X ^ p) = F ^ p (1 + p G)` for an integral `G`.

One direction is the congruence `F^σ(X ^ p) ≡ F ^ p` modulo `p` for integral `F`
(`MvPowerSeries.natCast_dvd_pow_sub_expand_map`), divided by the unit `F ^ p` of `A⟦X⟧`. For the
other, suppose the coefficients of `F` are integral below some total degree `D > 0`, and let `F'`
be the truncation of `F` below `D`. In degree `D`, the series `F^σ(X ^ p)` agrees with
`F'^σ(X ^ p)`, the series `F ^ p` agrees with `F' ^ p + p (F - F')`, and `p G F ^ p` is `p` times an
integral coefficient, because `G` has no constant term. Comparing with the congruence for `F'`
shows that `p` times the coefficients of `F` of degree `D` lie in `p A`.

This is the integrality criterion behind Dwork's lemma on the exponential,
`PowerSeries.coeff_subst_exp_mem_iff`. The same induction on the degree shows that, for `n`
invertible in `A`, `F` is integral as soon as `F ^ n` is: in degree `D`, `F ^ n` agrees with
`F' ^ n + n (F - F')`.

## Main results

* `MvPowerSeries.exists_expand_map_eq_pow_mul_of_coeff_mem`: an integral `F` with constant
  coefficient `1` has `F^σ(X ^ p) = F ^ p (1 + p G)` with `G` integral.
* `MvPowerSeries.coeff_mem_of_expand_map_eq_pow_mul`: the converse, when `p` is a non-zero-divisor.
* `MvPowerSeries.coeff_mem_iff_exists_expand_map_eq_pow_mul`: the Dieudonné–Dwork criterion.
* `MvPowerSeries.coeff_mem_of_coeff_pow_mem`: integral `n`-th roots, for `n` invertible in `A`.

## References

* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, 2nd ed., Chapter IV
  (Dwork's lemma, in one variable).
-/

public section

namespace MvPowerSeries

variable {τ K : Type*} [CommRing K] {A : Subring K} {p : ℕ} [hp : Fact p.Prime] {σ : K →+* K}

/-- **The Frobenius congruence over a subring.** If `σ` lifts the Frobenius of `A / p A` and `F`
is integral, then `F ^ p - F^σ(X ^ p) = p E` for an integral `E`. -/
private theorem exists_pow_sub_expand_map_eq (hσp : ∀ a ∈ A, ∃ b ∈ A, σ a - a ^ p = p * b)
    {F : MvPowerSeries τ K} (hF : ∀ d, coeff d F ∈ A) :
    ∃ E : MvPowerSeries τ A,
      (p : K) • map A.subtype E = F ^ p - expand p (NeZero.ne p) (map σ F) := by
  -- `σ` maps `A` into itself, as `σ a = a ^ p + p b`
  have hσ : Set.MapsTo σ A A := fun a ha ↦ by
    obtain ⟨b, hb, h⟩ := hσp a ha
    rw [← sub_add_cancel (σ a) (a ^ p), h]
    exact add_mem (mul_mem (natCast_mem A p) hb) (pow_mem ha p)
  set FA := F.toSubring A hF
  set σA := σ.restrict A A fun _ h ↦ hσ h
  have hσA (a : A) : (p : A) ∣ σA a - a ^ p := by
    obtain ⟨b, hb, hb'⟩ := hσp a a.property
    exact ⟨⟨b, hb⟩, Subtype.ext (by simpa [σA] using hb')⟩
  obtain ⟨E, hE⟩ := natCast_dvd_pow_sub_expand_map 1 (fun a ↦ by rw [pow_one]; exact hσA a) FA
  simp only [pow_one] at hE
  have hcomp : A.subtype.comp σA = σ.comp A.subtype :=
    RingHom.ext fun a ↦ σ.coe_restrict_apply A A (fun _ h ↦ hσ h) a
  have hexp : map A.subtype (expand p (NeZero.ne p) (map σA FA)) =
      expand p (NeZero.ne p) (map σ F) := by
    rw [map_expand, map_map, hcomp, ← map_map, map_toSubring]
  refine ⟨E, ?_⟩
  calc (p : K) • map A.subtype E = map A.subtype (FA ^ p - expand p (NeZero.ne p) (map σA FA)) := by
        rw [hE, map_mul, map_natCast, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    _ = F ^ p - expand p (NeZero.ne p) (map σ F) := by
        rw [map_sub, map_pow, map_toSubring, hexp]

/-- **The Dieudonné–Dwork criterion, the direct implication.** If `σ` lifts the Frobenius of
`A / p A` and `F` is integral with constant coefficient `1`, then
`F^σ(X ^ p) = F ^ p (1 + p G)` for an integral `G`. -/
theorem exists_expand_map_eq_pow_mul_of_coeff_mem
    (hσp : ∀ a ∈ A, ∃ b ∈ A, σ a - a ^ p = p * b) {F : MvPowerSeries τ K}
    (hF₀ : constantCoeff F = 1) (hF : ∀ d, coeff d F ∈ A) :
    ∃ G : MvPowerSeries τ K, (∀ d, coeff d G ∈ A) ∧
      expand p (NeZero.ne p) (map σ F) = F ^ p * (1 + (p : K) • G) := by
  obtain ⟨E, hE⟩ := exists_pow_sub_expand_map_eq hσp hF
  set FA := F.toSubring A hF
  -- `F ^ p` is a unit of `A⟦X⟧`, so `F^σ(X ^ p) = F ^ p - p E` is `F ^ p (1 - p E F ^ (-p))`
  have hunit : IsUnit (FA ^ p) := by
    refine isUnit_iff_constantCoeff.mpr ?_
    have h1 : constantCoeff FA = 1 := by
      have h := congrArg constantCoeff (map_toSubring F A hF)
      rw [constantCoeff_map, hF₀] at h
      exact A.subtype_injective (h.trans (map_one _).symm)
    rw [map_pow, h1, one_pow]
    exact isUnit_one
  obtain ⟨u, hu⟩ := hunit
  have hinv : F ^ p * map A.subtype ↑u⁻¹ = 1 := by
    rw [← map_toSubring F A hF, ← map_pow, ← map_mul, ← hu, Units.mul_inv, map_one]
  refine ⟨map A.subtype (-(E * ↑u⁻¹)), fun d ↦ by rw [coeff_map]; exact Subtype.mem _, ?_⟩
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul] at hE ⊢
  rw [map_neg, map_mul]
  linear_combination hE + ((p : MvPowerSeries τ K) * map A.subtype E) * hinv

/-- **Integrality by induction on the degree.** Let `F` have constant coefficient `1`. Suppose
that for every `D > 0` and every exponent `d` of total degree `D`, the coefficient of `F` at `d`
lies in `A` whenever `F = F' + R` with `F'` integral of constant coefficient `1`, the remainder `R`
of order at least `D` and agreeing with `F` at `d`. Then `F` is integral: take for `F'` the
truncation of `F` below `D`, integral by induction. -/
private theorem coeff_mem_of_forall_add {F : MvPowerSeries τ K} (hF₀ : constantCoeff F = 1)
    (step : ∀ (D : ℕ) (d : τ →₀ ℕ) (F' R : MvPowerSeries τ K), 0 < D → d.degree = D →
      F = F' + R → constantCoeff F' = 1 → (∀ e, coeff e F' ∈ A) → (D : ℕ∞) ≤ R.order →
        coeff d R = coeff d F → coeff d F ∈ A)
    (d : τ →₀ ℕ) : coeff d F ∈ A := by
  induction hD : d.degree using Nat.strong_induction_on generalizing d with
  | _ D ih =>
  rcases Nat.eq_zero_or_pos D with rfl | hD₀
  · rw [(Finsupp.degree_eq_zero_iff d).mp hD, coeff_zero_eq_constantCoeff_apply, hF₀]
    exact one_mem A
  -- the truncation `F'` of `F` below degree `D` is integral by induction
  set F' : MvPowerSeries τ K := fun e ↦ if e.degree < D then coeff e F else 0
  have hF'c (e : τ →₀ ℕ) : coeff e F' = if e.degree < D then coeff e F else 0 := by
    rw [coeff_apply]
  refine step D d F' (F - F') hD₀ hD (add_sub_cancel F' F).symm ?_ (fun e ↦ ?_) ?_ ?_
  · rw [← coeff_zero_eq_constantCoeff_apply, hF'c, ite_eq_left (by simpa using hD₀),
      coeff_zero_eq_constantCoeff_apply, hF₀]
  · rw [hF'c]
    split_ifs with he
    exacts [ih _ he e rfl, zero_mem A]
  · refine le_order fun e he ↦ ?_
    have he' : e.degree < D := by exact_mod_cast he
    simp [hF'c, he']
  · simp [hF'c, hD]

/-- **The Dieudonné–Dwork criterion, the converse implication.** Let `σ` lift the Frobenius of
`A / p A`, let `p` be a non-zero-divisor of `K`, and let `F` have constant coefficient `1`. If
`F^σ(X ^ p) = F ^ p (1 + p G)` for an integral `G`, then `F` is integral. -/
theorem coeff_mem_of_expand_map_eq_pow_mul
    (hσp : ∀ a ∈ A, ∃ b ∈ A, σ a - a ^ p = p * b) (hpK : IsLeftRegular (p : K))
    {F G : MvPowerSeries τ K} (hF₀ : constantCoeff F = 1) (hG : ∀ d, coeff d G ∈ A)
    (h : expand p (NeZero.ne p) (map σ F) = F ^ p * (1 + (p : K) • G)) (d : τ →₀ ℕ) :
    coeff d F ∈ A := by
  have hp1 : 1 < p := hp.out.one_lt
  -- `G` has no constant term: compare constant coefficients and cancel `p`
  have hG₀ : constantCoeff G = 0 := by
    have h0 := congrArg constantCoeff h
    simp only [constantCoeff_expand, constantCoeff_map, hF₀, map_one, map_mul, map_pow, one_pow,
      map_add, constantCoeff_smul, smul_eq_mul, one_mul, left_eq_add] at h0
    exact hpK (show (p : K) * constantCoeff G = p * 0 by rw [h0, mul_zero])
  refine coeff_mem_of_forall_add hF₀ (fun D d F' R hD₀ hD hFR hF'₀ hF'A hR hRd ↦ ?_) d
  -- degree `D` of `F^σ(X ^ p)` only sees `F'`, since `R^σ(X ^ p)` has order at least `p D`
  have hlhs : coeff d (expand p (NeZero.ne p) (map σ F)) =
      coeff d (expand p (NeZero.ne p) (map σ F')) := by
    have hRσ : (D : ℕ∞) ≤ (map σ R).order := le_order fun e he ↦ by
      rw [coeff_map, coeff_of_lt_order (he.trans_le hR), map_zero]
    have hlt : ((d.degree : ℕ) : ℕ∞) < (expand p (NeZero.ne p) (map σ R)).order := by
      rw [order_expand]
      refine lt_of_lt_of_le ?_ (nsmul_le_nsmul_right hRσ p)
      rw [hD, nsmul_eq_mul]
      exact_mod_cast (by nlinarith : D < p * D)
    rw [hFR, map_add, map_add, map_add, coeff_of_lt_order hlt, add_zero]
  -- degree `D` of `F ^ p` is that of `F' ^ p + p R`
  have hpow : coeff d (F ^ p) = coeff d (F' ^ p) + p * coeff d F := by
    conv_lhs => rw [hFR]
    rw [coeff_add_pow_eq_of_le_order hF'₀ hD₀.ne' hR p hD.le, hRd]
  -- degree `D` of `G F ^ p` is that of `G F' ^ p`, which is integral
  have hGF : coeff d (G * F ^ p) = coeff d (G * F' ^ p) := by
    obtain ⟨S, hS⟩ := sub_dvd_pow_sub_pow F F' p
    have hRS : (D : ℕ∞) ≤ (R * S).order := by
      rw [show R = F - F' by rw [hFR, add_sub_cancel_left]] at hR ⊢
      exact le_trans (le_trans hR le_self_add) le_order_mul
    have h0 : coeff d (R * S * G) = 0 := by
      rw [coeff_mul_eq_coeff_mul_constantCoeff_of_le_order hRS _ hD.le, hG₀, mul_zero]
    rw [show G * F ^ p = G * F' ^ p + R * S * G by
      rw [show R = F - F' by rw [hFR, add_sub_cancel_left], ← hS]; ring, map_add, h0, add_zero]
  -- compare with the Frobenius congruence `F' ^ p - F'^σ(X ^ p) = p E` for `F'`
  obtain ⟨E, hE⟩ := exists_pow_sub_expand_map_eq hσp hF'A
  have hEd := congrArg (coeff d) hE
  rw [coeff_smul, coeff_map, map_sub] at hEd
  have hd := congrArg (coeff d) h
  rw [hlhs, show F ^ p * (1 + (p : K) • G) = F ^ p + (p : K) • (G * F ^ p) by
    rw [mul_add, mul_one, mul_smul_comm, mul_comm], map_add, coeff_smul, hpow, hGF] at hd
  have hkey : (p : K) * coeff d F =
      p * (-(A.subtype (coeff d E)) - coeff d (G * F' ^ p)) := by
    linear_combination hEd - hd
  rw [hpK hkey]
  exact sub_mem (neg_mem (Subtype.mem _)) (coeff_mul_mem hG (coeff_pow_mem hF'A p) d)

/-- **The Dieudonné–Dwork criterion.** Let `σ` lift the Frobenius of `A / p A` and let `p` be a
non-zero-divisor of `K`. A power series `F` with constant coefficient `1` is integral if and only
if `F^σ(X ^ p) = F ^ p (1 + p G)` for an integral `G`, that is, if and only if
`F^σ(X ^ p) / F ^ p ≡ 1` modulo `p A⟦X⟧`. -/
theorem coeff_mem_iff_exists_expand_map_eq_pow_mul
    (hσp : ∀ a ∈ A, ∃ b ∈ A, σ a - a ^ p = p * b) (hpK : IsLeftRegular (p : K))
    {F : MvPowerSeries τ K} (hF₀ : constantCoeff F = 1) :
    (∀ d, coeff d F ∈ A) ↔ ∃ G : MvPowerSeries τ K, (∀ d, coeff d G ∈ A) ∧
      expand p (NeZero.ne p) (map σ F) = F ^ p * (1 + (p : K) • G) :=
  ⟨exists_expand_map_eq_pow_mul_of_coeff_mem hσp hF₀,
    fun ⟨_, hG, h⟩ ↦ coeff_mem_of_expand_map_eq_pow_mul hσp hpK hF₀ hG h⟩

/-- **Integral roots.** Let `n` be invertible in `A` and let `F` have constant coefficient `1`. If
`F ^ n` is integral, then so is `F`: in each degree, `F ^ n` and `n F` differ by an integral
coefficient, computed from the lower coefficients of `F`. -/
theorem coeff_mem_of_coeff_pow_mem {n : ℕ} (hn : ∃ u ∈ A, u * n = 1) {F : MvPowerSeries τ K}
    (hF₀ : constantCoeff F = 1) (hF : ∀ d, coeff d (F ^ n) ∈ A) (d : τ →₀ ℕ) :
    coeff d F ∈ A := by
  obtain ⟨u, hu, hun⟩ := hn
  refine coeff_mem_of_forall_add hF₀ (fun D d F' R hD₀ hD hFR hF'₀ hF'A hR hRd ↦ ?_) d
  -- degree `D` of `F ^ n` is that of `F' ^ n + n R`
  have hpow := coeff_add_pow_eq_of_le_order hF'₀ hD₀.ne' hR n hD.le
  rw [← hFR, hRd] at hpow
  rw [show coeff d F = u * (coeff d (F ^ n) - coeff d (F' ^ n)) by
    linear_combination (-(coeff d F)) * hun - u * hpow]
  exact mul_mem hu (sub_mem (hF d) (coeff_pow_mem hF'A n d))

end MvPowerSeries
