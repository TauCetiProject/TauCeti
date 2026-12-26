/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Trunc
public import TauCeti.RingTheory.DeltaRing.QDividedPower.Denominators
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Module.Rat
import TauCeti.RingTheory.DeltaRing.PowerSeries
import TauCeti.RingTheory.DeltaRing.Subring
import TauCeti.RingTheory.Polynomial.QInteger
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.QInteger

/-!
# Denominators of iterated `q`-divided powers

Let `D` be a `δ`-ring for a prime `p`, and `K` a `D`-algebra which is also a `ℚ`-algebra, such as
`D ⊗ ℚ`. Extend the `δ`-structure to `K⟦X⟧` by `δ q = 0`, where `q = 1 + X`. This file bounds the
denominators of the iterates of the `q`-divided power operation `γ_q f = φ f / [p]_q - δ f`
(`TauCeti.QCrys.gamma`) on power series, starting from elements of an ideal `J` of `D` which is
closed under `x ↦ x ^ p / p`, for example an ideal with divided powers. It is the opposite of the
estimate in `TauCeti.RingTheory.DeltaRing.QDividedPower.Denominators`, which expresses ordinary
divided powers through `q`-divided ones.

With `e_i = 2 (1 + p + ⋯ + p ^ (i - 1))` (`TauCeti.QCrys.denominatorExponent`), let `B ⊆ K⟦X⟧` be
the set of power series in which the coefficients of `1, X, …, X ^ (p - 2)` come from `D`, and that
of `X ^ (p - 2 + i)` lies in `p ^ (-e_i) D` for `i ≥ 1`
(`TauCeti.QCrys.denominatorSeriesSubalgebra`). As `e_i + e_j ≤ e_{i + j}`, this is a `D`-subalgebra,
and it is closed for the `X`-adic topology. The inequality `p e_i + 1 ≤ e_{i + 1}` gives more: if
`t ∈ B` has no constant term, then `t ^ p / p ∈ B` and `φ t / p ∈ B`. Hence `B` is stable under `δ`.
Moreover `[p]_q / p` is a unit of `B`, because `[p]_q = p (1 + X c) + X ^ (p - 1)` with `c ∈ D⟦X⟧`.
So `γ_q f ∈ B` for every `f ∈ B` with constant coefficient `a` such that `a ^ p / p ∈ D`, and the
constant coefficient of `γ_q f` is `a ^ p / p`. It follows that for `x ∈ J` every iterate
`γ_q ^ n x` has an expansion

`y₀ + ∑_{i ≥ 1} p ^ (-e_i) X ^ (p - 2 + i) y_i`,

where `y_i ∈ D` and `y₀` is a polynomial over `D` of degree less than `p - 1` with constant
coefficient in `J` (`TauCeti.QCrys.exists_iterate_gamma_eq_add`).

For odd `p` the polynomial `y₀` is not constant in general: the coefficient of `X` in `γ_q x` is
`-((p - 1) / 2) φ x / p` (`TauCeti.QCrys.coeff_one_gamma_algebraMap`). For `p = 3`, `D = ℤ` and
`x = 3`, for instance, `γ_q x = 3 / [3]_q + 8 = 9 - X + ⋯`.

## Main definitions

* `TauCeti.QCrys.denominatorSeriesSubalgebra`: the subalgebra `B` of `K⟦X⟧`.

## Main results

* `TauCeti.QCrys.exists_eq_add_X_pow_mul_of_mem_denominatorSeriesSubalgebra`: the expansion of an
  element of `B`.
* `TauCeti.QCrys.exists_natCast_pow_mul_eq_add_of_mem_denominatorSeriesSubalgebra`: modulo `X ^ n`,
  the power `p ^ e_{n + 1 - p}` clears all denominators in `B`.
* `TauCeti.QCrys.frobenius_mem_denominatorSeriesSubalgebra`,
  `TauCeti.QCrys.delta_mem_denominatorSeriesSubalgebra`,
  `TauCeti.QCrys.gamma_mem_denominatorSeriesSubalgebra`: stability of `B` under `φ`, `δ` and `γ_q`.
* `TauCeti.QCrys.qInteger_mul_gamma_add_delta`: `[p]_q (γ_q f + δ f) = φ f` for every `f ∈ K⟦X⟧`.
* `TauCeti.QCrys.iterate_gamma_mem_denominatorSeriesSubalgebra`,
  `TauCeti.QCrys.exists_iterate_gamma_eq_add`: the iterates of `γ_q` and their expansion.

The operations are studied for any `δ`-structure on `K⟦X⟧` with `δ q = 0` for which `D → K⟦X⟧` is a
`δ`-map. If `K` is a `δ`-ring over `D`, then `TauCeti.DeltaRing.powerSeriesOneAddX` is one, by
`TauCeti.DeltaRing.isDeltaMap_algebraMap_powerSeriesOneAddX`.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Appendix A, Remark A.7,
  which sketches the expansion for the `p`-completed divided power envelope `D`. There `y₀` is said
  to be an element of `D` with divided powers; the example above shows that terms in
  `X, …, X ^ (p - 2)` have to be allowed.
* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Section 16, for the operation `γ_q`.
-/

public section

open Finset PowerSeries

namespace TauCeti.QCrys

open DeltaRing

/-! ### The exponents along a power series -/

section Exponent

variable {p : ℕ}

/-- The exponents `e_{n + 2 - p}` are superadditive in `n`. -/
private theorem exponent_add_le (hp : 2 ≤ p) (i j : ℕ) :
    denominatorExponent p (i + 2 - p) + denominatorExponent p (j + 2 - p) ≤
      denominatorExponent p (i + j + 2 - p) :=
  (denominatorExponent_add_denominatorExponent_le (by omega) _ _).trans
    (denominatorExponent_mono p (by omega))

/-- One more factor `X` in degree at least `p - 1` pays for a `p`-fold denominator and one
more `p`. -/
private theorem mul_exponent_add_one_le {m n : ℕ} (hp : 2 ≤ p) (h : m + p ≤ n + 1) :
    p * denominatorExponent p (m + 2 - p) + 1 ≤ denominatorExponent p (n + 2 - p) := by
  have := denominatorExponent_succ p (m + 2 - p)
  have := denominatorExponent_mono p (show m + 2 - p + 1 ≤ n + 2 - p by omega)
  omega

end Exponent

/-! ### The subalgebra of power series with bounded denominators -/

section Subalgebra

variable (p : ℕ) [hp : Fact p.Prime] (D K : Type*) [CommRing D] [CommRing K] [Algebra D K]

variable {D K} in
omit hp in
/-- If `p ^ a z ∈ D`, then `p ^ b z ∈ D` for `b ≥ a`. -/
private theorem pow_mul_mem_range {a b : ℕ} (hab : a ≤ b) {z : K}
    (hz : (p : K) ^ a * z ∈ (algebraMap D K).range) : (p : K) ^ b * z ∈ (algebraMap D K).range := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hab
  rw [pow_add, mul_assoc]
  exact mul_mem (pow_mem (natCast_mem _ p) k) hz

/-- The `D`-subalgebra `B` of `K⟦X⟧` of the power series whose coefficient of `X ^ n` lies in `D`
for `n ≤ p - 2`, and in `p ^ (-e_i) D` for `n = p - 2 + i` with `i ≥ 1`, where
`e_i = 2 (1 + p + ⋯ + p ^ (i - 1))` is `TauCeti.QCrys.denominatorExponent p i`. Here `D` stands for
its image in `K`. As `e_0 = 0`, both cases say that `p ^ e_i` times the coefficient lies in `D`, for
the truncated difference `i = n + 2 - p`. -/
def denominatorSeriesSubalgebra : Subalgebra D K⟦X⟧ where
  carrier := {f | ∀ n, (p : K) ^ denominatorExponent p (n + 2 - p) * coeff n f ∈
    (algebraMap D K).range}
  mul_mem' {f g} hf hg n := by
    rw [coeff_mul, mul_sum]
    refine sum_mem fun x hx ↦ ?_
    have hle := exponent_add_le hp.out.two_le x.1 x.2
    rw [mem_antidiagonal.1 hx] at hle
    refine pow_mul_mem_range p hle ?_
    rw [pow_add, mul_mul_mul_comm]
    exact mul_mem (hf _) (hg _)
  add_mem' {f g} hf hg n := by
    rw [map_add, mul_add]
    exact add_mem (hf n) (hg n)
  algebraMap_mem' d n := by
    rw [PowerSeries.algebraMap_apply, coeff_C]
    split_ifs
    · exact mul_mem (pow_mem (natCast_mem _ p) _) ⟨d, rfl⟩
    · simp

variable {p D K}

/-- A power series lies in `B` if and only if, for every `n`, its coefficient of `X ^ n` becomes an
element of `D` after multiplication by `p ^ e_{n + 2 - p}`. -/
theorem mem_denominatorSeriesSubalgebra_iff {f : K⟦X⟧} : f ∈ denominatorSeriesSubalgebra p D K ↔
    ∀ n, (p : K) ^ denominatorExponent p (n + 2 - p) * coeff n f ∈ (algebraMap D K).range :=
  Iff.rfl

/-- The coefficients of `1, X, …, X ^ (p - 2)` of an element of `B` lie in `D`. -/
theorem coeff_mem_range_of_mem_denominatorSeriesSubalgebra {f : K⟦X⟧}
    (hf : f ∈ denominatorSeriesSubalgebra p D K) {n : ℕ} (hn : n + 2 ≤ p) :
    coeff n f ∈ (algebraMap D K).range := by
  simpa [Nat.sub_eq_zero_of_le hn] using mem_denominatorSeriesSubalgebra_iff.1 hf n

/-- The constant coefficient of an element of `B` lies in `D`. -/
theorem constantCoeff_mem_range_of_mem_denominatorSeriesSubalgebra {f : K⟦X⟧}
    (hf : f ∈ denominatorSeriesSubalgebra p D K) : constantCoeff f ∈ (algebraMap D K).range := by
  simpa using coeff_mem_range_of_mem_denominatorSeriesSubalgebra hf (n := 0)
    (by simpa using hp.out.two_le)

/-- A monomial `z X ^ n` lies in `B` if and only if `p ^ e_{n + 2 - p} z ∈ D`. -/
@[simp]
theorem monomial_mem_denominatorSeriesSubalgebra_iff {n : ℕ} {z : K} :
    monomial n z ∈ denominatorSeriesSubalgebra p D K ↔
      (p : K) ^ denominatorExponent p (n + 2 - p) * z ∈ (algebraMap D K).range := by
  refine ⟨fun h ↦ by simpa using mem_denominatorSeriesSubalgebra_iff.1 h n, fun h ↦ mem_denominatorSeriesSubalgebra_iff.2 fun m ↦ ?_⟩
  rw [coeff_monomial]
  split_ifs with hm
  · exact hm ▸ h
  · simp

/-- Power series over `D` lie in `B`. -/
theorem map_algebraMap_mem_denominatorSeriesSubalgebra (g : D⟦X⟧) :
    PowerSeries.map (algebraMap D K) g ∈ denominatorSeriesSubalgebra p D K := by
  refine mem_denominatorSeriesSubalgebra_iff.2 fun n ↦ ?_
  rw [coeff_map]
  exact mul_mem (pow_mem (natCast_mem _ p) _) ⟨_, rfl⟩

/-- The variable lies in `B`. -/
theorem X_mem_denominatorSeriesSubalgebra : (X : K⟦X⟧) ∈ denominatorSeriesSubalgebra p D K := by
  simpa using map_algebraMap_mem_denominatorSeriesSubalgebra (p := p) (K := K) (X : D⟦X⟧)

/-- The `q`-integer `[p]_q` at `q = 1 + X` lies in `B`. -/
theorem qInteger_mem_denominatorSeriesSubalgebra :
    qInteger (1 + X : K⟦X⟧) p ∈ denominatorSeriesSubalgebra p D K := by
  rw [qInteger_eq_sum]
  exact sum_mem fun i _ ↦ pow_mem (add_mem (one_mem _) X_mem_denominatorSeriesSubalgebra) i

/-- The ring `B` is closed for the `X`-adic topology: a power series lies in `B` if for every `n` it
is congruent modulo `X ^ n` to an element of `B`. -/
theorem mem_denominatorSeriesSubalgebra_of_forall_exists {f : K⟦X⟧}
    (h : ∀ n, ∃ g ∈ denominatorSeriesSubalgebra p D K, X ^ n ∣ f - g) :
    f ∈ denominatorSeriesSubalgebra p D K := by
  refine mem_denominatorSeriesSubalgebra_iff.2 fun n ↦ ?_
  obtain ⟨g, hg, hfg⟩ := h (n + 1)
  have := X_pow_dvd_iff.1 hfg n n.lt_succ_self
  rw [map_sub, sub_eq_zero] at this
  exact this ▸ mem_denominatorSeriesSubalgebra_iff.1 hg n

/-- An additive endomorphism `ψ` of `K⟦X⟧` preserving the ideals `(X ^ n)` maps `f` into `B` if it
maps every monomial of `f` into `B`. -/
theorem apply_mem_denominatorSeriesSubalgebra {ψ : K⟦X⟧ →+ K⟦X⟧}
    (hψ : ∀ n f, X ^ n ∣ f → X ^ n ∣ ψ f) {f : K⟦X⟧}
    (hf : ∀ n, ψ (monomial n (coeff n f)) ∈ denominatorSeriesSubalgebra p D K) :
    ψ f ∈ denominatorSeriesSubalgebra p D K := by
  refine mem_denominatorSeriesSubalgebra_of_forall_exists fun n ↦
    ⟨∑ i ∈ range n, ψ (monomial i (coeff i f)), sum_mem fun i _ ↦ hf i, ?_⟩
  rw [← map_sum, ← map_sub]
  refine hψ n _ (X_pow_dvd_iff.2 fun m hm ↦ ?_)
  simp [map_sum, coeff_monomial, hm]

/-- The ring `B` is closed under inverses in `K⟦X⟧` of series whose constant coefficient has an
inverse in `D`. -/
theorem mem_denominatorSeriesSubalgebra_of_mul_eq_one {f g : K⟦X⟧}
    (hf : f ∈ denominatorSeriesSubalgebra p D K) {v : D}
    (hv : algebraMap D K v * constantCoeff f = 1) (h : f * g = 1) :
    g ∈ denominatorSeriesSubalgebra p D K := by
  -- With `t = 1 - v f`, which has no constant term, `g` is the geometric series `(∑ tⁱ) v`.
  set c := algebraMap D K⟦X⟧ v
  have hc : c ∈ denominatorSeriesSubalgebra p D K := algebraMap_mem _ v
  have hX : X ∣ 1 - c * f := X_dvd_iff.2 (by simp [c, PowerSeries.algebraMap_apply, hv])
  refine mem_denominatorSeriesSubalgebra_of_forall_exists fun n ↦
    ⟨(∑ i ∈ range n, (1 - c * f) ^ i) * c,
    mul_mem (sum_mem fun i _ ↦ pow_mem (sub_mem (one_mem _) (mul_mem hc hf)) i) hc, ?_⟩
  have : g - (∑ i ∈ range n, (1 - c * f) ^ i) * c = (1 - c * f) ^ n * g := by
    linear_combination (∑ i ∈ range n, (1 - c * f) ^ i) * c * h -
      g * geom_sum_mul_neg (1 - c * f) n
  exact this ▸ (pow_dvd_pow_of_dvd hX n).mul_right g

/-- For `t ∈ B` without constant term, the coefficient of `X ^ n` in `t ^ (k + 1)` is a sum of
products of `k + 1` coefficients of `t` of degree at most `n - k`. -/
private theorem pow_mul_coeff_pow_mem_range {t : K⟦X⟧} (ht : t ∈ denominatorSeriesSubalgebra p D K)
    (h0 : constantCoeff t = 0) (k n : ℕ) :
    (p : K) ^ ((k + 1) * denominatorExponent p (n - k + 2 - p)) * coeff n (t ^ (k + 1)) ∈
      (algebraMap D K).range := by
  induction k generalizing n with
  | zero => simpa using mem_denominatorSeriesSubalgebra_iff.1 ht n
  | succ k ih =>
    rw [pow_succ, coeff_mul, mul_sum]
    refine sum_mem fun x hx ↦ ?_
    have hx := mem_antidiagonal.1 hx
    rcases Nat.eq_zero_or_pos x.2 with h2 | h2
    · simp [h2, h0]
    rcases lt_or_ge x.1 (k + 1) with h1 | h1
    · simp [coeff_pow_eq_zero_of_lt h0 h1]
    refine pow_mul_mem_range p (a := (k + 1) * denominatorExponent p (x.1 - k + 2 - p) +
      denominatorExponent p (x.2 + 2 - p)) ?_ ?_
    · rw [add_one_mul (k + 1)]
      exact add_le_add (Nat.mul_le_mul_left _ (denominatorExponent_mono p (by omega)))
        (denominatorExponent_mono p (by omega))
    · rw [pow_add, mul_mul_mul_comm]
      exact mul_mem (ih _) (mem_denominatorSeriesSubalgebra_iff.1 ht _)

variable [Algebra ℚ K]

/-- If `t ∈ B` has no constant term, then `t ^ p / p ∈ B`. -/
private theorem inv_smul_pow_mem_of_constantCoeff_eq_zero {t : K⟦X⟧}
    (ht : t ∈ denominatorSeriesSubalgebra p D K) (h0 : constantCoeff t = 0) :
    (p : ℚ)⁻¹ • t ^ p ∈ denominatorSeriesSubalgebra p D K := by
  refine mem_denominatorSeriesSubalgebra_iff.2 fun n ↦ ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hp.out.one_le
  rw [map_rat_smul]
  rcases lt_or_ge n p with hn | hn
  · simp [coeff_pow_eq_zero_of_lt h0 hn]
  refine pow_mul_mem_range p (mul_exponent_add_one_le (m := n - k) hp.out.two_le (by omega)) ?_
  rw [pow_succ, mul_assoc, mul_smul_comm, inv_natCast_smul_natCast_mul hp.out.ne_zero]
  simpa only [← hk] using pow_mul_coeff_pow_mem_range ht h0 k n

/-- If `f ∈ B` has constant coefficient `a` with `a ^ p / p ∈ D`, then `f ^ p / p ∈ B`. -/
theorem inv_smul_pow_mem_denominatorSeriesSubalgebra {f : K⟦X⟧}
    (hf : f ∈ denominatorSeriesSubalgebra p D K)
    (h0 : (p : ℚ)⁻¹ • constantCoeff f ^ p ∈ (algebraMap D K).range) :
    (p : ℚ)⁻¹ • f ^ p ∈ denominatorSeriesSubalgebra p D K := by
  obtain ⟨a, ha⟩ := constantCoeff_mem_range_of_mem_denominatorSeriesSubalgebra hf
  have hC : C (constantCoeff f) ∈ denominatorSeriesSubalgebra p D K := by
    rw [← ha, ← PowerSeries.algebraMap_apply]
    exact algebraMap_mem _ a
  have ht := inv_smul_pow_mem_of_constantCoeff_eq_zero (sub_mem hf hC) (by simp)
  have hc : (p : ℚ)⁻¹ • C (constantCoeff f) ^ p ∈ denominatorSeriesSubalgebra p D K := by
    obtain ⟨b, hb⟩ := h0
    rw [← map_pow, ← map_rat_smul, ← hb, ← PowerSeries.algebraMap_apply]
    exact algebraMap_mem _ b
  have key : (p : ℚ)⁻¹ • f ^ p = (p : ℚ)⁻¹ • C (constantCoeff f) ^ p +
      (p : ℚ)⁻¹ • (f - C (constantCoeff f)) ^ p -
        addCorrection p (C (constantCoeff f)) (f - C (constantCoeff f)) := by
    rw [← inv_natCast_smul_natCast_mul hp.out.ne_zero (addCorrection p _ _),
      natCast_mul_addCorrection, add_sub_cancel]
    module
  exact key ▸ sub_mem (add_mem hc ht) (addCorrection_mem hC (sub_mem hf hC))

/-- The quotient `[p]_q / p` at `q = 1 + X` lies in `B`. -/
theorem inv_smul_qInteger_mem_denominatorSeriesSubalgebra :
    (p : ℚ)⁻¹ • qInteger (1 + X : K⟦X⟧) p ∈ denominatorSeriesSubalgebra p D K := by
  obtain ⟨c, hc⟩ := TauCeti.exists_qInteger_eq_natCast_mul_add_sub_one_pow p (1 + X : D⟦X⟧)
  have h := congrArg (PowerSeries.map (algebraMap D K)) hc
  simp only [map_qInteger, map_add, map_one, map_X, map_mul, map_natCast, map_pow,
    add_sub_cancel_left] at h
  rw [h, smul_add, inv_natCast_smul_natCast_mul hp.out.ne_zero]
  refine add_mem (add_mem (one_mem _) (mul_mem X_mem_denominatorSeriesSubalgebra
    (map_algebraMap_mem_denominatorSeriesSubalgebra c))) ?_
  rw [X_pow_eq, ← map_rat_smul, monomial_mem_denominatorSeriesSubalgebra_iff]
  refine ⟨p, ?_⟩
  have : p - 1 + 2 - p = 0 + 1 := by have := hp.out.two_le; omega
  rw [this, denominatorExponent_succ, denominatorExponent_zero, mul_zero, zero_add,
    pow_succ, mul_assoc, mul_smul_comm, inv_natCast_smul_natCast_mul hp.out.ne_zero]
  simp

/-- The quotient `[p]_q / p` at `q = 1 + X` has an inverse in `B`. -/
theorem exists_mem_denominatorSeriesSubalgebra_inv_smul_qInteger_mul_eq_one :
    ∃ w ∈ denominatorSeriesSubalgebra p D K, (p : ℚ)⁻¹ • qInteger (1 + X : K⟦X⟧) p * w = 1 := by
  have h1 : constantCoeff ((p : ℚ)⁻¹ • qInteger (1 + X : K⟦X⟧) p) = 1 := by
    rw [map_rat_smul, constantCoeff_qInteger_one_add_X, ← mul_one (p : K),
      inv_natCast_smul_natCast_mul hp.out.ne_zero]
  obtain ⟨w, hw⟩ := (isUnit_iff_constantCoeff.2 (h1 ▸ isUnit_one)).exists_right_inv
  exact ⟨w, mem_denominatorSeriesSubalgebra_of_mul_eq_one
    inv_smul_qInteger_mem_denominatorSeriesSubalgebra (v := 1)
    (by rw [map_one, one_mul, h1]) hw, hw⟩

end Subalgebra

/-! ### Expansions -/

section Expansion

variable {p : ℕ} [hp : Fact p.Prime] {D K : Type*} [CommRing D] [CommRing K] [Algebra D K]
  [Algebra ℚ K]

/-- **The expansion of an element of `B`.** Every `f ∈ B` is of the form
`y₀ + ∑_{i ≥ 1} p ^ (-e_i) X ^ (p - 2 + i) y_i` with `y_i ∈ D` and `y₀` a polynomial over `D` of
degree less than `p - 1`. The constant coefficient of `y₀` can be any given lift to `D` of that
of `f`. In the statement the sum is indexed from `0`. -/
theorem exists_eq_add_X_pow_mul_of_mem_denominatorSeriesSubalgebra {f : K⟦X⟧}
    (hf : f ∈ denominatorSeriesSubalgebra p D K) {a : D} (ha : algebraMap D K a = constantCoeff f) :
    ∃ y₀ : Polynomial D, y₀.natDegree < p - 1 ∧ y₀.coeff 0 = a ∧ ∃ y : ℕ → D,
      f = ((y₀.map (algebraMap D K) : Polynomial K) : K⟦X⟧) + X ^ (p - 1) *
        mk fun i ↦ ((p : ℚ) ^ denominatorExponent p (i + 1))⁻¹ • algebraMap D K (y i) := by
  have hp2 := hp.out.two_le
  choose d hd using mem_denominatorSeriesSubalgebra_iff.1 hf
  have hd0 (n : ℕ) (hn : n + 2 ≤ p) : algebraMap D K (d n) = coeff n f := by
    simpa [Nat.sub_eq_zero_of_le hn] using hd n
  refine ⟨trunc (p - 1) (mk fun n ↦ if n = 0 then a else d n), ?_, ?_, fun i ↦ d (i + (p - 1)), ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k, p - 1 = k + 1 := ⟨p - 2, by omega⟩
    exact hk ▸ natDegree_trunc_lt _ k
  · simp [coeff_trunc, show 0 < p - 1 by omega]
  · have htrunc : (trunc (p - 1) (mk fun n ↦ if n = 0 then a else d n)).map (algebraMap D K) =
        trunc (p - 1) f := by
      ext n
      rw [Polynomial.coeff_map, coeff_trunc, coeff_trunc, coeff_mk]
      split_ifs with hn h0
      · simp [h0, ha]
      · exact hd0 n (by omega)
      · exact map_zero _
    have hshift (i : ℕ) : ((p : ℚ) ^ denominatorExponent p (i + 1))⁻¹ •
        algebraMap D K (d (i + (p - 1))) = coeff (i + (p - 1)) f := by
      rw [inv_smul_eq_iff₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)), hd,
        show i + (p - 1) + 2 - p = i + 1 by omega, Algebra.smul_def]
      simp
    simp only [htrunc, hshift]
    rw [add_comm]
    exact eq_X_pow_mul_shift_add_trunc (p - 1) f

omit [Algebra ℚ K] in
/-- **Bounded denominators modulo `X ^ n`.** For `f ∈ B`, the multiple `p ^ e_{n + 1 - p} f` is
congruent modulo `X ^ n` to a power series over `D`. In particular `f` is congruent to one if
`n < p`. -/
theorem exists_natCast_pow_mul_eq_add_of_mem_denominatorSeriesSubalgebra {f : K⟦X⟧}
    (hf : f ∈ denominatorSeriesSubalgebra p D K) (n : ℕ) : ∃ (g : D⟦X⟧) (b : K⟦X⟧),
      (p : K⟦X⟧) ^ denominatorExponent p (n + 1 - p) * f =
        PowerSeries.map (algebraMap D K) g + X ^ n * b := by
  have h (i : ℕ) : ∃ d : D, i < n → algebraMap D K d =
      (p : K) ^ denominatorExponent p (n + 1 - p) * coeff i f := by
    by_cases hi : i < n
    · obtain ⟨d, hd⟩ := pow_mul_mem_range p (denominatorExponent_mono p
        (show i + 2 - p ≤ n + 1 - p by omega)) (mem_denominatorSeriesSubalgebra_iff.1 hf i)
      exact ⟨d, fun _ ↦ hd⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose d hd using h
  obtain ⟨b, hb⟩ : X ^ n ∣ (p : K⟦X⟧) ^ denominatorExponent p (n + 1 - p) * f -
      PowerSeries.map (algebraMap D K) (mk d) := X_pow_dvd_iff.2 fun i hi ↦ by
    rw [map_sub, coeff_map, coeff_mk, hd i hi, ← map_natCast (C (R := K)), ← map_pow, coeff_C_mul,
      sub_self]
  exact ⟨mk d, b, by rw [← hb]; ring⟩

end Expansion

/-! ### The operations `φ`, `δ` and `γ` -/

section Delta

variable {p : ℕ} [hp : Fact p.Prime] {D K : Type*} [CommRing D] [DeltaRing p D] [CommRing K]
  [Algebra D K] [Algebra ℚ K] [DeltaRing p K⟦X⟧]

variable (hE : IsDeltaMap p (algebraMap D K⟦X⟧)) (hq : delta p (1 + X : K⟦X⟧) = 0)

include hE in
omit [Algebra ℚ K] in
/-- If `z X ^ n ∈ B`, then `φ (z) X ^ n ∈ B`: a power of `p` that carries `z` into `D` also carries
`φ (z)` into `D`. -/
private theorem frobenius_C_mul_X_pow_mem {n : ℕ} {z : K}
    (hz : monomial n z ∈ denominatorSeriesSubalgebra p D K) :
    frobenius p K⟦X⟧ (C z) * X ^ n ∈ denominatorSeriesSubalgebra p D K := by
  obtain ⟨d, hd⟩ := monomial_mem_denominatorSeriesSubalgebra_iff.1 hz
  have h : C (algebraMap D K (frobenius p D d)) =
      C ((p : K) ^ denominatorExponent p (n + 2 - p)) * frobenius p K⟦X⟧ (C z) := by
    have h := hE.map_frobenius d
    rw [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply, hd, map_mul, map_mul] at h
    simpa using h
  refine mem_denominatorSeriesSubalgebra_iff.2 fun m ↦ ?_
  rw [coeff_mul_X_pow']
  split_ifs with hm
  · refine pow_mul_mem_range p (denominatorExponent_mono p (by omega : n + 2 - p ≤ m + 2 - p)) ?_
    rw [← coeff_C_mul, ← h, coeff_C]
    split_ifs
    exacts [⟨_, rfl⟩, zero_mem _]
  · simp

include hE hq

omit [Algebra ℚ K] in
/-- The ring `B` is stable under the Frobenius. -/
theorem frobenius_mem_denominatorSeriesSubalgebra {f : K⟦X⟧}
    (hf : f ∈ denominatorSeriesSubalgebra p D K) :
    frobenius p K⟦X⟧ f ∈ denominatorSeriesSubalgebra p D K := by
  refine apply_mem_denominatorSeriesSubalgebra (ψ := (frobenius p K⟦X⟧).toAddMonoidHom)
    (fun _ _ ↦ X_pow_dvd_frobenius_of_delta_one_add_X_eq_zero hq) fun n ↦ ?_
  have hw := frobenius_C_mul_X_pow_mem hE
    (monomial_mem_denominatorSeriesSubalgebra_iff.2 (mem_denominatorSeriesSubalgebra_iff.1 hf n))
  simpa [frobenius_monomial_of_delta_one_add_X_eq_zero hq] using
    mul_mem hw (pow_mem qInteger_mem_denominatorSeriesSubalgebra n)

/-- If `f ∈ B` has no constant term, then `φ f / p ∈ B`. -/
theorem inv_smul_frobenius_mem_denominatorSeriesSubalgebra {f : K⟦X⟧}
    (hf : f ∈ denominatorSeriesSubalgebra p D K) (h0 : constantCoeff f = 0) :
    (p : ℚ)⁻¹ • frobenius p K⟦X⟧ f ∈ denominatorSeriesSubalgebra p D K := by
  refine apply_mem_denominatorSeriesSubalgebra (ψ := (p : ℚ)⁻¹ • (frobenius p K⟦X⟧).toAddMonoidHom)
    (fun n f h ↦ by
      obtain ⟨g, hg⟩ := X_pow_dvd_frobenius_of_delta_one_add_X_eq_zero hq h
      exact ⟨(p : ℚ)⁻¹ • g, by simp [hg]⟩) fun n ↦ ?_
  rcases n with - | n
  · simp [h0]
  have hw := frobenius_C_mul_X_pow_mem hE
    (monomial_mem_denominatorSeriesSubalgebra_iff.2 (mem_denominatorSeriesSubalgebra_iff.1 hf (n + 1)))
  have h : (p : ℚ)⁻¹ • frobenius p K⟦X⟧ (monomial (n + 1) (coeff (n + 1) f)) =
      frobenius p K⟦X⟧ (C (coeff (n + 1) f)) * X ^ (n + 1) * qInteger (1 + X) p ^ n *
        ((p : ℚ)⁻¹ • qInteger (1 + X) p) := by
    rw [frobenius_monomial_of_delta_one_add_X_eq_zero hq, pow_succ (qInteger _ _), ← mul_assoc,
      mul_smul_comm]
  rw [AddMonoidHom.smul_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, h]
  exact mul_mem (mul_mem hw (pow_mem qInteger_mem_denominatorSeriesSubalgebra n))
    inv_smul_qInteger_mem_denominatorSeriesSubalgebra

/-- The ring `B` is stable under `δ`. -/
theorem delta_mem_denominatorSeriesSubalgebra {f : K⟦X⟧}
    (hf : f ∈ denominatorSeriesSubalgebra p D K) :
    delta p f ∈ denominatorSeriesSubalgebra p D K := by
  obtain ⟨a, ha⟩ := constantCoeff_mem_range_of_mem_denominatorSeriesSubalgebra hf
  have ht := sub_mem hf (algebraMap_mem (denominatorSeriesSubalgebra p D K) a)
  have h0 : constantCoeff (f - algebraMap D K⟦X⟧ a) = 0 := by
    simp [PowerSeries.algebraMap_apply, ha]
  have hδ : delta p (f - algebraMap D K⟦X⟧ a) ∈ denominatorSeriesSubalgebra p D K := by
    rw [← inv_natCast_smul_natCast_mul hp.out.ne_zero (delta p _), ← frobenius_sub_pow, smul_sub]
    exact sub_mem (inv_smul_frobenius_mem_denominatorSeriesSubalgebra hE hq ht h0)
      (inv_smul_pow_mem_of_constantCoeff_eq_zero ht h0)
  rw [← add_sub_cancel (algebraMap D K⟦X⟧ a) f, delta_add, ← hE.map_delta]
  exact add_mem (add_mem (algebraMap_mem _ _) hδ) (addCorrection_mem (algebraMap_mem _ _) ht)

omit hE hq [DeltaRing p D] [Algebra D K] in
/-- The defining relation `[p]_q (γ_q f + δ f) = φ f` at `q = 1 + X`. It holds for every `f`, as
`[p]_q` is a unit of `K⟦X⟧`. -/
theorem qInteger_mul_gamma_add_delta (f : K⟦X⟧) :
    qInteger (1 + X) p * (gamma p (1 + X) f + delta p f) = frobenius p K⟦X⟧ f :=
  pAnalog_mul_gamma <| mem_frobeniusPreimageIdeal.2 <| IsUnit.dvd <|
    isUnit_qInteger_one_add_X_iff.2 (isUnit_natCast_of_ne_zero ℚ hp.out.ne_zero)

omit hE hq [DeltaRing p D] in
/-- The defining relation `[p]_q (γ_q f + δ f) = φ f = f ^ p + p δ f`, divided by `p`. -/
private theorem inv_smul_qInteger_mul_gamma_add (f : K⟦X⟧) :
    (p : ℚ)⁻¹ • qInteger (1 + X) p * (gamma p (1 + X) f + delta p f) =
      (p : ℚ)⁻¹ • f ^ p + delta p f := by
  rw [smul_mul_assoc, qInteger_mul_gamma_add_delta, frobenius_apply, smul_add,
    inv_natCast_smul_natCast_mul hp.out.ne_zero]

omit hE hq [DeltaRing p D] [Algebra D K] in
/-- Modulo `X`, that is at `q = 1`, the operation `γ_q` is `a ↦ a ^ p / p`. -/
theorem constantCoeff_gamma_one_add_X (f : K⟦X⟧) :
    constantCoeff (gamma p (1 + X) f) = (p : ℚ)⁻¹ • constantCoeff f ^ p := by
  have h := congrArg constantCoeff (inv_smul_qInteger_mul_gamma_add (p := p) f)
  simp only [map_mul, map_rat_smul, constantCoeff_qInteger_one_add_X, map_add, map_pow] at h
  rw [smul_mul_assoc, inv_natCast_smul_natCast_mul hp.out.ne_zero] at h
  exact add_right_cancel h

/-- If `f ∈ B` has constant coefficient `a` with `a ^ p / p ∈ D`, then `γ_q f ∈ B`. -/
theorem gamma_mem_denominatorSeriesSubalgebra {f : K⟦X⟧}
    (hf : f ∈ denominatorSeriesSubalgebra p D K)
    (h0 : (p : ℚ)⁻¹ • constantCoeff f ^ p ∈ (algebraMap D K).range) :
    gamma p (1 + X) f ∈ denominatorSeriesSubalgebra p D K := by
  obtain ⟨w, hw, h1⟩ := exists_mem_denominatorSeriesSubalgebra_inv_smul_qInteger_mul_eq_one (p := p)
    (D := D) (K := K)
  have hδ := delta_mem_denominatorSeriesSubalgebra hE hq hf
  have h := inv_smul_qInteger_mul_gamma_add (p := p) f
  have : gamma p (1 + X) f = w * ((p : ℚ)⁻¹ • f ^ p + delta p f) - delta p f := by
    linear_combination w * h - (gamma p (1 + X) f + delta p f) * h1
  rw [this]
  exact sub_mem (mul_mem hw (add_mem (inv_smul_pow_mem_denominatorSeriesSubalgebra hf h0) hδ)) hδ

/-- **Iterates of `γ_q`.** Let `J` be an ideal of `D` in which every `a ^ p` is `p` times an element
of `J`; for an ideal with divided powers that element is `(p - 1)! a^[p]`. If `f ∈ B` has constant
coefficient in `J`, so do all its iterates under `γ_q`, and they lie in `B`. -/
theorem iterate_gamma_mem_denominatorSeriesSubalgebra {J : Ideal D}
    (hJ : ∀ a ∈ J, ∃ b ∈ J, a ^ p = p * b) {f : K⟦X⟧} (hf : f ∈ denominatorSeriesSubalgebra p D K)
    (h0 : ∃ a ∈ J, algebraMap D K a = constantCoeff f) (n : ℕ) :
    (gamma p (1 + X))^[n] f ∈ denominatorSeriesSubalgebra p D K ∧
      ∃ a ∈ J, algebraMap D K a = constantCoeff ((gamma p (1 + X))^[n] f) := by
  induction n with
  | zero => exact ⟨hf, h0⟩
  | succ n ih =>
    obtain ⟨hn, a, ha, han⟩ := ih
    obtain ⟨b, hb, hab⟩ := hJ a ha
    have h : (p : ℚ)⁻¹ • constantCoeff ((gamma p (1 + X))^[n] f) ^ p = algebraMap D K b := by
      rw [← han, ← map_pow, hab, map_mul, map_natCast,
        inv_natCast_smul_natCast_mul hp.out.ne_zero]
    rw [Function.iterate_succ_apply']
    exact ⟨gamma_mem_denominatorSeriesSubalgebra hE hq hn ⟨b, h.symm⟩, b, hb,
      by rw [constantCoeff_gamma_one_add_X, h]⟩

/-- **The expansion of iterated `q`-divided powers.** Let `J` be an ideal of `D` in which every
`a ^ p` is `p` times an element of `J`, as in an ideal with divided powers. For `x ∈ J`, every
iterate `γ_q ^ n x` in `K⟦X⟧`, where `q = 1 + X`, is of the form
`y₀ + ∑_{i ≥ 1} p ^ (-e_i) X ^ (p - 2 + i) y_i`, with `y_i ∈ D` and `y₀` a polynomial over `D` of
degree less than `p - 1` whose constant coefficient lies in `J`. The exponents do not depend on `n`.
In the statement the sum is indexed from `0`. -/
theorem exists_iterate_gamma_eq_add {J : Ideal D} (hJ : ∀ a ∈ J, ∃ b ∈ J, a ^ p = p * b)
    {x : D} (hx : x ∈ J) (n : ℕ) :
    ∃ y₀ : Polynomial D, y₀.natDegree < p - 1 ∧ y₀.coeff 0 ∈ J ∧ ∃ y : ℕ → D,
      (gamma p (1 + X))^[n] (algebraMap D K⟦X⟧ x) =
        ((y₀.map (algebraMap D K) : Polynomial K) : K⟦X⟧) + X ^ (p - 1) *
          mk fun i ↦ ((p : ℚ) ^ denominatorExponent p (i + 1))⁻¹ • algebraMap D K (y i) := by
  obtain ⟨hn, a, ha, han⟩ := iterate_gamma_mem_denominatorSeriesSubalgebra hE hq hJ
    (algebraMap_mem (denominatorSeriesSubalgebra p D K) x)
    ⟨x, hx, by simp [PowerSeries.algebraMap_apply]⟩ n
  obtain ⟨y₀, hdeg, rfl, h⟩ := exists_eq_add_X_pow_mul_of_mem_denominatorSeriesSubalgebra hn han
  exact ⟨y₀, hdeg, ha, h⟩

omit hq in
/-- For `x ∈ D` the coefficient of `X` in `γ_q x` is `-((p - 1) / 2) φ x / p`. So for odd `p` the
polynomial `y₀` in `TauCeti.QCrys.exists_iterate_gamma_eq_add`, for `n = 1`, is not constant unless
`φ x = 0` in `K`. -/
theorem coeff_one_gamma_algebraMap (x : D) :
    coeff 1 (gamma p (1 + X) (algebraMap D K⟦X⟧ x)) =
      -((p - 1) / 2 : ℚ) • (p : ℚ)⁻¹ • algebraMap D K (frobenius p D x) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  set g := gamma p (1 + X) (algebraMap D K⟦X⟧ x) + delta p (algebraMap D K⟦X⟧ x) with hg
  have h : qInteger (1 + X) p * g = C (algebraMap D K (frobenius p D x)) := by
    rw [hg, qInteger_mul_gamma_add_delta, ← hE.map_frobenius, PowerSeries.algebraMap_apply]
  have hsmul (m : ℕ) (z : K) : (m : K) * z = (m : ℚ) • z := by simp [Algebra.smul_def]
  have h0 : (p : ℚ) • coeff 0 g = algebraMap D K (frobenius p D x) := by
    simpa [coeff_mul, qInteger_one_add_X_eq_cyclotomicSeries, hsmul] using congrArg (coeff 0) h
  have h1 : (p : ℚ) • coeff 1 g + (p.choose 2 : ℚ) • coeff 0 g = 0 := by
    simpa [coeff_mul, qInteger_one_add_X_eq_cyclotomicSeries, hsmul, Nat.antidiagonal_succ] using
      congrArg (coeff 1) h
  have hδ : coeff 1 (delta p (algebraMap D K⟦X⟧ x)) = 0 := by
    rw [← hE.map_delta, PowerSeries.algebraMap_apply, coeff_C, ite_eq_right one_ne_zero]
  have h2 : coeff 1 (gamma p (1 + X) (algebraMap D K⟦X⟧ x)) = coeff 1 g := by simp [hg, hδ]
  rw [Nat.cast_choose_two] at h1
  rw [h2, ← h0, inv_smul_smul₀ hp0]
  refine smul_right_injective K hp0 ?_
  linear_combination (norm := module) h1

end Delta

end TauCeti.QCrys
