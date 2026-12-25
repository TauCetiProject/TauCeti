/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.GaussNorm.Interval
public import TauCeti.RingTheory.LocalRing.ResidueField.Quotient

/-!
# Power-multiplicativity of Gauss norms on ramified Witt vectors

Let `f` be a power-multiplicative ring seminorm on an algebra `A` over a local ring `O` with finite
residue field and maximal ideal `(π)`, and suppose that `π = 0` in `A`. Then the Gauss norms
`|x|_ρ` on ramified Witt vectors over `A`, and the maximum of two of them, are power-multiplicative
on the vectors for which they are finite.

It suffices to show `|x|² ≤ |x²|`. Let `x = [x₀] + V u`. If the supremum defining `|x|_ρ` is
attained at the index `0`, compare the coordinates of index `0` of `x` and `x²`. If it is attained
at a positive index only, then `|[x₀]| < |x|`, so that `x` can be replaced by `V u`, and
`(V u)² = V (π u²)` reduces the claim to `u`. In general the supremum need not be attained, but it
is after decreasing the value `c` of `π`, and one lets this smaller value tend to `c`.

## Main results

* `TauCeti.RamifiedWittVector.isPowMul_gaussSeminorm`,
  `TauCeti.RamifiedWittVector.isPowMul_gaussSeminormIcc`: the Gauss norms, and their maximum for
  an interval, are power-multiplicative.
* `TauCeti.RamifiedWittVector.gaussNorm_pow`: `|xⁿ|_ρ = |x|_ρ ^ n` for `n ≠ 0` and a vector `x` of
  finite Gauss norm.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §5.1.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing Filter Topology

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}

local notation "q" => Nat.card (ResidueField O)
local notation "W" => RamifiedWittVector π

variable [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]

variable {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c ρ r s : ℝ}
  {x : RamifiedWittVector π A}

/-- If the Gauss norm of `x` is attained at the index `0`, then `|x|² ≤ |x²|`. -/
private theorem sq_gaussNorm_le_of_gaussTerm_zero (hpow : IsPowMul f)
    (hx : HasGaussNorm f c ρ (x ^ 2)) (h : gaussTerm f c ρ x 0 = gaussNorm f c ρ x) :
    gaussNorm f c ρ x ^ 2 ≤ gaussNorm f c ρ (x ^ 2) := by
  refine Eq.trans_le ?_ (hx.gaussTerm_le 0)
  rw [← h, gaussTerm_zero_right, gaussTerm_zero_right, sq x, mul_coeff_zero, ← sq,
    hpow _ one_le_two, Real.rpow_pow_comm (apply_nonneg f _)]

/-- If `|x - y| < |x|` and `|x|² ≤ |y²|`, then `|x|² ≤ |x²|`, because
`x² - y² = (x - y) (x + y)`. -/
private theorem sq_gaussNorm_le_of_sub_lt (hf : IsNonarchimedean f)
    (hO : ∀ a : O, f (algebraMap O A a) ≤ 1) (hπ : algebraMap O A π = 0) (hc : 0 < c) (hc1 : c ≤ 1)
    (hρ : 0 < ρ) {y t : W A} (hx : HasGaussNorm f c ρ x) (hy : HasGaussNorm f c ρ y)
    (ht : HasGaussNorm f c ρ t) (hxy : t + y = x) (hyx : gaussNorm f c ρ y ≤ gaussNorm f c ρ x)
    (hlt : gaussNorm f c ρ t < gaussNorm f c ρ x)
    (hsq : gaussNorm f c ρ x ^ 2 ≤ gaussNorm f c ρ (y ^ 2)) :
    gaussNorm f c ρ x ^ 2 ≤ gaussNorm f c ρ (x ^ 2) := by
  have hadd := hx.add hf hO hc hc1 hρ hy
  have ht0 := gaussNorm_nonneg (c := c) (ρ := ρ) (apply_nonneg f) t
  have hrest : gaussNorm f c ρ (t * (x + y)) < gaussNorm f c ρ x ^ 2 :=
    calc _ ≤ gaussNorm f c ρ t * gaussNorm f c ρ (x + y) :=
          gaussNorm_mul_le hf hO hπ hc hc1 hρ ht hadd
      _ ≤ gaussNorm f c ρ t * gaussNorm f c ρ x := by
          gcongr
          exact (gaussNorm_add_le_max hf hO hc hc1 hρ hx hy).trans (max_le le_rfl hyx)
      _ < gaussNorm f c ρ x ^ 2 := by
          rw [sq]
          exact mul_lt_mul_of_pos_right hlt (ht0.trans_lt hlt)
  have hmax := gaussNorm_add_le_max hf hO hc hc1 hρ (sq x ▸ hx.mul hf hO hπ hc hc1 hρ hx)
    ((ht.mul hf hO hπ hc hc1 hρ hadd).neg hf hO hc hc1 hρ)
  rw [gaussNorm_neg hf hO hc hc1 hρ, show x ^ 2 + -(t * (x + y)) = y ^ 2 by rw [← hxy]; ring]
    at hmax
  exact (le_max_iff.1 (hsq.trans hmax)).resolve_right hrest.not_ge

/-- If the Gauss norm of `x` is attained, then `|x|² ≤ |x²|`. The proof is by induction on the index
`n` at which it is attained, for all exponents at once. Write `x = [x₀] + V u`. If the index `0`
does not attain the norm, then `|[x₀]| < |x|`, and `(V u)² = V (π u²)` reduces the claim to the
vector `u` and the index `n - 1`. -/
private theorem sq_gaussNorm_le (hpow : IsPowMul f) (hπ : algebraMap O A π = 0)
    (hc : 0 < c) (hc1 : c ≤ 1) (n : ℕ) : ∀ {ρ : ℝ}, 0 < ρ → ∀ {x : W A}, HasGaussNorm f c ρ x →
      gaussTerm f c ρ x n = gaussNorm f c ρ x →
        gaussNorm f c ρ x ^ 2 ≤ gaussNorm f c ρ (x ^ 2) := by
  have hf := hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ
  have hO := hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ
  induction n with
  | zero =>
    exact fun hρ _ hx h ↦
      sq_gaussNorm_le_of_gaussTerm_zero hpow (sq (_ : W A) ▸ hx.mul hf hO hπ hc hc1 hρ hx) h
  | succ n ih =>
    intro ρ hρ x hx h
    by_cases h0 : gaussTerm f c ρ x 0 = gaussNorm f c ρ x
    · exact sq_gaussNorm_le_of_gaussTerm_zero hpow (sq x ▸ hx.mul hf hO hπ hc hc1 hρ hx) h0
    have hq : (0 : ℝ) < q := Nat.cast_pos.2 Nat.card_pos
    set u : W A := mk fun n ↦ x.coeff (n + 1)
    have hterm (k : ℕ) : c * gaussTerm f c (ρ / q) u k = gaussTerm f c ρ x (k + 1) := by
      rw [← gaussTerm_succ_verschiebung, gaussTerm_def, gaussTerm_def, verschiebung_coeff_succ,
        coeff_mk]
    have hle (k : ℕ) : gaussTerm f c (ρ / q) u k ≤ gaussNorm f c ρ x / c := by
      rw [le_div_iff₀' hc, hterm]
      exact hx.gaussTerm_le _
    have hu : HasGaussNorm f c (ρ / q) u := .of_forall_le hle
    -- the Gauss norm of `u` for the exponent `ρ / q` is attained at `n`
    have hun : gaussTerm f c (ρ / q) u n = gaussNorm f c ρ x / c := by
      rw [eq_div_iff hc.ne', mul_comm, hterm, h]
    have hunorm : gaussNorm f c (ρ / q) u = gaussNorm f c ρ x / c :=
      (gaussNorm_le hle).antisymm (hun.symm.trans_le (hu.gaussTerm_le n))
    refine sq_gaussNorm_le_of_sub_lt hf hO hπ hc hc1 hρ hx (hu.verschiebung hc.le)
      (hasGaussNorm_teichmuller hρ (x.coeff 0)) (teichmuller_coeff_zero_add x) ?_ ?_ ?_
    · rw [gaussNorm_verschiebung hc.le hρ, hunorm, mul_div_cancel₀ _ hc.ne']
    · rw [gaussNorm_teichmuller hρ, ← gaussTerm_zero_right f c ρ x]
      exact (hx.gaussTerm_le 0).lt_of_ne h0
    · rw [sq (verschiebung u), ← verschiebung_mul_frobenius, frobenius_verschiebung,
        mul_left_comm, ← sq, gaussNorm_verschiebung hc.le hρ,
        gaussNorm_algebraMap_self_mul hpow hπ hc.le (div_pos hρ hq), ← mul_assoc, ← sq]
      calc gaussNorm f c ρ x ^ 2 = c ^ 2 * gaussNorm f c (ρ / q) u ^ 2 := by
            rw [hunorm]
            field_simp
        _ ≤ _ := by
            gcongr
            exact ih (div_pos hρ hq) hu (hun.trans hunorm.symm)

/-- The Gauss norm of the square of a vector of finite Gauss norm. -/
private theorem gaussNorm_sq (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : 0 < c)
    (hc1 : c ≤ 1) (hρ : 0 < ρ) (hx : HasGaussNorm f c ρ x) :
    gaussNorm f c ρ (x ^ 2) = gaussNorm f c ρ x ^ 2 := by
  have hf := hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ
  have hO := hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ
  refine le_antisymm (by rw [sq, sq]; exact gaussNorm_mul_le hf hO hπ hc hc1 hρ hx hx) ?_
  have hxx : HasGaussNorm f c ρ (x ^ 2) := sq x ▸ hx.mul hf hO hπ hc hc1 hρ hx
  have hmono {d : ℝ} (hd : 0 ≤ d) (hdc : d ≤ c) (y : W A) (n : ℕ) :
      gaussTerm f d ρ y n ≤ gaussTerm f c ρ y n := by
    rw [gaussTerm_def, gaussTerm_def]
    gcongr
  -- for `d < c` the terms of the Gauss norm of `x` tend to zero, so that it is attained
  have hlt {d : ℝ} (hd : 0 < d) (hdc : d < c) (n : ℕ) :
      gaussTerm f d ρ x n ≤ √(gaussNorm f c ρ (x ^ 2)) := by
    have hxd : HasGaussNorm f d ρ x :=
      .of_forall_le fun n ↦ (hmono hd.le hdc.le x n).trans (hx.gaussTerm_le n)
    have ht : Tendsto (gaussTerm f d ρ x) atTop (𝓝 0) := by
      refine squeeze_zero (gaussTerm_nonneg (apply_nonneg f) hd.le x) (fun n ↦ ?_) <| by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hd hc).le
          ((div_lt_one hc).2 hdc)).mul_const (gaussNorm f c ρ x)
      calc gaussTerm f d ρ x n = (d / c) ^ n * gaussTerm f c ρ x n := by
            rw [gaussTerm_def, gaussTerm_def, div_pow]
            field_simp
        _ ≤ _ := by
            gcongr
            exact hx.gaussTerm_le n
    obtain ⟨m, hm⟩ := exists_gaussTerm_eq_gaussNorm (apply_nonneg f) ht
    exact (hxd.gaussTerm_le n).trans <| Real.le_sqrt_of_sq_le <|
      (sq_gaussNorm_le hpow hπ hd (hdc.le.trans hc1) m hρ hxd hm).trans <|
        gaussNorm_le fun k ↦ (hmono hd.le hdc.le _ k).trans (hxx.gaussTerm_le k)
  refine (Real.le_sqrt (gaussNorm_nonneg (apply_nonneg f) x)
    (gaussNorm_nonneg (apply_nonneg f) _)).1 (gaussNorm_le fun n ↦ ?_)
  have hcont : Continuous fun d ↦ gaussTerm f d ρ x n := by
    simp only [gaussTerm_def]
    fun_prop
  refine le_of_tendsto (hcont.tendsto c |>.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[<] c) _) ?_
  filter_upwards [Ioo_mem_nhdsLT hc] with d hd using hlt hd.1 hd.2 n

/-- **The Gauss norms are power-multiplicative** if `f` is. -/
theorem isPowMul_gaussSeminorm (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : 0 < c)
    (hc1 : c ≤ 1) (hρ : 0 < ρ) :
    IsPowMul (gaussSeminorm (π := π)
      (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
      (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
      hπ hc hc1 hρ) :=
  .of_forall_map_sq fun x ↦ by
    simpa using gaussNorm_sq hpow hπ hc hc1 hρ ((mem_gaussSubalgebra ..).1 x.property)

/-- **The Gauss norm of a power**: `|xⁿ|_ρ = |x|_ρ ^ n` for `n ≠ 0`, if `f` is power-multiplicative
and `|x|_ρ` is finite. -/
theorem gaussNorm_pow (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hρ : 0 ≤ ρ) (hx : HasGaussNorm f c ρ x) {n : ℕ} (hn : n ≠ 0) :
    gaussNorm f c ρ (x ^ n) = gaussNorm f c ρ x ^ n := by
  have hn1 := Nat.one_le_iff_ne_zero.2 hn
  by_cases h0 : c = 0 ∨ ρ = 0
  · -- if `c = 0` or `ρ = 0`, the Gauss norm of every vector is its term of index `0`
    have hle (y : W A) (k : ℕ) : gaussTerm f c ρ y k ≤ f (y.coeff 0) ^ ρ := by
      rcases k with _ | k
      · simp
      rcases h0 with rfl | rfl
      · simpa [gaussTerm_def] using Real.rpow_nonneg (apply_nonneg f _) ρ
      · simpa [gaussTerm_def] using pow_le_one₀ hc hc1
    have h (y : W A) : gaussNorm f c ρ y = f (y.coeff 0) ^ ρ :=
      (gaussNorm_le (hle y)).antisymm <| by
        simpa using (HasGaussNorm.of_forall_le (hle y)).gaussTerm_le 0
    rw [h, h, ← ghostComponent_zero, map_pow, ghostComponent_zero, hpow _ hn1,
      Real.rpow_pow_comm (apply_nonneg f _)]
  obtain ⟨hc0, hρ0⟩ := not_or.1 h0
  simpa using isPowMul_gaussSeminorm hpow hπ (hc.lt_of_ne' hc0) hc1 (hρ.lt_of_ne' hρ0)
    ⟨x, (mem_gaussSubalgebra ..).2 hx⟩ hn1

/-- **The maximum of the Gauss norms for the exponents `r` and `s` is power-multiplicative** if `f`
is. -/
theorem isPowMul_gaussSeminormIcc (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : 0 < c)
    (hc1 : c ≤ 1) (hr : 0 < r) (hs : 0 < s) :
    IsPowMul (gaussSeminormIcc (π := π)
      (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
      (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
      hπ hc hc1 hr hs) :=
  fun x n hn ↦ by
    have hx := (mem_gaussSubalgebraIcc ..).1 x.property
    have hn := Nat.one_le_iff_ne_zero.1 hn
    simp only [gaussSeminormIcc_apply, SubmonoidClass.coe_pow,
      gaussNorm_pow hpow hπ hc.le hc1 hr.le hx.1 hn, gaussNorm_pow hpow hπ hc.le hc1 hs.le hx.2 hn]
    exact (max_pow_of_nonneg (gaussNorm_nonneg (apply_nonneg f) _)
      (gaussNorm_nonneg (apply_nonneg f) _) n).symm

end TauCeti.RamifiedWittVector
