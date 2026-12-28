/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Ring.IsPowMul
public import TauCeti.RingTheory.WittVector.Ramified.GaussNorm.Interval
public import TauCeti.RingTheory.LocalRing.ResidueField.Quotient

import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.Smoothing

/-!
# Multiplicativity and power-multiplicativity of Gauss norms on ramified Witt vectors

Let `f` be a power-multiplicative ring seminorm on an algebra `A` over a local ring `O` with finite
residue field and maximal ideal `(π)`, and suppose that `π = 0` in `A`. Then the Gauss norms
`|x|_ρ` on ramified Witt vectors over `A`, and the maximum of two of them, are power-multiplicative
on the vectors for which they are finite. If `f` is multiplicative, so is each `|x|_ρ`.

It suffices to show `|x|² ≤ |x²|`, respectively `|x| |y| ≤ |x y|`. Let `x = [x₀] + V u`. If the
supremum defining `|x|_ρ` is attained at the index `0` (and that of `|y|_ρ` too), compare the
coordinates of index `0`. If it is attained at a positive index only, then `|[x₀]| < |x|`, so that
`x` can be replaced by `V u`, and `(V u)² = V (π u²)`, respectively `V u * y = V (u * F y)`, reduces
the claim to `u`. In general the supremum need not be attained, but it is after decreasing the value
`c` of `π`, and one lets this smaller value tend to `c`.

## Main results

* `TauCeti.RamifiedWittVector.isPowMul_gaussSeminorm`,
  `TauCeti.RamifiedWittVector.isPowMul_gaussSeminormIcc`: the Gauss norms, and their maximum for
  an interval, are power-multiplicative.
* `TauCeti.RamifiedWittVector.gaussNorm_pow`: `|xⁿ|_ρ = |x|_ρ ^ n` for `n ≠ 0` and a vector `x` of
  finite Gauss norm.
* `TauCeti.RamifiedWittVector.gaussNorm_mul`: `|x y|_ρ = |x|_ρ |y|_ρ` for multiplicative `f` and
  vectors `x`, `y` of finite Gauss norm.
* `TauCeti.RamifiedWittVector.gaussMulRingSeminorm`: for multiplicative `f`, the Gauss norm as a
  multiplicative ring seminorm.
* `TauCeti.RamifiedWittVector.gaussTerm_mul_gaussNorm_le`: if `f` is only power-multiplicative, but
  multiplicative at the coordinate `xₘ`, then `cᵐ f(xₘ) ^ (ρ / qᵐ) |y|_ρ ≤ |x y|_ρ`.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Lemma 3.3.3 and §5.1.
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

/-! ### Attained Gauss norms -/

omit [RingSeminormClass F A ℝ] in
/-- If the Gauss norm of `x` is attained at a positive index `n + 1`, then `x = [x₀] + V u` for a
vector `u` whose Gauss norm for the exponent `ρ / q` is `|x|_ρ / c` and is attained at `n`. -/
private theorem exists_verschiebung_of_gaussTerm_succ (hc : 0 < c)
    (hx : HasGaussNorm f c ρ x) {n : ℕ} (h : gaussTerm f c ρ x (n + 1) = gaussNorm f c ρ x) :
    ∃ u : W A, teichmuller (x.coeff 0) + verschiebung u = x ∧ HasGaussNorm f c (ρ / q) u ∧
      gaussTerm f c (ρ / q) u n = gaussNorm f c (ρ / q) u ∧
      gaussNorm f c (ρ / q) u = gaussNorm f c ρ x / c := by
  set u : W A := mk fun n ↦ x.coeff (n + 1)
  have hterm (k : ℕ) : c * gaussTerm f c (ρ / q) u k = gaussTerm f c ρ x (k + 1) := by
    rw [← gaussTerm_succ_verschiebung, gaussTerm_def, gaussTerm_def, verschiebung_coeff_succ,
      coeff_mk]
  have hle (k : ℕ) : gaussTerm f c (ρ / q) u k ≤ gaussNorm f c ρ x / c := by
    rw [le_div_iff₀' hc, hterm]
    exact hx.gaussTerm_le _
  have hu : HasGaussNorm f c (ρ / q) u := .of_forall_le hle
  have hun : gaussTerm f c (ρ / q) u n = gaussNorm f c ρ x / c := by
    rw [eq_div_iff hc.ne', mul_comm, hterm, h]
  have hunorm : gaussNorm f c (ρ / q) u = gaussNorm f c ρ x / c :=
    (gaussNorm_le hle).antisymm (hun.symm.trans_le (hu.gaussTerm_le n))
  exact ⟨u, teichmuller_coeff_zero_add x, hu, hun.trans hunorm.symm, hunorm⟩

/-! ### Power-multiplicativity -/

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
    obtain ⟨u, hxu, hu, hun, hunorm⟩ := exists_verschiebung_of_gaussTerm_succ hc hx h
    refine sq_gaussNorm_le_of_sub_lt hf hO hπ hc hc1 hρ hx (hu.verschiebung hc.le)
      (hasGaussNorm_teichmuller hρ (x.coeff 0)) hxu ?_ ?_ ?_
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
            exact ih (div_pos hρ hq) hu hun

/-- The Gauss norm of the square of a vector of finite Gauss norm. -/
private theorem gaussNorm_sq (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : 0 < c)
    (hc1 : c ≤ 1) (hρ : 0 < ρ) (hx : HasGaussNorm f c ρ x) :
    gaussNorm f c ρ (x ^ 2) = gaussNorm f c ρ x ^ 2 := by
  have hf := hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ
  have hO := hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ
  refine le_antisymm (by rw [sq, sq]; exact gaussNorm_mul_le hf hO hπ hc hc1 hρ hx hx) ?_
  have hxx : HasGaussNorm f c ρ (x ^ 2) := sq x ▸ hx.mul hf hO hπ hc hc1 hρ hx
  refine (Real.le_sqrt (gaussNorm_nonneg (apply_nonneg f) x)
    (gaussNorm_nonneg (apply_nonneg f) _)).1 (gaussNorm_le fun n ↦ ?_)
  refine le_on_closure (s := Set.Ioo 0 c) (f := fun d ↦ gaussTerm f d ρ x n)
    (g := fun _ ↦ √(gaussNorm f c ρ (x ^ 2))) (fun d ⟨hd, hdc⟩ ↦ ?_)
    (by simp only [gaussTerm_def]; fun_prop) continuousOn_const
    (closure_Ioo hc.ne ▸ Set.right_mem_Icc.2 hc.le)
  obtain ⟨hxd, m, hm⟩ := hx.exists_gaussTerm_eq_of_lt (apply_nonneg f) hd.le hdc
  exact (hxd.gaussTerm_le n).trans <| Real.le_sqrt_of_sq_le <|
    (sq_gaussNorm_le hpow hπ hd (hdc.le.trans hc1) m hρ hxd hm).trans <|
      gaussNorm_mono_left hxx (apply_nonneg f) hd.le hdc.le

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
  · rw [gaussNorm_eq_of_eq_zero (apply_nonneg f) hc hc1 h0,
      gaussNorm_eq_of_eq_zero (apply_nonneg f) hc hc1 h0,
      ← ghostComponent_zero, map_pow, ghostComponent_zero, hpow _ hn1,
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

/-! ### Multiplicativity -/

section Mul

variable {G : Type*} [FunLike G A ℝ] [MulRingSeminormClass G A ℝ] {f : G}
  {y : RamifiedWittVector π A}

/-- The step of the induction for `|x| |y| ≤ |x y|`. If the Gauss norm of `x` is attained at the
index `m + 1` but not at `0`, write `x = [x₀] + V u`. Then `|[x₀] y| < |x| |y|`, and
`V u * y = V (u * F y)` reduces the claim to `u` and `F y` for the exponent `ρ / q`. -/
private theorem gaussNorm_mul_gaussNorm_le_of_succ (hπ : algebraMap O A π = 0) (hc : 0 < c)
    (hc1 : c ≤ 1) (hρ : 0 < ρ) (hx : HasGaussNorm f c ρ x) (hy : HasGaussNorm f c ρ y) {m n : ℕ}
    (h : gaussTerm f c ρ x (m + 1) = gaussNorm f c ρ x)
    (h0 : gaussTerm f c ρ x 0 ≠ gaussNorm f c ρ x)
    (hyn : gaussTerm f c ρ y n = gaussNorm f c ρ y)
    (ih : ∀ u z : RamifiedWittVector π A, HasGaussNorm f c (ρ / q) u → HasGaussNorm f c (ρ / q) z →
      gaussTerm f c (ρ / q) u m = gaussNorm f c (ρ / q) u →
        gaussTerm f c (ρ / q) z n = gaussNorm f c (ρ / q) z →
          gaussNorm f c (ρ / q) u * gaussNorm f c (ρ / q) z ≤ gaussNorm f c (ρ / q) (u * z)) :
    gaussNorm f c ρ x * gaussNorm f c ρ y ≤ gaussNorm f c ρ (x * y) := by
  have hpow := MulHomClass.isPowMul f
  have hf := hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ
  have hO := hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rcases (gaussNorm_nonneg (c := c) (ρ := ρ) (apply_nonneg f) y).eq_or_lt with hy0 | hy0
  · simpa [← hy0] using gaussNorm_nonneg (c := c) (ρ := ρ) (apply_nonneg f) (x * y)
  obtain ⟨u, hxu, hu, hun, hunorm⟩ := exists_verschiebung_of_gaussTerm_succ hc hx h
  have ht := hasGaussNorm_teichmuller (f := f) (π := π) (c := c) hρ (x.coeff 0)
  have hV : gaussNorm f c ρ x * gaussNorm f c ρ y ≤ gaussNorm f c ρ (verschiebung u * y) := by
    have hle := ih u (frobenius y) hu
      ((hasGaussNorm_frobenius_iff hpow hπ).2 (by rwa [mul_div_cancel₀ _ hq])) hun
      (by rwa [gaussTerm_frobenius hpow hπ, gaussNorm_frobenius hpow hπ, mul_div_cancel₀ _ hq])
    rw [hunorm, gaussNorm_frobenius hpow hπ, mul_div_cancel₀ _ hq, div_mul_eq_mul_div,
      div_le_iff₀' hc] at hle
    rwa [← verschiebung_mul_frobenius, gaussNorm_verschiebung hc.le hρ]
  have hlt : gaussNorm f c ρ (teichmuller (x.coeff 0) * y) <
      gaussNorm f c ρ x * gaussNorm f c ρ y := by
    refine (gaussNorm_mul_le hf hO hπ hc hc1 hρ ht hy).trans_lt (mul_lt_mul_of_pos_right ?_ hy0)
    rw [gaussNorm_teichmuller hρ, ← gaussTerm_zero_right f c ρ x]
    exact (hx.gaussTerm_le 0).lt_of_ne h0
  have hmax := gaussNorm_add_le_max hf hO hc hc1 hρ (hx.mul hf hO hπ hc hc1 hρ hy)
    ((ht.mul hf hO hπ hc hc1 hρ hy).neg hf hO hc hc1 hρ)
  rw [gaussNorm_neg hf hO hc hc1 hρ, ← sub_eq_add_neg, ← sub_mul, sub_eq_of_eq_add' hxu.symm]
    at hmax
  exact (le_max_iff.1 (hV.trans hmax)).resolve_right hlt.not_ge

/-- If the Gauss norm of `x` is attained at the index `0` and that of `y` is attained, then
`|x| |y| ≤ |x y|`. -/
private theorem gaussNorm_mul_gaussNorm_le_of_zero (hπ : algebraMap O A π = 0) (hc : 0 < c)
    (hc1 : c ≤ 1) (n : ℕ) : ∀ {ρ : ℝ}, 0 < ρ → ∀ {x y : W A}, HasGaussNorm f c ρ x →
      HasGaussNorm f c ρ y → gaussTerm f c ρ x 0 = gaussNorm f c ρ x →
        gaussTerm f c ρ y n = gaussNorm f c ρ y →
          gaussNorm f c ρ x * gaussNorm f c ρ y ≤ gaussNorm f c ρ (x * y) := by
  have hpow := MulHomClass.isPowMul f
  have hf := hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ
  have hO := hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 Nat.card_pos
  have base {ρ : ℝ} (hρ : 0 < ρ) {x y : W A} (hx : HasGaussNorm f c ρ x)
      (hy : HasGaussNorm f c ρ y) (hx0 : gaussTerm f c ρ x 0 = gaussNorm f c ρ x)
      (hy0 : gaussTerm f c ρ y 0 = gaussNorm f c ρ y) :
      gaussNorm f c ρ x * gaussNorm f c ρ y ≤ gaussNorm f c ρ (x * y) := by
    refine Eq.trans_le ?_ ((hx.mul hf hO hπ hc hc1 hρ hy).gaussTerm_le 0)
    simp only [← hx0, ← hy0, gaussTerm_zero_right, mul_coeff_zero, map_mul,
      Real.mul_rpow (apply_nonneg f _) (apply_nonneg f _)]
  induction n with
  | zero => exact base
  | succ n ih =>
    intro ρ hρ x y hx hy hx0 hyn
    by_cases h0 : gaussTerm f c ρ y 0 = gaussNorm f c ρ y
    · exact base hρ hx hy hx0 h0
    rw [mul_comm, mul_comm x]
    refine gaussNorm_mul_gaussNorm_le_of_succ hπ hc hc1 hρ hy hx hyn h0 hx0
      fun u z hu hz hun hz0 ↦ ?_
    rw [mul_comm, mul_comm u]
    exact ih (div_pos hρ hq) hz hu hz0 hun

/-- If the Gauss norms of `x` and `y` are attained, then `|x| |y| ≤ |x y|`. -/
private theorem gaussNorm_mul_gaussNorm_le (hπ : algebraMap O A π = 0) (hc : 0 < c) (hc1 : c ≤ 1)
    (m n : ℕ) : ∀ {ρ : ℝ}, 0 < ρ → ∀ {x y : W A}, HasGaussNorm f c ρ x → HasGaussNorm f c ρ y →
      gaussTerm f c ρ x m = gaussNorm f c ρ x → gaussTerm f c ρ y n = gaussNorm f c ρ y →
        gaussNorm f c ρ x * gaussNorm f c ρ y ≤ gaussNorm f c ρ (x * y) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 Nat.card_pos
  induction m with
  | zero => exact gaussNorm_mul_gaussNorm_le_of_zero hπ hc hc1 n
  | succ m ih =>
    intro ρ hρ x y hx hy hxm hyn
    by_cases h0 : gaussTerm f c ρ x 0 = gaussNorm f c ρ x
    · exact gaussNorm_mul_gaussNorm_le_of_zero hπ hc hc1 n hρ hx hy h0 hyn
    exact gaussNorm_mul_gaussNorm_le_of_succ hπ hc hc1 hρ hx hy hxm h0 hyn
      fun _ _ hu hz ↦ ih (div_pos hρ hq) hu hz

/-- **The Gauss norm is multiplicative** if `f` is: `|x y|_ρ = |x|_ρ |y|_ρ` for vectors `x` and `y`
of finite Gauss norm. -/
theorem gaussNorm_mul (hπ : algebraMap O A π = 0) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hρ : 0 ≤ ρ)
    (hx : HasGaussNorm f c ρ x) (hy : HasGaussNorm f c ρ y) :
    gaussNorm f c ρ (x * y) = gaussNorm f c ρ x * gaussNorm f c ρ y := by
  have hpow := MulHomClass.isPowMul f
  have hf := hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ
  have hO := hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ
  by_cases h0 : c = 0 ∨ ρ = 0
  · simp only [gaussNorm_eq_of_eq_zero (apply_nonneg f) hc hc1 h0, mul_coeff_zero, map_mul,
      Real.mul_rpow (apply_nonneg f _) (apply_nonneg f _)]
  obtain ⟨hc0, hρ0⟩ := not_or.1 h0
  replace hc := hc.lt_of_ne' hc0
  replace hρ := hρ.lt_of_ne' hρ0
  refine (gaussNorm_mul_le hf hO hπ hc hc1 hρ hx hy).antisymm ?_
  have hxy := hx.mul hf hO hπ hc hc1 hρ hy
  -- it suffices to bound the products of terms, and these are continuous in `c`
  rw [gaussNorm_def f c ρ x, Real.iSup_mul_of_nonneg (gaussNorm_nonneg (apply_nonneg f) y)]
  refine ciSup_le fun m ↦ ?_
  rw [gaussNorm_def f c ρ y, Real.mul_iSup_of_nonneg (gaussTerm_nonneg (apply_nonneg f) hc.le x m)]
  refine ciSup_le fun n ↦ ?_
  refine le_on_closure (s := Set.Ioo 0 c)
    (f := fun d ↦ gaussTerm f d ρ x m * gaussTerm f d ρ y n)
    (g := fun _ ↦ gaussNorm f c ρ (x * y)) (fun d ⟨hd, hdc⟩ ↦ ?_)
    (by simp only [gaussTerm_def]; fun_prop) continuousOn_const
    (closure_Ioo hc.ne ▸ Set.right_mem_Icc.2 hc.le)
  obtain ⟨hxd, i, hi⟩ := hx.exists_gaussTerm_eq_of_lt (apply_nonneg f) hd.le hdc
  obtain ⟨hyd, j, hj⟩ := hy.exists_gaussTerm_eq_of_lt (apply_nonneg f) hd.le hdc
  calc gaussTerm f d ρ x m * gaussTerm f d ρ y n
      ≤ gaussNorm f d ρ x * gaussNorm f d ρ y :=
        mul_le_mul (hxd.gaussTerm_le m) (hyd.gaussTerm_le n)
          (gaussTerm_nonneg (apply_nonneg f) hd.le y n) (gaussNorm_nonneg (apply_nonneg f) x)
    _ ≤ gaussNorm f d ρ (x * y) :=
        gaussNorm_mul_gaussNorm_le hπ hd (hdc.le.trans hc1) i j hρ hxd hyd hi hj
    _ ≤ gaussNorm f c ρ (x * y) := gaussNorm_mono_left hxy (apply_nonneg f) hd.le hdc.le

/-- **The Gauss norm as a multiplicative ring seminorm** on the ramified Witt vectors where it is
finite, for a multiplicative ring seminorm `f` on the coefficients. -/
noncomputable def gaussMulRingSeminorm (f : G) (hπ : algebraMap O A π = 0)
    (hc : 0 < c) (hc1 : c ≤ 1) (hρ : 0 < ρ) :
    MulRingSeminorm (gaussSubalgebra (π := π) (f := f)
      ((MulHomClass.isPowMul f).isNonarchimedean_of_algebraMap_eq_zero
        (le_of_eq Fact.out) hπ)
      ((MulHomClass.isPowMul f).apply_algebraMap_le_one_of_algebraMap_eq_zero
        (le_of_eq Fact.out) hπ) hπ hc hc1 hρ) :=
  { gaussSeminorm (π := π) (f := f)
      ((MulHomClass.isPowMul f).isNonarchimedean_of_algebraMap_eq_zero
        (le_of_eq Fact.out) hπ)
      ((MulHomClass.isPowMul f).apply_algebraMap_le_one_of_algebraMap_eq_zero
        (le_of_eq Fact.out) hπ) hπ hc hc1 hρ with
    map_one' := by simpa using gaussNorm_one hρ (map_one f)
    map_mul' := fun x y ↦ by
      simpa using gaussNorm_mul hπ hc.le hc1 hρ.le ((mem_gaussSubalgebra ..).1 x.property)
        ((mem_gaussSubalgebra ..).1 y.property) }

/-- The value of `gaussMulRingSeminorm f` at `x` is the Gauss norm of `x`. -/
@[simp]
theorem gaussMulRingSeminorm_apply (hπ : algebraMap O A π = 0) (hc : 0 < c) (hc1 : c ≤ 1)
    (hρ : 0 < ρ) (x) :
    gaussMulRingSeminorm (π := π) f hπ hc hc1 hρ x = gaussNorm f c ρ (x : W A) :=
  -- the left side is the value of `gaussSeminorm` by definition
  by exact gaussSeminorm_apply (f := f) _ _ hπ hc hc1 hρ x

/-- For multiplicative `f`, `gaussMulRingSeminorm f` is the same function as `gaussSeminorm`. -/
theorem coe_gaussMulRingSeminorm (hπ : algebraMap O A π = 0) (hc : 0 < c) (hc1 : c ≤ 1)
    (hρ : 0 < ρ) :
    ⇑(gaussMulRingSeminorm (π := π) f hπ hc hc1 hρ) = gaussSeminorm (π := π) (f := f)
      ((MulHomClass.isPowMul f).isNonarchimedean_of_algebraMap_eq_zero
        (le_of_eq Fact.out) hπ)
      ((MulHomClass.isPowMul f).apply_algebraMap_le_one_of_algebraMap_eq_zero
        (le_of_eq Fact.out) hπ) hπ hc hc1 hρ :=
  funext fun x ↦ by rw [gaussMulRingSeminorm_apply, gaussSeminorm_apply]

/-- The multiplicative seminorm `gaussMulRingSeminorm f` is nonarchimedean. -/
theorem isNonarchimedean_gaussMulRingSeminorm (hπ : algebraMap O A π = 0) (hc : 0 < c)
    (hc1 : c ≤ 1) (hρ : 0 < ρ) :
    IsNonarchimedean (gaussMulRingSeminorm (π := π) f hπ hc hc1 hρ) := by
  rw [coe_gaussMulRingSeminorm]
  exact isNonarchimedean_gaussSeminorm (f := f) _ _ hπ hc hc1 hρ

end Mul

/-! ### A lower bound for products -/

/-- **A lower bound for the Gauss norm of a product.** Let `f` be power-multiplicative, and suppose
that it is multiplicative at the coordinate `xₘ`, that is, `f(xₘ a) = f(xₘ) f(a)` for all `a`. Then
the `m`-th term of the Gauss norm of `x`, times the Gauss norm of `y`, is at most `|x y|_ρ`.

For each `n` there is a multiplicative seminorm `g ≤ f` with `g(xₘ yₙ) = f(xₘ yₙ)`. The `m`-th term
of `x` and the `n`-th term of `y` are the same for `g` and for `f`, and the Gauss norm for `g` is
multiplicative. -/
theorem gaussTerm_mul_gaussNorm_le (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : 0 ≤ c)
    (hc1 : c ≤ 1) (hρ : 0 ≤ ρ) (hx : HasGaussNorm f c ρ x) (y : W A)
    {m : ℕ} (hm : ∀ a, f (x.coeff m * a) = f (x.coeff m) * f a) :
    gaussTerm f c ρ x m * gaussNorm f c ρ y ≤ gaussNorm f c ρ (x * y) := by
  rcases hρ.eq_or_lt with rfl | hρ
  · have h (z : W A) : gaussNorm f c 0 z = 1 := by
      rw [gaussNorm_eq_of_eq_zero (apply_nonneg f) hc hc1 (.inr rfl), Real.rpow_zero]
    simpa [h] using hx.gaussTerm_le m
  by_cases hy : HasGaussNorm f c ρ y
  swap
  · rw [gaussNorm_of_not_hasGaussNorm hy, mul_zero]
    exact gaussNorm_nonneg (apply_nonneg f) _
  rw [gaussNorm_def f c ρ y, Real.mul_iSup_of_nonneg (gaussTerm_nonneg (apply_nonneg f) hc x m)]
  refine ciSup_le fun n ↦ ?_
  by_cases h0 : f (x.coeff m) * f (y.coeff n) = 0
  · refine (gaussNorm_nonneg (apply_nonneg f) _).trans_eq' ?_
    have h (a : A) (k : ℕ) (ha : f a = 0) : f a ^ (ρ / (q : ℝ) ^ k) = 0 := by
      rw [ha, Real.zero_rpow (div_ne_zero hρ.ne' (pow_ne_zero _ (by simp [Nat.card_pos.ne'])))]
    rcases mul_eq_zero.1 h0 with h0 | h0 <;> simp [gaussTerm_def, h _ _ h0]
  -- choose `g ≤ f` multiplicative with `g(xₘ yₙ) = f(xₘ yₙ)`
  let f' : RingSeminorm A :=
    { toFun := f, map_zero' := map_zero f, add_le' := map_add_le_add f, neg' := map_neg_eq_map f
      mul_le' := map_mul_le_mul f }
  obtain ⟨g, hgf, hg⟩ := RingSeminorm.exists_mulRingSeminorm_le_and_apply_eq (ρ := f') hpow
    (fun h ↦ h0 (by rw [← hm]; exact congrArg (· (x.coeff m * y.coeff n)) h))
    (x.coeff m * y.coeff n)
  replace hg : g (x.coeff m) * g (y.coeff n) = f (x.coeff m) * f (y.coeff n) := by
    rw [← map_mul, ← hm]; exact hg
  replace hgf : ∀ a, g a ≤ f a := hgf
  -- hence `g(xₘ) = f(xₘ)` and `g(yₙ) = f(yₙ)`
  obtain ⟨hgx, hgy⟩ : g (x.coeff m) = f (x.coeff m) ∧ g (y.coeff n) = f (y.coeff n) :=
    (mul_eq_mul_iff_eq_and_eq_of_pos (hgf _) (hgf _)
      ((apply_nonneg g _).lt_of_ne' (left_ne_zero_of_mul (hg ▸ h0)))
      ((apply_nonneg f _).lt_of_ne' (right_ne_zero_of_mul h0))).1 hg
  have hxy : HasGaussNorm f c ρ (x * y) := by
    rcases hc.eq_or_lt with rfl | hc
    · exact hasGaussNorm_of_eq_zero (apply_nonneg f) le_rfl hc1 (.inl rfl) _
    · exact hx.mul (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
        (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ hc hc1 hρ hy
  calc _ = gaussTerm g c ρ x m * gaussTerm g c ρ y n := by simp only [gaussTerm_def, hgx, hgy]
    _ ≤ gaussNorm g c ρ x * gaussNorm g c ρ y :=
        mul_le_mul ((hx.of_le (apply_nonneg g) hgf hc hρ.le).gaussTerm_le m)
          ((hy.of_le (apply_nonneg g) hgf hc hρ.le).gaussTerm_le n)
          (gaussTerm_nonneg (apply_nonneg g) hc y n) (gaussNorm_nonneg (apply_nonneg g) x)
    _ = gaussNorm g c ρ (x * y) := (gaussNorm_mul hπ hc hc1 hρ.le
        (hx.of_le (apply_nonneg g) hgf hc hρ.le) (hy.of_le (apply_nonneg g) hgf hc hρ.le)).symm
    _ ≤ gaussNorm f c ρ (x * y) := gaussNorm_le_gaussNorm hxy (apply_nonneg g) hgf hc hρ.le

end TauCeti.RamifiedWittVector
