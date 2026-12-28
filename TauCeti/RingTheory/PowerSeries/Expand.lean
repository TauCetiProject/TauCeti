/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.Data.Finset.Finsupp
public import TauCeti.RingTheory.PowerSeries.PiTopology
import TauCeti.RingTheory.PowerSeries.Geometric.Basic

/-!
# Substitution and products of expanded power series

For a family of power series `f c` and positive multipliers `m c`, this file computes the
coefficients of the product `∏ c, f c (X ^ m c)` of the expanded series
`PowerSeries.expand (m c) _ (f c)`. The `n`-th coefficient of a finite product is a sum over the
weighted antidiagonal `Finset.weightedFinsuppAntidiag s m n` (from `TauCeti.Data.Finset.Finsupp`)
of the assignments `l` supported in `s` with `∑ c ∈ s, m c * l c = n`. When every `f c` has
constant term `1`, factors with `n < m c` do not change the `n`-th coefficient. So if only
finitely many `m c` lie below each bound, the infinite product converges in the coefficientwise
topology (`PowerSeries.WithPiTopology`), and each coefficient is that of a finite product. Over a
finite field with `q` elements, the iterates of `expand q` are the `q ^ j`-th power maps.

## Main declarations

* `PowerSeries.expand_injective`: expansion `f ↦ f (X ^ p)` is injective.
* `PowerSeries.expand_coe`, `PowerSeries.expand_polynomial_smul`: expansion of a polynomial is its
  polynomial expansion, and expansion is semilinear for the action of polynomials.
* `PowerSeries.X_mul_expand_pow`, `PowerSeries.X_mul_expand_mul_pow`: the `p`-th power of
  `X f(X ^ p)` is `X f ^ p` read in `X ^ p`, and the compatibility of these series for `p ∣ p q`.
* `PowerSeries.X_notMem_range_map_comp_expand`: for `p ≠ 0, 1`, `X` is not of the form
  `σ(f (X ^ p))` for a ring endomorphism `σ` of the coefficients.
* `PowerSeries.hasSum_expand_iff`: the value of `f (X ^ p)` at `x` is that of `f` at `x ^ p`.
* `PowerSeries.rescale_expand`: rescaling `f (X ^ p)` by `a` rescales `f` by `a ^ p`.
* `PowerSeries.subst_expand`: substituting into `f(X ^ p)` substitutes the `p`-th power.
* `PowerSeries.subst_C_mul_X_pow`: substituting `a X ^ k` is expanding the series rescaled by `a`.
* `PowerSeries.toMvPowerSeries_expand`: embedding in one coordinate commutes with expansion.
* `PowerSeries.expand_mk_pow_mul_one_sub_C_mul_X_pow_eq_one`: the geometric series `∑ aⁿ Xᵖⁿ`
  inverts `1 - a Xᵖ`.
* `PowerSeries.expand_mk_ite_pow`: `∑_{n ≥ 1} aⁿ Xᵖⁿ = a Xᵖ / (1 - a Xᵖ)`.
* `PowerSeries.mk_sum_antidiagonal_pow_mul_sum_filter_le`: the series with coefficients
  `∑_(k + m = n) yᵏ ∑_(i + j = m, i ≤ k) hᵢ aⱼ` is `(∑ yᵏ Xᵏ) (∑ hᵢ yⁱ X²ⁱ) (∑ aⱼ Xʲ)`.
* `PowerSeries.coeff_prod_expand`: the `n`-th coefficient of `∏ c ∈ s, f c (X ^ m c)` is the sum
  over `l ∈ s.weightedFinsuppAntidiag m n` of `∏ c ∈ s, coeff (l c) (f c)`.
* `PowerSeries.coeff_prod_C_mul_X_pow_mul_invOfUnit`: the `n`-th coefficient of
  `∏ c ∈ s, a c X ^ m c / (1 - a c X ^ m c)` is the sum of `∏ c ∈ s, a c ^ l c` over the
  `l ∈ s.weightedFinsuppAntidiag m n` that are nonzero on `s`.
* `PowerSeries.coeff_prod_expand_of_subset`: adjoining factors with `n < m c` and constant term
  `1` does not change the `n`-th coefficient.
* `PowerSeries.X_pow_dvd_expand_sub_C_constantCoeff`: an expanded series agrees with its
  constant coefficient modulo the corresponding power of `X`.
* `PowerSeries.map_expand_sub_self_eq_zero`: a ring homomorphism sending `f` to a constant sends
  `f (X ^ p) - f` to `0`.
* `PowerSeries.linearIndependent_expand_of_exists_coeff_ne_zero`,
  `PowerSeries.linearIndependent_expand_iff`: over a commutative ring without zero divisors, the
  expansions `f (X ^ d)` over `d : ℕ+` are linearly independent when `f` has a nonzero coefficient
  of positive degree, and conversely over an integral domain.
* `PowerSeries.hasProd_expand`, `PowerSeries.multipliable_expand`,
  `PowerSeries.coeff_tprod_expand`: the infinite product of the expanded series and its
  coefficients, when `{c | m c ≤ n}` is finite for every `n`.
* `FiniteField.PowerSeries.expand_card_pow_apply`: over a finite field `K` with `q` elements, the
  `j`-th iterate of `expand q` is the `q ^ j`-th power map.
-/

public section

variable {ι : Type*}

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- Recover the finite order of a series from the order of its expansion. -/
theorem order_eq_of_order_expand_eq (p : ℕ) (hp : p ≠ 0) {f : R⟦X⟧} {n : ℕ}
    (hf : (expand p hp f).order = (p * n : ℕ)) : f.order = n := by
  have hf₀ : f ≠ 0 := by
    intro h
    rw [h, map_zero, order_zero] at hf
    exact ENat.top_ne_natCast _ hf
  rw [order_expand, nsmul_eq_mul, ← coe_toNat_order hf₀, ← Nat.cast_mul] at hf
  have he : p * f.order.toNat = p * n := by exact_mod_cast hf
  rw [← coe_toNat_order hf₀, Nat.mul_left_cancel (Nat.pos_of_ne_zero hp) he]

/-- Expansion `f ↦ f (X ^ p)` is injective: the coefficients of `f` reappear as the coefficients
of `f (X ^ p)` in degrees divisible by `p`. -/
theorem expand_injective (p : ℕ) (hp : p ≠ 0) :
    Function.Injective (expand p hp : R⟦X⟧ → R⟦X⟧) := fun f g h ↦ by
  ext m
  rw [← coeff_expand_mul p hp f, h, coeff_expand_mul]

/-- The `p`-th power of `X f(X ^ p)` is the series `X f ^ p` read in `X ^ p`. -/
theorem X_mul_expand_pow (p : ℕ) (hp : p ≠ 0) (f : R⟦X⟧) :
    (X * expand p hp f) ^ p = expand p hp (X * f ^ p) := by
  rw [mul_pow, map_mul, expand_X, map_pow]

/-- The `q`-th power of `X f(X ^ (p q))` is `X g(X ^ p)` read in `X ^ q`, where `g = f ^ q`. -/
theorem X_mul_expand_mul_pow (p q : ℕ) (hp : p ≠ 0) (hq : q ≠ 0) (f : R⟦X⟧) :
    (X * expand (p * q) (mul_ne_zero hp hq) f) ^ q = expand q hq (X * expand p hp (f ^ q)) := by
  simp only [mul_comm p q]
  rw [expand_mul q hq p hp, X_mul_expand_pow, map_pow]

/-- The coefficient of `X ^ (p + 1)` in `X f(X ^ p)` is the linear coefficient of `f`. -/
theorem coeff_succ_X_mul_expand (p : ℕ) (hp : p ≠ 0) (f : R⟦X⟧) :
    coeff (p + 1) (X * expand p hp f) = coeff 1 f := by
  rw [coeff_succ_X_mul]
  simpa using coeff_expand_mul p hp f 1

/-- **`X` is not a Frobenius image**: for every ring endomorphism `σ` of a nontrivial ring `R`
and every `p ≠ 0, 1`, the coefficient of `X` in `σ(f(X ^ p))` vanishes, so `X` is not in the
image of `f ↦ σ(f(X ^ p))`. -/
theorem X_notMem_range_map_comp_expand [Nontrivial R] (σ : R →+* R) {p : ℕ} (hp₀ : p ≠ 0)
    (hp₁ : p ≠ 1) :
    X ∉ Set.range ((map σ).comp (expand (R := R) p hp₀ : R⟦X⟧ →+* R⟦X⟧)) := by
  rintro ⟨f, hf⟩
  simpa [coeff_expand_of_not_dvd _ _ _ (Nat.dvd_one.not.mpr hp₁)] using
    congrArg (coeff 1) hf

/-- Expanding a polynomial as a power series is expanding it as a polynomial. -/
@[simp]
theorem expand_coe (p : ℕ) (hp : p ≠ 0) (f : Polynomial R) :
    expand p hp (f : R⟦X⟧) = (Polynomial.expand R p f : R⟦X⟧) := by
  ext n
  simp [coeff_expand, Polynomial.coeff_expand (Nat.pos_of_ne_zero hp)]

/-- Expansion is semilinear for the action of polynomials through
`PowerSeries.algebraPolynomial`: `(a • f) (X ^ p) = a (X ^ p) • f (X ^ p)`. -/
theorem expand_polynomial_smul {S : Type*} [CommRing S] [Algebra S R] (p : ℕ) (hp : p ≠ 0)
    (a : Polynomial S) (f : R⟦X⟧) :
    expand p hp (a • f) = Polynomial.expand S p a • expand p hp f := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, algebraMap_apply', algebraMap_apply',
    ← map_expand, expand_coe]

/-- **The value of an expanded series.** For `φ : R → S`, the series `f (X ^ p)` sums to `a` at `x`
exactly when `f` sums to `a` at `x ^ p`. -/
theorem hasSum_expand_iff {S : Type*} [Semiring S] [TopologicalSpace S] (φ : R →+* S) (p : ℕ)
    (hp : p ≠ 0) {f : R⟦X⟧} {x a : S} :
    HasSum (fun n ↦ φ (coeff n (expand p hp f)) * x ^ n) a ↔
      HasSum (fun n ↦ φ (coeff n f) * (x ^ p) ^ n) a := by
  rw [← (mul_right_injective₀ hp).hasSum_iff fun n hn ↦ ?_]
  · simp [Function.comp_def, pow_mul]
  · rw [coeff_expand_of_not_dvd, map_zero, zero_mul]
    rintro ⟨m, rfl⟩
    exact hn ⟨m, rfl⟩

/-- Rescaling an expanded series by `a` is expanding the series rescaled by `a ^ p`:
`f ((a X) ^ p) = (f (a ^ p X)) (X ^ p)`. -/
theorem rescale_expand (p : ℕ) (hp : p ≠ 0) (a : R) (f : R⟦X⟧) :
    rescale a (expand p hp f) = expand p hp (rescale (a ^ p) f) := by
  ext n
  rw [coeff_rescale, coeff_expand, coeff_expand]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [coeff_rescale, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp), pow_mul]
  · rw [mul_zero]

/-- Substituting into an expanded series raises the substituted series to the expansion
power. -/
theorem subst_expand {σ : Type*} (p : ℕ) (hp : p ≠ 0) {a : MvPowerSeries σ R}
    (ha : HasSubst a) (f : R⟦X⟧) :
    subst a (expand p hp f) = subst (a ^ p) f := by
  rw [expand_apply, subst_comp_subst_apply (HasSubst.X_pow hp) ha, subst_pow ha,
    subst_X ha]

/-- Substituting the monomial `a X ^ k` is expanding the series rescaled by `a`:
`f (a X ^ k) = (f (a X)) (X ^ k)`. -/
theorem subst_C_mul_X_pow (a : R) {k : ℕ} (hk : k ≠ 0) (f : R⟦X⟧) :
    subst (C a * X ^ k) f = expand k hk (rescale a f) := by
  rw [expand_apply, rescale_eq_subst, subst_comp_subst_apply
    (HasSubst.of_constantCoeff_zero' (by simp)) (HasSubst.X_pow hk), subst_smul (HasSubst.X_pow hk),
    subst_X (HasSubst.X_pow hk), smul_eq_C_mul]

/-- Embedding a series in one coordinate commutes with expansion. -/
theorem toMvPowerSeries_expand {σ : Type*} (p : ℕ) (hp : p ≠ 0) (i : σ) (f : R⟦X⟧) :
    (expand p hp f).toMvPowerSeries i =
      MvPowerSeries.expand p hp (f.toMvPowerSeries i) := by
  rw [toMvPowerSeries_eq_subst, toMvPowerSeries_eq_subst,
    expand_subst p hp (HasSubst.X i), MvPowerSeries.expand_X,
    subst_expand p hp (HasSubst.X i)]

/-- **The geometric series in `a Xᵖ`**: `∑ aⁿ Xᵖⁿ`, the expansion of `∑ aⁿ Xⁿ`, is a
multiplicative inverse of `1 - a Xᵖ`, for every element `a` of the coefficient ring. -/
theorem expand_mk_pow_mul_one_sub_C_mul_X_pow_eq_one (p : ℕ) (hp : p ≠ 0) (a : R) :
    expand p hp (mk fun n ↦ a ^ n) * (1 - C a * X ^ p) = 1 := by
  simpa [expand_C] using congrArg (expand p hp)
    (TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one a)

/-- **The geometric series in `a Xᵖ` without its constant term**: `∑_{n ≥ 1} aⁿ Xᵖⁿ` is the quotient
`a Xᵖ / (1 - a Xᵖ)`, where the inverse of the denominator, whose constant term is `1`, is taken in
the ring of power series. -/
theorem expand_mk_ite_pow (p : ℕ) (hp : p ≠ 0) (a : R) :
    expand p hp (mk fun n ↦ if n = 0 then 0 else a ^ n) =
      C a * X ^ p * invOfUnit (1 - C a * X ^ p) 1 := by
  have hinv : expand p hp (mk fun n ↦ a ^ n) = invOfUnit (1 - C a * X ^ p) 1 :=
    left_inv_eq_right_inv (expand_mk_pow_mul_one_sub_C_mul_X_pow_eq_one p hp a)
      (mul_invOfUnit _ _ (by simp [hp]))
  have hmk : (mk fun n ↦ if n = 0 then 0 else a ^ n) = C a * X * mk fun n ↦ a ^ n := by
    ext n
    cases n <;> simp [mul_assoc, pow_succ']
  rw [hmk, map_mul, map_mul, hinv, expand_C, expand_X]

/-- **A truncated convolution as a product of power series**: for sequences `h` and `a`,
`∑ₙ (∑_(k + m = n) yᵏ ∑_(i + j = m, i ≤ k) hᵢ aⱼ) Xⁿ` is the product of `∑ₖ yᵏ Xᵏ`,
`∑ᵢ hᵢ yⁱ X²ⁱ` and `∑ⱼ aⱼ Xʲ`. -/
theorem mk_sum_antidiagonal_pow_mul_sum_filter_le (y : R) (h a : ℕ → R) :
    mk (fun n ↦ ∑ p ∈ Finset.antidiagonal n, y ^ p.1 *
        ∑ q ∈ Finset.antidiagonal p.2 with q.1 ≤ p.1, h q.1 * a q.2) =
      mk (y ^ ·) * (expand 2 two_ne_zero (rescale y (mk h)) * mk a) := by
  ext n
  simp only [coeff_mk, coeff_mul, coeff_expand, coeff_rescale, ite_mul, zero_mul,
    ← Finset.sum_filter, Finset.mul_sum, Finset.sum_sigma']
  -- Substitute `k = i + k'`: the factor `yᵏ` splits as `yⁱ yᵏ'`, and `n = k' + 2 i + j`.
  refine Finset.sum_nbij' (fun t ↦ ⟨(t.1.1 - t.2.1, t.1.2 + t.2.1), (2 * t.2.1, t.2.2)⟩)
    (fun t ↦ ⟨(t.1.1 + t.2.1 / 2, t.1.2 - t.2.1 / 2), (t.2.1 / 2, t.2.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨k, m⟩, i, j⟩ ht
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal,
      dvd_mul_right, and_true] at ht ⊢
    omega
  · rintro ⟨⟨k, m⟩, i, j⟩ ht
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal] at ht ⊢
    omega
  · rintro ⟨⟨k, m⟩, i, j⟩ ht
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal] at ht
    simp [Nat.sub_add_cancel ht.2.2]
  · rintro ⟨⟨k, m⟩, i, j⟩ ht
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal] at ht
    obtain ⟨-, hm, i, rfl⟩ := ht
    have hi : m - i + i = m := by omega
    simp [hi]
  · rintro ⟨⟨k, m⟩, i, j⟩ ht
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal] at ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht.2.2
    simp [pow_add, mul_assoc]

/-- **Expansion of a product of expanded power series**: the `n`-th coefficient of
`∏ c ∈ s, f c (X ^ m c)` is the sum, over all `l ∈ s.weightedFinsuppAntidiag m n`, of the products
`∏ c ∈ s, coeff (l c) (f c)`. -/
theorem coeff_prod_expand (s : Finset ι) (m : ι → ℕ+) (f : ι → R⟦X⟧) (n : ℕ) :
    coeff n (∏ c ∈ s, expand (m c) (m c).ne_zero (f c)) =
      ∑ l ∈ s.weightedFinsuppAntidiag m n, ∏ c ∈ s, coeff (l c) (f c) := by
  classical
  rw [coeff_prod]
  simp_rw [coeff_expand, Finset.prod_ite_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij'
    (fun j ↦ Finsupp.onFinset j.support (fun c ↦ j c / m c) fun c hc ↦ by
      simpa using fun h ↦ hc (by simp [h]))
    (fun l ↦ Finsupp.onFinset l.support (fun c ↦ m c * l c) fun c hc ↦ by
      simpa using right_ne_zero_of_mul hc)
    ?_ ?_ ?_ ?_ ?_
  · simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag, Finset.mem_weightedFinsuppAntidiag,
      and_imp]
    intro j hsum hsupp hdvd
    refine ⟨(Finsupp.support_onFinset_subset).trans hsupp, ?_⟩
    rw [← hsum]
    exact Finset.sum_congr rfl fun c hc ↦ by simp [Nat.mul_div_cancel' (hdvd c hc)]
  · simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag, Finset.mem_weightedFinsuppAntidiag,
      and_imp]
    intro l hsupp hsum
    refine ⟨⟨by simpa using hsum, (Finsupp.support_onFinset_subset).trans hsupp⟩, ?_⟩
    simp
  · simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag, and_imp]
    intro j _ hsupp hdvd
    ext c
    by_cases hc : c ∈ s
    · simp [Nat.mul_div_cancel' (hdvd c hc)]
    · simp [Finsupp.notMem_support_iff.1 fun h ↦ hc (hsupp h)]
  · intro l _
    ext c
    simp
  · intro j _
    simp

/-- **Coefficients of a product of geometric series without constant terms**: the `n`-th coefficient
of `∏ c ∈ s, a c X ^ m c / (1 - a c X ^ m c)` is the sum of the products `∏ c ∈ s, a c ^ l c` over
all `l ∈ s.weightedFinsuppAntidiag m n` that are nonzero at every element of `s`. -/
theorem coeff_prod_C_mul_X_pow_mul_invOfUnit (s : Finset ι) (a : ι → R) (m : ι → ℕ+) (n : ℕ) :
    coeff n (∏ c ∈ s, (C (a c) * X ^ (m c : ℕ) * invOfUnit (1 - C (a c) * X ^ (m c : ℕ)) 1)) =
      ∑ l ∈ s.weightedFinsuppAntidiag m n with ∀ c ∈ s, l c ≠ 0, ∏ c ∈ s, a c ^ l c := by
  classical
  simp_rw [← expand_mk_ite_pow _ (m _).ne_zero]
  rw [coeff_prod_expand, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp_rw [coeff_mk, ← ite_not (_ = 0)]
  rw [Finset.prod_ite_zero]

/-- **Finite cutoff** for a product of expanded power series: adjoining factors
`f c (X ^ m c)` with `n < m c` and constant term `1` does not change the `n`-th coefficient. -/
theorem coeff_prod_expand_of_subset {s t : Finset ι} (hst : s ⊆ t) {m : ι → ℕ+}
    {f : ι → R⟦X⟧} {n : ℕ} (h : ∀ c ∈ t, c ∉ s → n < m c)
    (hf : ∀ c ∈ t, c ∉ s → constantCoeff (f c) = 1) :
    coeff n (∏ c ∈ t, expand (m c) (m c).ne_zero (f c)) =
      coeff n (∏ c ∈ s, expand (m c) (m c).ne_zero (f c)) := by
  -- An element of the weighted antidiagonal over `t` vanishes at every adjoined index.
  have hzero : ∀ l ∈ t.weightedFinsuppAntidiag m n, ∀ c ∈ t, c ∉ s → l c = 0 := by
    intro l hl c hct hcs
    have hle := Finset.mul_le_of_mem_weightedFinsuppAntidiag hl c
    have := h c hct hcs
    by_contra hlc
    have := Nat.le_mul_of_pos_right (m c : ℕ) (Nat.pos_of_ne_zero hlc)
    omega
  -- An assignment supported in `s` has the same weighted sum over `s` and over `t`.
  have hsum : ∀ l : ι →₀ ℕ, l.support ⊆ s →
      ∑ c ∈ t, (m c : ℕ) * l c = ∑ c ∈ s, (m c : ℕ) * l c := fun l hl ↦
    (Finset.sum_subset hst fun c _ hcs ↦ by
      simp [Finsupp.notMem_support_iff.1 fun hc ↦ hcs (hl hc)]).symm
  have hconf : t.weightedFinsuppAntidiag m n = s.weightedFinsuppAntidiag m n := by
    ext l
    refine ⟨fun hl ↦ ?_, fun hl ↦ ?_⟩
    · have hsupp : l.support ⊆ s := fun c hc ↦ by
        by_contra hcs
        exact Finsupp.mem_support_iff.1 hc
          (hzero l hl c ((Finset.mem_weightedFinsuppAntidiag.1 hl).1 hc) hcs)
      exact Finset.mem_weightedFinsuppAntidiag.2
        ⟨hsupp, hsum l hsupp ▸ (Finset.mem_weightedFinsuppAntidiag.1 hl).2⟩
    · rw [Finset.mem_weightedFinsuppAntidiag] at hl ⊢
      exact ⟨hl.1.trans hst, (hsum l hl.1).trans hl.2⟩
  rw [coeff_prod_expand, coeff_prod_expand, hconf]
  refine Finset.sum_congr rfl fun l hl ↦ (Finset.prod_subset hst fun c hct hcs ↦ ?_).symm
  rw [Finset.apply_eq_zero_of_mem_weightedFinsuppAntidiag hl hcs,
    coeff_zero_eq_constantCoeff_apply, hf c hct hcs]

/-- An expanded series `f (X ^ p)` agrees with its constant coefficient modulo `X ^ p`. -/
theorem X_pow_dvd_expand_sub_C_constantCoeff (p : ℕ) (hp : p ≠ 0) (f : R⟦X⟧) :
    X ^ p ∣ expand p hp f - C (constantCoeff f) := by
  obtain ⟨g, hg⟩ := X_dvd_iff.2 (by simp : constantCoeff (f - C (constantCoeff f)) = 0)
  refine ⟨expand p hp g, ?_⟩
  rw [← expand_C p hp, ← map_sub, hg, map_mul, expand_X]

/-- If a ring homomorphism sends the series `φ` to a constant, it sends `φ (X ^ p) - φ` to `0`,
since expansion fixes constants. -/
theorem map_expand_sub_self_eq_zero {S : Type*} [CommRing S] (p : ℕ) (hp : p ≠ 0)
    {f : R →+* S} {φ : R⟦X⟧} {c : S} (h : φ.map f = C c) : (expand p hp φ - φ).map f = 0 := by
  rw [map_sub, map_expand, h, expand_C, sub_self]

/-- **Linear independence of expanded power series.** Over a commutative ring without zero divisors,
if `f` has a nonzero coefficient of positive degree, then the expanded series `f (X ^ d)` for
`d : ℕ+` are `R`-linearly independent. -/
theorem linearIndependent_expand_of_exists_coeff_ne_zero [NoZeroDivisors R] {f : R⟦X⟧}
    (hf : ∃ n ≠ 0, coeff n f ≠ 0) :
    LinearIndependent R (fun d : ℕ+ ↦ expand d d.ne_zero f) := by
  -- At the product `d₀ * n₀` of the least index in a nontrivial relation and the least positive
  -- degree of `f`, only `f (X ^ d₀)` contributes.
  classical
  let n₀ := Nat.find hf
  obtain ⟨hn₀, hfn₀⟩ := Nat.find_spec hf
  rw [linearIndependent_iff]
  intro c hc
  by_contra hc0
  let d₀ := c.support.min' (Finsupp.support_nonempty_iff.mpr hc0)
  have hd₀ : d₀ ∈ c.support := Finset.min'_mem _ _
  have hsum : ∑ d ∈ c.support, c d * coeff ((d₀ : ℕ) * n₀) (expand d d.ne_zero f) = 0 := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
      congrArg (coeff ((d₀ : ℕ) * n₀)) hc
  rw [Finset.sum_eq_single d₀] at hsum
  · rw [coeff_expand_mul] at hsum
    exact Finsupp.mem_support_iff.mp hd₀ ((mul_eq_zero.mp hsum).resolve_right hfn₀)
  · intro d hd hne
    have hlt : (d₀ : ℕ) < d :=
      lt_of_le_of_ne (Finset.min'_le _ d hd) (PNat.coe_inj.not.mpr hne.symm)
    rw [coeff_expand]
    split_ifs with hdvd
    · have hm0 : (d₀ : ℕ) * n₀ / d ≠ 0 := by
        intro hm
        exact mul_ne_zero d₀.ne_zero hn₀ (by rw [← Nat.mul_div_cancel' hdvd, hm, mul_zero])
      have hmlt : (d₀ : ℕ) * n₀ / d < n₀ :=
        Nat.lt_of_mul_lt_mul_left
          ((Nat.mul_lt_mul_of_pos_right hlt (Nat.pos_of_ne_zero hm0)).trans_eq
            (Nat.mul_div_cancel' hdvd))
      have hmin : coeff ((d₀ : ℕ) * n₀ / d) f = 0 :=
        not_not.mp (not_and.mp (Nat.find_min hf hmlt) hm0)
      rw [hmin, mul_zero]
    · rw [mul_zero]
  · exact fun h ↦ absurd hd₀ h

/-- Over an integral domain, the expanded series `f (X ^ d)` for `d : ℕ+` are `R`-linearly
independent if and only if `f` has a nonzero coefficient of positive degree. -/
theorem linearIndependent_expand_iff [IsDomain R] {f : R⟦X⟧} :
    LinearIndependent R (fun d : ℕ+ ↦ expand d d.ne_zero f) ↔ ∃ n ≠ 0, coeff n f ≠ 0 := by
  refine ⟨fun hli ↦ ?_, linearIndependent_expand_of_exists_coeff_ne_zero⟩
  by_contra! hf
  have hfC : f = C (constantCoeff f) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn <;> simp [coeff_C, *]
  have heq : expand (1 : ℕ+) (1 : ℕ+).ne_zero f = expand (2 : ℕ+) (2 : ℕ+).ne_zero f := by
    rw [hfC, expand_C, expand_C]
  exact absurd (hli.injective heq) (by decide)


open scoped PowerSeries.WithPiTopology

variable [TopologicalSpace R]

/-- If `{c | m c ≤ n}` is finite for every `n` and every `f c` has constant term `1`, the finite
products of the factors `f c (X ^ m c)` converge in the coefficientwise topology
(`PowerSeries.WithPiTopology`), the `n`-th coefficient of the limit being that of the product
over `{c | m c ≤ n}`. -/
theorem hasProd_expand {m : ι → ℕ+} (hm : ∀ n : ℕ, {c | (m c : ℕ) ≤ n}.Finite)
    {f : ι → R⟦X⟧} (hf : ∀ c, constantCoeff (f c) = 1) :
    HasProd (fun c ↦ expand (m c) (m c).ne_zero (f c))
      (mk fun n ↦ coeff n (∏ c ∈ (hm n).toFinset, expand (m c) (m c).ne_zero (f c))) := by
  refine WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ (hm n).toFinset) ?_
  intro n c hc
  have hlt : n + 1 ≤ (m c : ℕ) := by
    have hnot : ¬ (m c : ℕ) ≤ n := by simpa using hc
    omega
  have hdiv : X ^ (m c : ℕ) ∣ expand (m c) (m c).ne_zero (f c) - 1 := by
    simpa [hf c] using
      X_pow_dvd_expand_sub_C_constantCoeff (m c) (m c).ne_zero (f c)
  exact (pow_dvd_pow (X : R⟦X⟧) hlt).trans hdiv

/-- If `{c | m c ≤ n}` is finite for every `n` and every `f c` has constant term `1`, the
factors `f c (X ^ m c)` have an infinite product in the coefficientwise topology
(`PowerSeries.WithPiTopology`) on `R⟦X⟧`. -/
theorem multipliable_expand {m : ι → ℕ+} (hm : ∀ n : ℕ, {c | (m c : ℕ) ≤ n}.Finite)
    {f : ι → R⟦X⟧} (hf : ∀ c, constantCoeff (f c) = 1) :
    Multipliable fun c ↦ expand (m c) (m c).ne_zero (f c) :=
  (hasProd_expand hm hf).multipliable

/-- If `{c | m c ≤ n}` is finite for every `n` and every `f c` has constant term `1`, the `n`-th
coefficient of the infinite product `∏' c, f c (X ^ m c)` is that of the finite product over any
`s` containing every `c` with `m c ≤ n`. -/
theorem coeff_tprod_expand [T2Space R] {m : ι → ℕ+}
    (hm : ∀ n : ℕ, {c | (m c : ℕ) ≤ n}.Finite) {f : ι → R⟦X⟧}
    (hf : ∀ c, constantCoeff (f c) = 1) {s : Finset ι} {n : ℕ}
    (hs : ∀ c, (m c : ℕ) ≤ n → c ∈ s) :
    coeff n (∏' c, expand (m c) (m c).ne_zero (f c)) =
      coeff n (∏ c ∈ s, expand (m c) (m c).ne_zero (f c)) := by
  rw [(hasProd_expand hm hf).tprod_eq, coeff_mk]
  have hsub : (hm n).toFinset ⊆ s := fun c hc ↦ hs c (by simpa using hc)
  refine (coeff_prod_expand_of_subset hsub (fun c _ hc ↦ ?_) fun c _ _ ↦ hf c).symm
  simpa using hc

section FiniteField

variable {K : Type*} [Field K] [Fintype K]

/-- Over a finite field `K` with `q` elements, the `j`-th iterate of `expand q` is the
`q ^ j`-th power map. -/
theorem _root_.FiniteField.PowerSeries.expand_card_pow_apply (j : ℕ) (F : PowerSeries K) :
    (expand (Fintype.card K) Fintype.card_ne_zero ^ j) F = F ^ Fintype.card K ^ j := by
  induction j with
  | zero => simp
  | succ j ih => simp [pow_succ', ih, FiniteField.PowerSeries.expand_card, pow_mul']

end FiniteField

end PowerSeries
