/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GradedMonoid
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPowerSeries.GaussNorm
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import Mathlib.Algebra.Order.Floor.Ring
import TauCeti.Data.Finsupp.Weight
import TauCeti.Data.Finsupp.Weight.RealPow
import TauCeti.RingTheory.MvPowerSeries.GaussNorm

/-!
# Gauss filtrations of polynomial rings with real weights

For a ring element `w`, the `w`-adic filtration of a ring `R` is the family, indexed by `t ∈ ℝ`,
of additive subgroups `{x | w ^ ⌈t⌉₊ ∣ x}`, where `⌈t⌉₊` is the ceiling truncated at `0`. It is
decreasing, and over a commutative ring it is multiplicative. Given such a filtration `F` of a
commutative ring `R` and real weights `c` of the variables, the *Gauss filtration* of
`MvPolynomial σ R` at level `t` consists of the polynomials whose coefficient at each monomial
`X ^ α` lies in `F (t - c · α)`, where `c · α` is the weight `Finsupp.weight c α`. For the `w`-adic
filtration and a base `0 < ρ < 1`, this is the family of weighted Gauss norm balls on the
associated power series. The radius at variable `i` is `ρ ^ c i`, and the bound at level `t`
is `ρ ^ t`.

## Main definitions

* `TauCeti.adicFiltration w t`: the elements divisible by `w ^ ⌈t⌉₊`.
* `TauCeti.gaussFiltration F c t`: the polynomials whose coefficient at `X ^ α` lies in
  `F (t - c · α)`.
* `TauCeti.adicNorm w ρ a`: for an element `a` of a monoid, `ρ ^ m` when `m` is the maximum
  exponent for which `w ^ m ∣ a`, and zero if every power of `w` divides `a`.

## Main results

* `TauCeti.pow_ceil_dvd_iff_adicNorm_le`: over a monoid with `0 < ρ < 1`, divisibility by
  `w ^ ⌈t⌉₊` is equivalent to having adic norm at base `ρ` at most `ρ ^ t`.
* `TauCeti.mem_adicFiltration_iff_adicNorm_le`: over a ring, with `0 < ρ < 1`, the `w`-adic
  level `t` is the set of elements with adic norm at base `ρ` at most `ρ ^ t`.
* `TauCeti.mem_gaussFiltration_iff_gaussNorm_le`: over a commutative ring, with `0 < ρ < 1`
  and real weights `c`, a polynomial belongs to Gauss level `t` exactly when the weighted Gauss
  norm of its associated power series is at most `ρ ^ t`.
* `TauCeti.adicFiltration.gradedMonoid`, `TauCeti.gaussFiltration.gradedMonoid`: both filtrations
  are multiplicative, as `SetLike.GradedMonoid` instances; `TauCeti.antitone_adicFiltration` and
  `TauCeti.antitone_gaussFiltration` say that they decrease.
* `MvPolynomial.IsHomogeneous.mem_gaussFiltration_of_dvd_coeff`: a homogeneous polynomial of
  degree `n` whose coefficients are divisible by `w ^ a` lies at level `a + n * b` of the
  `w`-adic Gauss filtration if all variables occurring in it have weight at least `b`.
* `AlgHom.mem_of_mem_gaussFiltration`: a substitution preserving the variable weights and
  coefficient levels preserves Gauss-filtration membership without target antitonicity.
* `TauCeti.coeff_polynomialAction_monomial_mem`: if every entry in row `i` of a square matrix `M`
  lies at level `x i` of a multiplicative filtration, then the coefficient of `X ^ α` in the image
  of a monomial under `polynomialAction M` lies at level `x · α`.
* `TauCeti.algHom_sub_mem_of_mem_gaussFiltration`: substitutions respect weights. If `χ` sends
  each variable `X i` to level `c i` of a multiplicative filtration `G` of an algebra, and
  `ψ X i - χ X i` lies higher, at level `c i + ε` for some `ε ≥ 0`, then `ψ` sends level `t` of
  the Gauss filtration to level `t` of `G`, and `ψ f - χ f` lies in level `t + ε`.
* `TauCeti.abs_weight_sub_le_of_not_dvd_coeff`: Gauss bounds for weights `c` and `-c` confine
  the weight of a coefficient not divisible by `w ^ k` to within `e + k - 1` of `t`.

## References

The original filtration definitions and substitution result are adapted from
`New.adicFiltration`, `New.gaussFiltration` and `New.algHom_sub_mem_of_mem_gaussFiltration`
in the file
`New/UpperBound/ElementaryDivisors/RootLemma.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
`TauCeti.coeff_polynomialAction_monomial_mem` adapts `New.symPowMatrix_mem` in the file
`New/UpperBound/ElementaryDivisors/FrobeniusFactors.lean` of grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

namespace TauCeti

open MvPolynomial Finsupp SetLike Nat

/-- For a ring element `w` and real `t`, the additive subgroup of elements divisible by `w` to the
power `⌈t⌉₊ = max(⌈t⌉, 0)`. -/
def adicFiltration {R : Type*} [Ring R] (w : R) (t : ℝ) : AddSubgroup R where
  carrier := {x : R | w ^ ⌈t⌉₊ ∣ x}
  add_mem' := Dvd.dvd.add
  zero_mem' := by simp
  neg_mem' := by simp

@[simp]
theorem mem_adicFiltration_iff {R : Type*} [Ring R] {w : R} {t : ℝ} {x : R} :
    x ∈ adicFiltration w t ↔ w ^ ⌈t⌉₊ ∣ x :=
  Iff.rfl

/-- The `w`-adic filtration is decreasing. -/
theorem antitone_adicFiltration {R : Type*} [Ring R] (w : R) : Antitone (adicFiltration w) :=
  fun _ _ hst _ hx ↦ (pow_dvd_pow w (ceil_mono hst)).trans hx

/-- An element lies in the level `t ≤ 0` of the `w`-adic filtration; more generally, it suffices
that `t ≤ 0` when the element is non-zero. -/
theorem mem_adicFiltration_of_nonpos {R : Type*} [Ring R] {w x : R} {t : ℝ}
    (h_nonpos : x ≠ 0 → t ≤ 0) :
    x ∈ adicFiltration w t := by
  by_cases hx : x = 0 <;> simp_all [ceil_eq_zero.2]

open scoped Classical in
/-- The adic norm at base `ρ` of `a` with respect to `w` in a monoid. It is `ρ` raised to
`multiplicity w a` if this multiplicity is finite, and zero if every power of `w` divides `a`. -/
noncomputable def adicNorm {R : Type*} [Monoid R] (w : R) (ρ : ℝ) (a : R) : ℝ :=
  if FiniteMultiplicity w a then ρ ^ multiplicity w a else 0

open scoped Classical in
/-- The adic norm is the corresponding power of the base for finite multiplicity,
and zero for infinite multiplicity. -/
theorem adicNorm_def {R : Type*} [Monoid R] (w : R) (ρ : ℝ) (a : R) :
    adicNorm w ρ a = if FiniteMultiplicity w a then ρ ^ multiplicity w a else 0 := (rfl)

/-- Zero has adic norm zero for every element `w` of a monoid with zero and real base `ρ`,
since every power of `w` divides zero. -/
@[simp] theorem adicNorm_zero {R : Type*} [MonoidWithZero R] (w : R) (ρ : ℝ) :
    adicNorm w ρ 0 = 0 := by
  have h : ¬FiniteMultiplicity w (0 : R) := emultiplicity_eq_top.mp (emultiplicity_zero_right w)
  rw [adicNorm_def, ite_eq_right h]

/-- The adic norm at a nonnegative base is nonnegative. -/
theorem adicNorm_nonneg {R : Type*} [Monoid R] (w : R) {ρ : ℝ} (hρ : 0 ≤ ρ) (a : R) :
    0 ≤ adicNorm w ρ a := by
  rw [adicNorm_def]
  split_ifs
  · exact pow_nonneg hρ _
  · exact le_rfl

/-- In a ring, negating the element preserves its adic norm. -/
@[simp] theorem adicNorm_neg {R : Type*} [Ring R] (w : R) (ρ : ℝ) (a : R) :
    adicNorm w ρ (-a) = adicNorm w ρ a := by
  rw [adicNorm_def, adicNorm_def]
  by_cases h : FiniteMultiplicity w a
  · rw [ite_eq_left h.neg, ite_eq_left h, multiplicity_neg]
  · have hneg : ¬FiniteMultiplicity w (-a) := fun h' ↦ h (FiniteMultiplicity.neg_iff.mp h')
    rw [ite_eq_right hneg, ite_eq_right h]

/-- For `0 < ρ < 1` in a monoid, divisibility by `w` to the truncated ceiling of the real level
`t` is equivalent to having adic norm at base `ρ` at most `ρ ^ t`. -/
theorem pow_ceil_dvd_iff_adicNorm_le {R : Type*} [Monoid R] {w a : R} {ρ t : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) : w ^ ⌈t⌉₊ ∣ a ↔ adicNorm w ρ a ≤ ρ ^ t := by
  rw [pow_dvd_iff_le_emultiplicity, adicNorm_def]
  by_cases h : FiniteMultiplicity w a
  · rw [ite_eq_left h, h.emultiplicity_eq_multiplicity, ENat.natCast_le_natCast]
    rw [← Real.rpow_natCast, Real.rpow_le_rpow_left_iff_of_base_lt_one hρ hρ₁, ← Nat.ceil_le]
  · rw [ite_eq_right h, emultiplicity_eq_top.mpr h]
    exact iff_of_true le_top (Real.rpow_nonneg hρ.le _)

/-- Over a ring, when `0 < ρ < 1`, membership in `w`-adic level `t` is equivalent to
having adic norm at base `ρ` at most `ρ ^ t`. -/
theorem mem_adicFiltration_iff_adicNorm_le {R : Type*} [Ring R] {w a : R} {ρ t : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) : a ∈ adicFiltration w t ↔ adicNorm w ρ a ≤ ρ ^ t :=
  mem_adicFiltration_iff.trans (pow_ceil_dvd_iff_adicNorm_le hρ hρ₁)

section Filtration

variable {σ : Type*} {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The `w`-adic filtration is multiplicative. -/
instance adicFiltration.gradedMonoid (w : R) : SetLike.GradedMonoid (adicFiltration w) where
  one_mem := by simp
  mul_mem s t x y hx hy :=
    calc w ^ ⌈s + t⌉₊ ∣ w ^ (⌈s⌉₊ + ⌈t⌉₊) := pow_dvd_pow w (ceil_add_le s t)
      _ ∣ x * y := by simpa [pow_add] using mul_dvd_mul hx hy

/-- The Gauss filtration: for additive subgroups `F t` of `R` and real weights `c` of the
variables, the additive group of polynomials whose coefficient at each `X ^ α` lies in
`F (t - c · α)`. -/
def gaussFiltration (F : ℝ → AddSubgroup R) (c : σ → ℝ) (t : ℝ) :
    AddSubgroup (MvPolynomial σ R) where
  carrier := {f : MvPolynomial σ R | ∀ α : σ →₀ ℕ, f.coeff α ∈ F (t - weight c α)}
  add_mem' hf hg α := by simpa using add_mem (hf α) (hg α)
  zero_mem' := by simp
  neg_mem' := by simp

variable {F : ℝ → AddSubgroup R} {c : σ → ℝ} {t : ℝ}

@[simp]
theorem mem_gaussFiltration_iff {f : MvPolynomial σ R} :
    f ∈ gaussFiltration F c t ↔ ∀ α : σ →₀ ℕ, f.coeff α ∈ F (t - weight c α) :=
  Iff.rfl

/-- The term `x X ^ α` lies in level `t` of the Gauss filtration if `x` lies in `F (t - c · α)`. -/
theorem monomial_mem_gaussFiltration {α : σ →₀ ℕ} {x : R} (hx : x ∈ F (t - weight c α)) :
    monomial α x ∈ gaussFiltration F c t := by
  classical
  intro β
  rw [coeff_monomial]
  split_ifs with h
  · exact h ▸ hx
  · exact zero_mem _

theorem C_mem_gaussFiltration {x : R} (hx : x ∈ F t) :
    (C x : MvPolynomial σ R) ∈ gaussFiltration F c t :=
  monomial_mem_gaussFiltration (by simpa)

/-- The Gauss filtration of a multiplicative filtration is multiplicative. -/
instance gaussFiltration.gradedMonoid [SetLike.GradedMonoid F] :
    SetLike.GradedMonoid (gaussFiltration F c) where
  one_mem := monomial_mem_gaussFiltration (by simpa using one_mem_graded F)
  mul_mem s t f g hf hg α := by
    classical
    -- The coefficient at `α` is a sum of products of coefficients at `β`, `γ` with `β + γ = α`.
    rw [coeff_mul]
    refine sum_mem fun (β, γ) hβγ ↦ ?_
    obtain rfl : β + γ = α := by simpa using hβγ
    simpa [add_sub_add_comm] using mul_mem_graded (hf β) (hg γ)

/-- The Gauss filtration of a decreasing filtration is decreasing. -/
theorem antitone_gaussFiltration (hF : Antitone F) : Antitone (gaussFiltration F c) :=
  fun _ _ hst _ hf α ↦ hF (sub_le_sub_right hst _) (hf α)

/-- **Substitutions respect weights.** Let `G` be a decreasing multiplicative filtration of the
`R`-algebra `A` such that the algebra map sends `F s` into `G s`, and let `f` lie in level `t` of
the Gauss filtration for `F` and the weights `c` of the variables. Let `χ`, `ψ` be substitutions
with `χ X i` in `G (c i)` and `ψ X i - χ X i` in `G (c i + ε)` for some `ε ≥ 0`. Then `ψ f` lies
in `G t` and `ψ f - χ f` in `G (t + ε)`. -/
theorem algHom_sub_mem_of_mem_gaussFiltration (χ : MvPolynomial σ R →ₐ[R] A)
    (G : ℝ → AddSubgroup A) [SetLike.GradedMonoid G] (hG : Antitone G)
    {f : MvPolynomial σ R} (hf : f ∈ gaussFiltration F c t)
    (hχ : ∀ i : σ, χ (X i) ∈ G (c i)) (ψ : MvPolynomial σ R →ₐ[R] A) {ε : ℝ} (hε : 0 ≤ ε)
    (hψ : ∀ i : σ, ψ (X i) - χ (X i) ∈ G (c i + ε))
    (hF : ∀ {s : ℝ} {x : R}, x ∈ F s → algebraMap R A x ∈ G s) :
    ψ f ∈ G t ∧ ψ f - χ f ∈ G (t + ε) := by
  classical
  -- Induction on `f`: degrees in the filtration add in products, so a gain of `ε` on one factor is
  -- a gain of `ε` on the product.
  induction f using induction_on'' generalizing t with
  | C x => simpa using hF (hf 0)
  | monomial_add α x f hα _ ih_f ih_monomial =>
    -- both summands lie in `gaussFiltration F c t`, since `α` is not in the support of `f`
    have h_monomial : monomial α x ∈ gaussFiltration F c t :=
      monomial_mem_gaussFiltration (by simpa [f.notMem_support_iff.1 hα] using hf α)
    have h_rest : f ∈ gaussFiltration F c t := (add_mem_cancel_left h_monomial).1 hf
    simpa [add_sub_add_comm, add_mem (ih_monomial h_monomial).1 (ih_f h_rest).1] using
      add_mem (ih_monomial h_monomial).2 (ih_f h_rest).2
  | mul_X p i ih =>
    have hp : p ∈ gaussFiltration F c (t - c i) := fun α ↦ by
      have h_level : t - c i - weight c α = t - weight c (α + .single i 1) := by
        simp [weight_single, sub_add_eq_sub_sub_swap]
      rw [h_level, ← coeff_mul_X α i p]
      exact hf _
    obtain ⟨hψp, h_diff⟩ : ψ p ∈ G (t - c i) ∧ ψ p - χ p ∈ G (t - c i + ε) := ih hp
    have hψX : ψ (X i) ∈ G (c i) := by simpa using add_mem (hχ i) (hG (by simpa) (hψ i))
    refine ⟨by simpa using mul_mem_graded hψp hψX, ?_⟩
    rw [show ψ (p * X i) - χ (p * X i) =
      (ψ p - χ p) * χ (X i) + ψ p * (ψ (X i) - χ (X i)) by simp [sub_mul, mul_sub]]
    exact add_mem (by simpa [add_right_comm _ ε] using mul_mem_graded h_diff (hχ i))
      (by simpa [← add_assoc] using mul_mem_graded hψp (hψ i))

/-- Bounds for opposite Gauss weights confine the weights of coefficients not divisible by
`w ^ k`. The loss is the common filtration error `e` plus the maximum allowed integral
coefficient order, `k - 1`. This adapts the two-sided divisibility argument of
`New.FrobeniusCycle.abs_defect_sub_copyWeight_le` in
[grh-lean, `FrobeniusFactors.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/FrobeniusFactors.lean). -/
theorem abs_weight_sub_le_of_not_dvd_coeff {w : R} {f : MvPolynomial σ R} {e : ℝ}
    (hpos : f ∈ gaussFiltration (adicFiltration w) c (t - e))
    (hneg : f ∈ gaussFiltration (adicFiltration w) (-c) (-t - e))
    {α : σ →₀ ℕ} {k : ℕ} (hk : ¬ w ^ k ∣ f.coeff α) :
    |weight c α - t| ≤ e + (k : ℝ) - 1 := by
  have bound {x : ℝ} (hx : f.coeff α ∈ adicFiltration w x) : x + 1 ≤ (k : ℝ) := by
    have hceil : ⌈x⌉₊ < k := lt_of_not_ge fun h ↦
      hk ((pow_dvd_pow w h).trans (mem_adicFiltration_iff.mp hx))
    have hcast : ((⌈x⌉₊ : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hceil
    linarith [Nat.le_ceil x]
  have h₁ := bound (mem_gaussFiltration_iff.mp hpos α)
  have h₂ := bound (mem_gaussFiltration_iff.mp hneg α)
  rw [weight_neg] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Filtration

/-- Over a commutative ring, for a real level `t`, real variable weights `c`, and a base
`0 < ρ < 1`, the level `t` of the `w`-adic Gauss filtration is the Gauss norm ball of bound
`ρ ^ t`. The norm uses the `w`-adic norm at base `ρ` for coefficients of the polynomial viewed
as a power series, and radius `ρ ^ c i` at each variable `i`. -/
theorem mem_gaussFiltration_iff_gaussNorm_le {σ R : Type*} [CommRing R] {w : R} {ρ t : ℝ}
    {c : σ → ℝ} {f : MvPolynomial σ R} (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    f ∈ gaussFiltration (adicFiltration w) c t ↔
      MvPowerSeries.gaussNorm (adicNorm w ρ) (fun i ↦ ρ ^ c i)
        (f : MvPowerSeries σ R) ≤ ρ ^ t := by
  have hbounded := MvPowerSeries.hasGaussNorm_of_finite_support (adicNorm w ρ)
    (fun i ↦ ρ ^ c i) (adicNorm_zero w ρ) (f : MvPowerSeries σ R)
    (by
      simp only [MvPolynomial.coeff_coe]
      rw [Finsupp.fun_support_eq, MvPolynomial.finsupp_support_eq_support]
      exact f.support.finite_toSet)
  have hterm (α : σ →₀ ℕ) :
      f.coeff α ∈ adicFiltration w (t - Finsupp.weight c α) ↔
        adicNorm w ρ (MvPowerSeries.coeff α (f : MvPowerSeries σ R)) *
          α.prod (fun i n ↦ (ρ ^ c i) ^ n) ≤ ρ ^ t := by
    rw [α.prod_rpow_eq_rpow_weight hρ c, MvPolynomial.coeff_coe,
      mem_adicFiltration_iff_adicNorm_le hρ hρ₁, Real.rpow_sub hρ,
      le_div_iff₀ (Real.rpow_pos_of_pos hρ _)]
  rw [mem_gaussFiltration_iff, MvPowerSeries.gaussNorm_le_iff hbounded]
  exact forall_congr' hterm

/-- A substitution preserving the weights of variables and the coefficient levels sends
level `t` of the Gauss filtration into level `t` of a multiplicative target family `G`.
The target need not be decreasing. -/
theorem _root_.AlgHom.mem_of_mem_gaussFiltration {σ R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (χ : MvPolynomial σ R →ₐ[R] A) (G : ℝ → AddSubgroup A) [SetLike.GradedMul G]
    {F : ℝ → AddSubgroup R} {c : σ → ℝ} {t : ℝ} {f : MvPolynomial σ R}
    (hf : f ∈ gaussFiltration F c t) (hχ : ∀ i : σ, χ (X i) ∈ G (c i))
    (hF : ∀ {s : ℝ} {x : R}, x ∈ F s → algebraMap R A x ∈ G s) : χ f ∈ G t := by
  -- A monomial contributes the sum of its coefficient level and its variable weights.
  have hmono (α : σ →₀ ℕ) {s : ℝ} {x : R} (hx : x ∈ F s) :
      χ (monomial α x) ∈ G (s + weight c α) := by
    induction α using Finsupp.induction with
    | zero => simpa [← C_apply] using hF hx
    | single_add i m α _ _ ih =>
      rw [add_comm (single i m) α, monomial_add_single, map_mul, map_pow, map_add, weight_single,
        ← add_assoc]
      have hpow (d : ℕ) : χ (monomial α x) * χ (X i) ^ d ∈ G (s + weight c α + d • c i) := by
        induction d with
        | zero => simpa using ih
        | succ d hd =>
          simpa only [pow_succ, succ_nsmul, add_assoc, mul_assoc] using mul_mem_graded hd (hχ i)
      exact hpow m
  conv in χ f => rw [f.as_sum, map_sum]
  exact sum_mem fun α _ ↦ by
    simpa only [sub_add_cancel] using hmono α (mem_gaussFiltration_iff.mp hf α)

/-- Let `G` be a multiplicative filtration of `S` indexed by `ℝ`, and let every entry in row `i` of
the square matrix `M` lie in `G (x i)`. Then the coefficient of `X ^ α` in the image of a monomial
under `polynomialAction M` lies in `G (weight x α)`: the image of `X j` is `∑ i, M i j • X i`, so
each variable `X i` of a monomial in the image carries the level `x i`. -/
theorem coeff_polynomialAction_monomial_mem {σ S : Type*} [Fintype σ] [CommRing S]
    (G : ℝ → AddSubgroup S) [SetLike.GradedMonoid G] {M : Matrix σ σ S} {x : σ → ℝ}
    (hM : ∀ i j, M i j ∈ G (x i)) (α β : σ →₀ ℕ) :
    (polynomialAction M (monomial β 1)).coeff α ∈ G (weight x α) := by
  -- With the weights `-x` of the variables, the image of each variable, hence of each monomial,
  -- lies at level `0` of the Gauss filtration over `G`.
  have hX (j : σ) : polynomialAction M (X j) ∈ gaussFiltration G (-x) 0 := by
    rw [polynomialAction_X]
    refine sum_mem fun i _ ↦ ?_
    rw [C_mul_X_eq_monomial]
    exact monomial_mem_gaussFiltration (by simpa [weight_single] using hM i j)
  have hmono : monomial β (1 : S) ∈ gaussFiltration G 0 0 :=
    monomial_mem_gaussFiltration (by simpa [weight_apply] using SetLike.one_mem_graded G)
  have h := (polynomialAction M).mem_of_mem_gaussFiltration
    (gaussFiltration G (-x)) hmono (fun j ↦ by simpa using hX j)
    fun hs ↦ by rw [MvPolynomial.algebraMap_eq]; exact C_mem_gaussFiltration hs
  simpa using (mem_gaussFiltration_iff.mp h) α

end TauCeti

open TauCeti MvPolynomial in
/-- A homogeneous polynomial of degree `n` whose coefficients are divisible by `w ^ a`
lies at Gauss level `a + n * b` if every variable occurring in it has weight at least `b`. -/
theorem MvPolynomial.IsHomogeneous.mem_gaussFiltration_of_dvd_coeff
    {σ R : Type*} [CommRing R] {p : MvPolynomial σ R} {n a : ℕ} (hp : p.IsHomogeneous n)
    {w : R} {c : σ → ℝ} {b : ℝ} (hc : ∀ i ∈ p.vars, b ≤ c i)
    (hw : ∀ α, w ^ a ∣ p.coeff α) :
    p ∈ gaussFiltration (adicFiltration w) c (a + n * b) := by
  classical
  refine mem_gaussFiltration_iff.mpr fun α ↦ ?_
  by_cases hα : α ∈ p.support
  · have hweight : (n : ℝ) * b ≤ Finsupp.weight c α := calc
      _ = ∑ i ∈ α.support, (α i : ℝ) * b := by
        rw [hp.degree_eq_sum_deg_support hα, Nat.cast_sum, Finset.sum_mul]
      _ ≤ _ := by
        rw [Finsupp.weight_apply, Finsupp.sum]
        exact Finset.sum_le_sum fun i hi ↦ by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hc i (support_subset_vars_of_mem_support hα hi))
            (Nat.cast_nonneg _)
    exact antitone_adicFiltration w (by linarith : (a : ℝ) + n * b - Finsupp.weight c α ≤ a)
      (mem_adicFiltration_iff.mpr (by simpa using hw α))
  · simp [notMem_support_iff.mp hα]
