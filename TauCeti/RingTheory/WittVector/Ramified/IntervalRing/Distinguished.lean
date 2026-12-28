/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.Distinguished
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Basic

import TauCeti.Analysis.Normed.Ring.Lipschitz
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# Distinguished elements generate closed ideals in interval rings

Let `B_[r,s]` be the ring of functions on the relative period annulus with exponents in `[r, s]`
(`TauCeti.RamifiedWittVector.IntervalRing`), for an `O`-algebra `A` with `π = 0` and a
power-multiplicative ring seminorm `f`, and let `A⁺ ⊆ A` be a subalgebra on which `f ≤ 1`. Every
distinguished `ξ ∈ W(A⁺)` defines a *closed Cartier divisor* on the annulus: it is a nonzerodivisor
of `B_[r,s]`, and the ideal `(ξ)` is closed. This holds for all intervals `[r, s]`, and nothing is
assumed about the zeroth coordinate of `ξ`.

Indeed, multiplication by `ξ` satisfies `c ‖x‖ ≤ ‖ξ x‖`, where `c` is the value of `π`
(`TauCeti.RamifiedWittVector.IsDistinguished.mul_norm_le_intervalRing`). The Gauss norms are not
multiplicative in general, but `|ξ x|_ρ` is at least the first term `c f(ξ₁) ^ (ρ / q)` of `|ξ|_ρ`
times `|x|_ρ`, because `f` is multiplicative at the unit `ξ₁` of `A⁺`.

A distinguished element `ξ ∈ W(A⁺)` *has exponent `ρ`* if `ξ₀` is a unit of `A` at which `f` is
multiplicative, with `f(ξ₀) ^ ρ = c` (`TauCeti.RamifiedWittVector.IsDistinguishedAt`). So `[ξ₀]` and
`π` have the same absolute value at the exponent `ρ`, as they have in `W(A⁺) ⧸ (ξ)`, and the
divisor of `ξ` lies on the circle with exponent `ρ`: if `ρ ∉ [r, s]`, then `ξ` is a unit of
`B_[r,s]`. The Frobenius of `W(A⁺)` divides the exponent by `q`.

## Main definitions

* `TauCeti.RamifiedWittVector.toIntervalRing`: the map `W(A⁺) → B_[r,s]`.
* `TauCeti.RamifiedWittVector.IsDistinguishedAt`: distinguished elements of exponent `ρ`.

## Main results

* `TauCeti.RamifiedWittVector.min_gaussTerm_mul_norm_le_intervalRing`: a lower bound for `‖ξ x‖` for
  a bounded vector `ξ` such that `f` is multiplicative at one of its coordinates.
* `TauCeti.RamifiedWittVector.IsDistinguished.toIntervalRing_mem_nonZeroDivisors`,
  `TauCeti.RamifiedWittVector.IsDistinguished.isClosed_span_toIntervalRing`: a distinguished element
  defines a closed Cartier divisor.
* `TauCeti.RamifiedWittVector.isDistinguishedAt_teichmuller_add_algebraMap_mul_iff`: the elements
  `[a] + π u` of exponent `ρ`.
* `TauCeti.RamifiedWittVector.IsDistinguishedAt.frobenius`: the Frobenius divides the exponent
  by `q`.
* `TauCeti.RamifiedWittVector.IsDistinguishedAt.isUnit_toIntervalRing`: `ξ` is invertible on annuli
  which do not contain its exponent.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §II.1.
* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, §5.3 and §11.3, for closed
  Cartier divisors.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing UniformSpace TauCeti.Huber

variable {O : Type*} [CommRing O] {π : O} {A : Type*} [CommRing A] [Algebra O A]
  {A' : Subalgebra O A}

local notation "q" => Nat.card (ResidueField O)
local notation "W" => RamifiedWittVector π

/-! ### Distinguished elements of a given exponent -/

/-- **Distinguished elements of exponent `ρ`.** For a subalgebra `A'` of `A`, a real function `f` on
`A` and a value `c` of `π`, a distinguished element `ξ` of `W(A')` has exponent `ρ` if `ξ₀` is a
unit of `A` at which `f` is multiplicative, and `f(ξ₀) ^ ρ = c`. In other words, `[ξ₀]` and `π` have
the same Gauss norm for the exponent `ρ`. -/
structure IsDistinguishedAt (f : A → ℝ) (c ρ : ℝ) (ξ : RamifiedWittVector π A') : Prop where
  /-- `ξ` is distinguished. -/
  isDistinguished : ξ.IsDistinguished
  /-- `ξ₀` is a unit of `A`. -/
  isUnit_coeff_zero : IsUnit (ξ.coeff 0 : A)
  /-- `f` is multiplicative at `ξ₀`. -/
  map_coeff_zero_mul : ∀ a, f ((ξ.coeff 0 : A) * a) = f (ξ.coeff 0 : A) * f a
  /-- `[ξ₀]` and `π` have the same Gauss norm for the exponent `ρ`. -/
  map_coeff_zero_rpow : f (ξ.coeff 0 : A) ^ ρ = c

namespace IsDistinguishedAt

variable {f : A → ℝ} {c ρ : ℝ} {ξ : RamifiedWittVector π A'}

/-- If `c < 1` and `0 ≤ ρ`, then `ξ₀` is small. -/
theorem map_coeff_zero_lt_one (h : IsDistinguishedAt f c ρ ξ) (hc : c < 1) (hρ : 0 ≤ ρ) :
    f (ξ.coeff 0 : A) < 1 := by
  by_contra! hlt
  exact ((Real.one_le_rpow hlt hρ).trans_eq h.map_coeff_zero_rpow).not_gt hc

/-- If `f` is nonnegative, `0 < c` and `ρ ≠ 0`, then `f(ξ₀)` is positive. -/
theorem map_coeff_zero_pos (h : IsDistinguishedAt f c ρ ξ) (hf : ∀ a, 0 ≤ f a) (hc : 0 < c)
    (hρ : ρ ≠ 0) : 0 < f (ξ.coeff 0 : A) :=
  (hf _).lt_of_ne' fun h0 ↦
    hc.ne (by rw [← h.map_coeff_zero_rpow, h0, Real.zero_rpow hρ])

/-- If `0 ≤ f`, `f(ξ₀) ≤ 1` and `0 < c < 1`, then the exponent of `ξ` is positive. -/
theorem exponent_pos (h : IsDistinguishedAt f c ρ ξ) (hf : ∀ a, 0 ≤ f a)
    (h1 : f (ξ.coeff 0 : A) ≤ 1) (hc : c ∈ Set.Ioo 0 1) : 0 < ρ := by
  by_contra! hρ
  refine (h.map_coeff_zero_rpow.trans_lt hc.2).not_ge ?_
  rcases hρ.eq_or_lt with rfl | hρ
  · rw [Real.rpow_zero]
  · exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (h.map_coeff_zero_pos hf hc.1 hρ.ne) h1 hρ.le

/-- The zeroth coordinate of `ξ` is a nonzerodivisor of `A'`. -/
theorem coeff_zero_mem_nonZeroDivisors (h : IsDistinguishedAt f c ρ ξ) :
    ξ.coeff 0 ∈ nonZeroDivisors A' :=
  mem_nonZeroDivisors_iff_left.2 fun _ hx ↦ Subtype.ext <|
    h.isUnit_coeff_zero.mul_right_eq_zero.1 (congrArg Subtype.val hx)

/-- The exponent of `ξ` does not change when the subalgebra is enlarged. -/
theorem map_inclusion [IsLocalRing O] [Finite (ResidueField O)]
    [Fact (maximalIdeal O = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors O)] {A₁ : Subalgebra O A}
    (h : IsDistinguishedAt f c ρ ξ) (hle : A' ≤ A₁) :
    IsDistinguishedAt f c ρ (map (Subalgebra.inclusion hle) ξ) where
  isDistinguished := h.isDistinguished.map _
  isUnit_coeff_zero := by simpa using h.isUnit_coeff_zero
  map_coeff_zero_mul := by simpa using h.map_coeff_zero_mul
  map_coeff_zero_rpow := by simpa using h.map_coeff_zero_rpow

end IsDistinguishedAt

variable [IsLocalRing O] [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)]

/-- The elements `[a] + π u` with `u₀` a unit are distinguished of exponent `ρ` exactly when
`f(a) ^ ρ = c`, for a unit `a` of `A` at which `f` is multiplicative. For instance `[a] - π` has
exponent `1` if `c = f(a)`. -/
theorem isDistinguishedAt_teichmuller_add_algebraMap_mul_iff (hπ : algebraMap O A π = 0)
    {f : A → ℝ} {c ρ : ℝ} (a : A') (u : W A') :
    IsDistinguishedAt f c ρ (teichmuller a + algebraMap O (W A') π * u) ↔
      IsUnit (u.coeff 0) ∧ IsUnit (a : A) ∧ (∀ b, f (a * b) = f a * f b) ∧ f a ^ ρ = c := by
  have hπ' : algebraMap O A' π = 0 := Subtype.ext (by simpa using hπ)
  have h₀ : (teichmuller a + algebraMap O (W A') π * u).coeff 0 = a := by
    simp [hπ']
  rw [← isDistinguished_teichmuller_add_algebraMap_mul_iff hπ' a u]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₀ ▸ h₂, h₀ ▸ h₃, h₀ ▸ h₄⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₀.symm ▸ h₂, h₀.symm ▸ h₃, h₀.symm ▸ h₄⟩⟩

/-- **The Frobenius divides the exponent of a distinguished element by `q`.** -/
theorem IsDistinguishedAt.frobenius (hπ : algebraMap O A π = 0) {f : A → ℝ} {c ρ : ℝ} {ξ : W A'}
    (h : IsDistinguishedAt f c ρ ξ) (hf : 0 ≤ f (ξ.coeff 0 : A)) :
    IsDistinguishedAt f c (ρ / q) (frobenius ξ) := by
  have hπ' : algebraMap O A' π = 0 := Subtype.ext (by simpa using hπ)
  have h₀ : ((RamifiedWittVector.frobenius ξ).coeff 0 : A) = (ξ.coeff 0 : A) ^ q := by
    simp [coeff_frobenius_of_algebraMap_eq_zero hπ']
  have hmul := pow_mul_apply_eq_pow_mul f h.map_coeff_zero_mul
  have hq : f ((ξ.coeff 0 : A) ^ q) = f (ξ.coeff 0 : A) ^ q := by
    rw [← pow_sub_one_mul Nat.card_pos.ne', hmul, pow_sub_one_mul Nat.card_pos.ne']
  refine ⟨(isDistinguished_frobenius_iff hπ').2 h.isDistinguished, ?_, fun a ↦ ?_, ?_⟩
  · rw [h₀]
    exact h.isUnit_coeff_zero.pow _
  · rw [h₀, hmul, hq]
  · rw [h₀, hq, ← Real.rpow_natCast_mul hf,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Nat.card_pos.ne'), h.map_coeff_zero_rpow]

variable {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r s ρ : ℝ}
  {ξ : RamifiedWittVector π A'}

variable (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1) (hr : 0 < r)
  (hs : 0 < s) (hA' : ∀ a ∈ A', f a ≤ 1)

/-- The bounded ramified Witt vectors. -/
local notation "Wᵇ" => boundedSubalgebra (π := π) (f := f)
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ

local notation "B" => IntervalRing hpow hπ hc hr hs

/-! ### The map from integral Witt vectors to the interval ring -/

/-- **The map `W(A⁺) → B_[r,s]`** for a subalgebra `A⁺` of `{f ≤ 1}`, for instance the ring of
integral elements of a perfectoid Tate pair. -/
noncomputable def toIntervalRing : W A' →ₐ[O] B :=
  (IsScalarTower.toAlgHom O Wᵇ B).comp (mapBounded _ _ hπ hA')

theorem toIntervalRing_apply (x : W A') :
    toIntervalRing hpow hπ hc hr hs hA' x = algebraMap Wᵇ B (mapBounded _ _ hπ hA' x) :=
  (rfl)

@[simp]
theorem toIntervalRing_teichmuller (a : A') :
    toIntervalRing hpow hπ hc hr hs hA' (teichmuller a) =
      algebraMap Wᵇ B (boundedTeichmuller _ _ hπ (a : A)) := by
  rw [toIntervalRing_apply, mapBounded_teichmuller]

/-- The maps `W(A⁺) → B_[r,s]` for different subalgebras `A⁺` are compatible. -/
@[simp]
theorem toIntervalRing_map_inclusion {A₁ : Subalgebra O A} (hle : A₁ ≤ A')
    (x : RamifiedWittVector π A₁) :
    toIntervalRing hpow hπ hc hr hs hA' (map (Subalgebra.inclusion hle) x) =
      toIntervalRing hpow hπ hc hr hs (fun a ha ↦ hA' a (hle ha)) x := by
  rw [toIntervalRing_apply, toIntervalRing_apply]
  congr 1
  ext n
  simp

variable {hpow hπ hc hr hs hA'}

/-- The image of `W(A⁺)` lies in the unit ball of `B_[r,s]`. -/
theorem norm_toIntervalRing_le_one (x : W A') : ‖toIntervalRing hpow hπ hc hr hs hA' x‖ ≤ 1 := by
  rw [toIntervalRing_apply, ← isPowerBounded_iff_norm_le_one_intervalRing,
    ← mem_powerBoundedSubring]
  exact algebraMap_mapBounded_mem_powerBoundedSubring_intervalRing hpow hπ hc hr hs hA' x

/-- The image of `V ^ n x` in `B_[r,s]` has norm at most `c ^ n`. -/
theorem norm_toIntervalRing_verschiebung_pow_le (n : ℕ) (x : W A') :
    ‖toIntervalRing hpow hπ hc hr hs hA' ((verschiebung ^ n) x)‖ ≤ c ^ n := by
  have h {ρ : ℝ} (hρ : 0 < ρ) : gaussNorm f c ρ (map A'.val ((verschiebung ^ n) x)) ≤ c ^ n := by
    rw [map_verschiebung_pow, gaussNorm_verschiebung_pow hc.1.le hρ, gaussNorm_map]
    exact mul_le_of_le_one_right (pow_nonneg hc.1.le n) <|
      gaussNorm_le_one_of_forall_le_one (fun _ ↦ apply_nonneg f _)
        (fun a : A' ↦ hA' a a.property) hc.1.le hc.2.le (by positivity) x
  rw [toIntervalRing_apply, norm_algebraMap_intervalRing, coe_mapBounded]
  exact max_le (h hr) (h hs)

/-! ### Closed Cartier divisors -/

/-- **A lower bound for products in `B_[r,s]`.** If `f` is multiplicative at the coordinate `ξₘ` of
a bounded vector `ξ`, then multiplication by `ξ` is bounded below by the smaller of the two `m`-th
terms of the Gauss norms of `ξ` for the exponents `r` and `s`. -/
theorem min_gaussTerm_mul_norm_le_intervalRing (ξ : Wᵇ) {m : ℕ}
    (hm : ∀ a, f ((ξ : W A).coeff m * a) = f ((ξ : W A).coeff m) * f a) (x : B) :
    min (gaussTerm f c r (ξ : W A) m) (gaussTerm f c s (ξ : W A) m) * ‖x‖ ≤
      ‖algebraMap Wᵇ B ξ * x‖ := by
  have hW (y : Wᵇ) : min (gaussTerm f c r (ξ : W A) m) (gaussTerm f c s (ξ : W A) m) *
      ‖algebraMap Wᵇ B y‖ ≤ ‖algebraMap Wᵇ B ξ * algebraMap Wᵇ B y‖ := by
    have hbdd {ρ : ℝ} (hρ : 0 < ρ) : HasGaussNorm f c ρ (ξ : W A) :=
      hasGaussNorm_of_mem_boundedSubalgebra _ _ hπ ξ.property hc.1.le hc.2.le hρ.le
    have h {ρ : ℝ} (hρ : 0 < ρ) :=
      gaussTerm_mul_gaussNorm_le hpow hπ hc.1.le hc.2.le hρ.le (hbdd hρ) (y : W A) hm
    have h0 (ρ : ℝ) := gaussNorm_nonneg (c := c) (ρ := ρ) (apply_nonneg f) (y : W A)
    rw [← map_mul, norm_algebraMap_intervalRing, norm_algebraMap_intervalRing, Subalgebra.coe_mul,
      mul_max_of_nonneg _ _ (le_min (gaussTerm_nonneg (apply_nonneg f) hc.1.le _ _)
        (gaussTerm_nonneg (apply_nonneg f) hc.1.le _ _))]
    exact max_le_max ((mul_le_mul_of_nonneg_right (min_le_left _ _) (h0 r)).trans (h hr))
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (h0 s)).trans (h hs))
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x =>
    obtain ⟨n, y, hy⟩ := exists_algebraMap_self_pow_mul_coe_eq hpow hπ hc hr hs x
    refine le_of_mul_le_mul_left ?_ (pow_pos hc.1 n)
    rw [mul_left_comm, ← norm_algebraMap_self_pow_mul_intervalRing hpow hπ hc hr hs,
      ← norm_algebraMap_self_pow_mul_intervalRing hpow hπ hc hr hs, mul_left_comm, hy]
    exact hW y

/-- **Multiplication by a distinguished element `ξ` of `W(A⁺)` is bounded below by the value `c`
of `π`** on every interval ring. -/
theorem IsDistinguished.mul_norm_le_intervalRing (hξ : ξ.IsDistinguished) (x : B) :
    c * ‖x‖ ≤ ‖toIntervalRing hpow hπ hc hr hs hA' ξ * x‖ := by
  -- `f` is invariant under multiplication by the unit `ξ₁` of `A'`
  obtain ⟨u, hu⟩ := isDistinguished_iff.1 hξ
  have hle (v : A'ˣ) (a : A) : f ((v : A') * a) ≤ f a :=
    (map_mul_le_mul f _ _).trans (mul_le_of_le_one_left (apply_nonneg f a) (hA' _ v.val.property))
  have hmul (a : A) : f ((ξ.coeff 1 : A) * a) = f a := by
    rw [← hu]
    refine (hle u a).antisymm ?_
    simpa [← mul_assoc, ← Subalgebra.coe_mul] using hle u⁻¹ ((u : A') * a)
  have h1 : f (ξ.coeff 1 : A) = f 1 := by rw [← hmul 1, mul_one]
  rcases eq_or_ne (f 1) 0 with h0 | h0
  · -- then `f = 0` and `B_[r,s] = 0`
    have h : (1 : B) = 0 := by
      have h := norm_teichmuller_intervalRing hpow hπ hc hr hs 1
      rwa [map_one, map_one, h0, Real.zero_rpow hr.ne', Real.zero_rpow hs.ne', max_self,
        norm_eq_zero] at h
    rw [← one_mul x, h]
    simp
  · have h1' : f 1 = 1 := mul_left_cancel₀ h0 (by rw [← sq, ← hpow 1 one_le_two, one_pow, mul_one])
    simpa [gaussTerm_def, h1, h1', toIntervalRing_apply] using
      min_gaussTerm_mul_norm_le_intervalRing (hc := hc) (hr := hr) (hs := hs)
        (mapBounded _ _ hπ hA' ξ) (m := 1) (fun a ↦ by simp [hmul, h1, h1']) x

/-- Multiplication by a distinguished element is a closed embedding of `B_[r,s]` into itself. -/
theorem IsDistinguished.isClosedEmbedding_toIntervalRing_mul (hξ : ξ.IsDistinguished) :
    Topology.IsClosedEmbedding (toIntervalRing hpow hπ hc hr hs hA' ξ * ·) :=
  isClosedEmbedding_mul_left_of_bound hc.1 hξ.mul_norm_le_intervalRing

/-- **Distinguished elements are nonzerodivisors of `B_[r,s]`.** -/
theorem IsDistinguished.toIntervalRing_mem_nonZeroDivisors (hξ : ξ.IsDistinguished) :
    toIntervalRing hpow hπ hc hr hs hA' ξ ∈ nonZeroDivisors B :=
  mem_nonZeroDivisors_iff_left.2 fun _ hx ↦
    hξ.isClosedEmbedding_toIntervalRing_mul.injective (hx.trans (mul_zero _).symm)

/-- **Distinguished elements generate closed ideals of `B_[r,s]`.** So `ξ` defines a closed Cartier
divisor on the annulus. -/
theorem IsDistinguished.isClosed_span_toIntervalRing (hξ : ξ.IsDistinguished) :
    IsClosed (Ideal.span {toIntervalRing hpow hπ hc hr hs hA' ξ} : Set B) := by
  convert hξ.isClosedEmbedding_toIntervalRing_mul (hpow := hpow) (hπ := hπ) (hc := hc) (hr := hr)
    (hs := hs) (hA' := hA') |>.isClosed_range using 1
  ext x
  simp [Ideal.mem_span_singleton', mul_comm]

/-- If `x` is invertible with inverse `z` and `‖z y‖ < 1`, then `x + y` is a unit. -/
private theorem isUnit_add_of_mul_eq_one {x y z : B} (hxz : x * z = 1) (hy : ‖z * y‖ < 1) :
    IsUnit (x + y) :=
  NormedRing.isUnit_add_of_norm_inv_mul_lt_one (Units.mkOfMulEqOne x z hxz) hy

/-- If the exponent `ρ` of `ξ` is smaller than `r` and `s`, then `V [ξ₁]` is the dominant term of
`ξ = [ξ₀] + V [ξ₁] + V ^ 2 y`, and `ξ` is a unit. -/
private theorem IsDistinguishedAt.isUnit_toIntervalRing_of_lt (h : IsDistinguishedAt f c ρ ξ)
    (hρr : ρ < r) (hρs : ρ < s) : IsUnit (toIntervalRing hpow hπ hc hr hs hA' ξ) := by
  have hρ := h.exponent_pos (apply_nonneg f) (hA' _ (ξ.coeff 0).property) hc
  have h0 := h.map_coeff_zero_pos (apply_nonneg f) hc.1 hρ.ne'
  have h1 := h.map_coeff_zero_lt_one hc.2 hρ.le
  have hT : ‖toIntervalRing hpow hπ hc hr hs hA' (teichmuller (ξ.coeff 0))‖ < c := by
    rw [toIntervalRing_teichmuller, norm_teichmuller_intervalRing, ← h.map_coeff_zero_rpow]
    exact max_lt (Real.rpow_lt_rpow_of_exponent_gt h0 h1 hρr)
      (Real.rpow_lt_rpow_of_exponent_gt h0 h1 hρs)
  -- the inverse of `V [ξ₁]` is `V [ξ₁⁻¹] / π ^ 2`
  obtain ⟨p, hp⟩ := (isPseudoUniformizer_algebraMap_self_intervalRing hpow hπ hc hr hs
    ).isUnit.exists_right_inv
  obtain ⟨u, hu⟩ := isDistinguished_iff.1 h.isDistinguished
  have hV : verschiebung (teichmuller (ξ.coeff 1)) * verschiebung (teichmuller ((u⁻¹ : A'ˣ) : A')) =
      algebraMap O (W A') π ^ 2 := by
    have hπ' : algebraMap O A' π = 0 := Subtype.ext (by simpa using hπ)
    rw [verschiebung_mul_verschiebung, ← map_mul teichmuller, ← hu, u.mul_inv, map_one, sq,
      ← map_one RamifiedWittVector.frobenius, verschiebung_frobenius hπ', mul_one]
  rw [← sum_verschiebung_pow_teichmuller_add ξ 2, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_one, one_apply_eq_self, add_comm (teichmuller _), add_assoc, map_add]
  refine isUnit_add_of_mul_eq_one (z := p ^ 2 * toIntervalRing hpow hπ hc hr hs hA'
    (verschiebung (teichmuller ((u⁻¹ : A'ˣ) : A')))) ?_ ?_
  · rw [mul_left_comm, ← map_mul, hV, map_pow, AlgHom.commutes, ← mul_pow, mul_comm, hp, one_pow]
  · refine lt_of_mul_lt_mul_left ?_ (pow_pos hc.1 2).le
    rw [← norm_algebraMap_self_pow_mul_intervalRing hpow hπ hc hr hs, ← mul_assoc, ← mul_assoc,
      ← mul_pow, hp, one_pow, one_mul, mul_one, sq c]
    refine (norm_mul_le _ _).trans_lt (mul_lt_mul' ?_ ?_ (norm_nonneg _) hc.1)
    · simpa using norm_toIntervalRing_verschiebung_pow_le (hA' := hA') 1 (teichmuller _)
    · rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hT <|
        (norm_toIntervalRing_verschiebung_pow_le 2 _).trans_lt (pow_lt_self_of_lt_one₀ hc.1 hc.2
          one_lt_two))

/-- If the exponent `ρ` of `ξ` is larger than `r` and `s`, then `[ξ₀]` is the dominant term of
`ξ = [ξ₀] + V y`, and `ξ` is a unit. -/
private theorem IsDistinguishedAt.isUnit_toIntervalRing_of_gt (h : IsDistinguishedAt f c ρ ξ)
    (hrρ : r < ρ) (hsρ : s < ρ) : IsUnit (toIntervalRing hpow hπ hc hr hs hA' ξ) := by
  have hρ := h.exponent_pos (apply_nonneg f) (hA' _ (ξ.coeff 0).property) hc
  have h0 := h.map_coeff_zero_pos (apply_nonneg f) hc.1 hρ.ne'
  have h1 := h.map_coeff_zero_lt_one hc.2 hρ.le
  obtain ⟨b, hb⟩ := h.isUnit_coeff_zero.exists_right_inv
  have hfb : f b ≤ (f (ξ.coeff 0 : A))⁻¹ := by
    rw [← one_div, le_div_iff₀' h0, ← h.map_coeff_zero_mul, hb]
    exact hpow.map_one_le_one
  have hlt {σ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ) : f b ^ σ < c⁻¹ := by
    refine (Real.rpow_le_rpow (apply_nonneg f b) hfb hσ.le).trans_lt ?_
    rw [Real.inv_rpow h0.le, inv_lt_inv₀ (Real.rpow_pos_of_pos h0 σ) hc.1,
      ← h.map_coeff_zero_rpow]
    exact Real.rpow_lt_rpow_of_exponent_gt h0 h1 hσρ
  rw [← sum_verschiebung_pow_teichmuller_add ξ 1, Finset.sum_range_one, pow_zero,
    one_apply_eq_self, map_add]
  refine isUnit_add_of_mul_eq_one (z := algebraMap Wᵇ B (boundedTeichmuller _ _ hπ b)) ?_ ?_
  · rw [toIntervalRing_teichmuller, ← map_mul, ← map_mul, hb, map_one, map_one]
  · refine (norm_mul_le _ _).trans_lt <| (mul_le_mul_of_nonneg_left
      (norm_toIntervalRing_verschiebung_pow_le 1 _) (norm_nonneg _)).trans_lt ?_
    rw [pow_one, ← lt_div_iff₀ hc.1, one_div, norm_teichmuller_intervalRing]
    exact max_lt (hlt hr hrρ) (hlt hs hsρ)

/-- **The divisor of `ξ` lies on the circle whose exponent is that of `ξ`**: if `ξ` has exponent
`ρ ∉ [r, s]`, then `ξ` is a unit of `B_[r,s]`. The order of `r` and `s` does not matter. -/
theorem IsDistinguishedAt.isUnit_toIntervalRing (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∉ Set.uIcc r s) : IsUnit (toIntervalRing hpow hπ hc hr hs hA' ξ) := by
  rcases lt_or_ge ρ (min r s) with hlt | hge
  · exact h.isUnit_toIntervalRing_of_lt (hlt.trans_le (min_le_left r s))
      (hlt.trans_le (min_le_right r s))
  · have hgt : max r s < ρ := lt_of_not_ge fun hle ↦ hρ ⟨hge, hle⟩
    exact h.isUnit_toIntervalRing_of_gt ((le_max_left r s).trans_lt hgt)
      ((le_max_right r s).trans_lt hgt)

end TauCeti.RamifiedWittVector
