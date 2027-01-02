/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.Distinguished
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Basic

import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.Normed.Ring.Lipschitz
import TauCeti.Analysis.Normed.Ring.Quotient.Principal
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Normed.Unbundled.RingSeminorm.UnitClosedBall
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
multiplicative, with `f(ξ₀) ^ ρ = c` (`TauCeti.RamifiedWittVector.IsDistinguishedAt`). For `f` as
above and `ρ > 0`, the Gauss norm for the exponent `ρ` of `[ξ₀]` is therefore the value `c` of `π`.
The divisor of `ξ` lies on the circle with exponent `ρ`: if `ρ ∉ [r, s]`, then `ξ` is a unit of
`B_[r,s]`. The Frobenius of `W(A⁺)` divides the exponent by `q`.

## Main definitions

* `TauCeti.RamifiedWittVector.IsDistinguishedAt`: distinguished elements of exponent `ρ`.

## Main results

* `TauCeti.RamifiedWittVector.IsDistinguished.mul_norm_le_intervalRing`: `c ‖x‖ ≤ ‖ξ x‖`, for
  distinguished `ξ` over any algebra `R` whose image in `A` lies in `{f ≤ 1}`.
* `TauCeti.RamifiedWittVector.IsDistinguished.toIntervalRing_mem_nonZeroDivisors`,
  `TauCeti.RamifiedWittVector.IsDistinguished.isClosed_span_toIntervalRing`: a distinguished element
  defines a closed Cartier divisor.
* `TauCeti.RamifiedWittVector.isDistinguishedAt_teichmuller_add_algebraMap_mul_iff`: the elements
  `[a] + π u` of exponent `ρ`.
* `TauCeti.RamifiedWittVector.IsDistinguishedAt.exponent_unique`: the exponent is determined by `ξ`.
* `TauCeti.RamifiedWittVector.IsDistinguishedAt.pow_surjective`: if `A⁺` contains `{f < 1}` and
  every element of `A⁺` is an `n`-th power, then so is every element of `A`.
* `TauCeti.RamifiedWittVector.IsDistinguishedAt.mul_left`: if `ξ₀` lies in the Jacobson radical of
  `A⁺`, the exponent does not change when `ξ` is multiplied by a unit.
* `TauCeti.RamifiedWittVector.IsDistinguishedAt.frobenius`: the Frobenius divides the exponent
  by `q`, and `TauCeti.RamifiedWittVector.IsDistinguishedAt.frobenius_pow`: its `n`-th iterate
  divides the exponent by `qⁿ`.
* `TauCeti.RamifiedWittVector.IsDistinguishedAt.isUnit_toIntervalRing`: `ξ` is invertible on annuli
  which do not contain its exponent;
  `TauCeti.RamifiedWittVector.IsDistinguishedAt.isUnit_toIntervalRing_frobenius_pow` is the version
  for the iterates of the Frobenius.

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
unit of `A` at which `f` is multiplicative, and `f(ξ₀) ^ ρ = c`. If `f` is the seminorm of an
interval ring and `ρ > 0`, the last condition says that the Gauss norm of `[ξ₀]` for the exponent
`ρ` is the value `c` of `π`. -/
structure IsDistinguishedAt (f : A → ℝ) (c ρ : ℝ) (ξ : RamifiedWittVector π A') : Prop where
  /-- `ξ` is distinguished. -/
  isDistinguished : ξ.IsDistinguished
  /-- `ξ₀` is a unit of `A`. -/
  isUnit_coeff_zero : IsUnit (ξ.coeff 0 : A)
  /-- `f` is multiplicative at `ξ₀`. -/
  map_coeff_zero_mul : ∀ a, f ((ξ.coeff 0 : A) * a) = f (ξ.coeff 0 : A) * f a
  /-- The value of `f` at `ξ₀`, raised to the power `ρ`, is `c`. -/
  map_coeff_zero_rpow : f (ξ.coeff 0 : A) ^ ρ = c

namespace IsDistinguishedAt

variable {f : A → ℝ} {c ρ : ℝ} {ξ : RamifiedWittVector π A'}

/-- If `c < 1` and `0 ≤ ρ`, then `ξ₀` is small. -/
theorem map_coeff_zero_lt_one (h : IsDistinguishedAt f c ρ ξ) (hc : c < 1) (hρ : 0 ≤ ρ) :
    f (ξ.coeff 0 : A) < 1 := by
  by_contra! hlt
  exact ((Real.one_le_rpow hlt hρ).trans_eq h.map_coeff_zero_rpow).not_gt hc

/-- If `f(ξ₀)` is nonnegative, `0 < c` and `ρ ≠ 0`, then `f(ξ₀)` is positive. -/
theorem map_coeff_zero_pos (h : IsDistinguishedAt f c ρ ξ) (hf : 0 ≤ f (ξ.coeff 0 : A))
    (hc : 0 < c) (hρ : ρ ≠ 0) : 0 < f (ξ.coeff 0 : A) :=
  hf.lt_of_ne' fun h0 ↦
    hc.ne (by rw [← h.map_coeff_zero_rpow, h0, Real.zero_rpow hρ])

/-- If `0 ≤ f(ξ₀) ≤ 1` and `0 < c < 1`, then the exponent of `ξ` is positive. -/
theorem exponent_pos (h : IsDistinguishedAt f c ρ ξ) (hf : 0 ≤ f (ξ.coeff 0 : A))
    (h1 : f (ξ.coeff 0 : A) ≤ 1) (hc : c ∈ Set.Ioo 0 1) : 0 < ρ := by
  by_contra! hρ
  refine (h.map_coeff_zero_rpow.trans_lt hc.2).not_ge ?_
  rcases hρ.eq_or_lt with rfl | hρ
  · rw [Real.rpow_zero]
  · exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (h.map_coeff_zero_pos hf hc.1 hρ.ne) h1 hρ.le

/-- `f` is multiplicative on the positive powers of `ξ₀`. -/
theorem map_coeff_zero_pow (h : IsDistinguishedAt f c ρ ξ) {n : ℕ} (hn : n ≠ 0) :
    f ((ξ.coeff 0 : A) ^ n) = f (ξ.coeff 0 : A) ^ n := by
  rw [← pow_sub_one_mul hn, pow_mul_apply_eq_pow_mul f h.map_coeff_zero_mul, pow_sub_one_mul hn]

/-- **The exponent of `ξ` is unique** if `f(ξ₀)` is nonnegative, `0 < c` and `c ≠ 1`. -/
theorem exponent_unique {ρ' : ℝ} (h : IsDistinguishedAt f c ρ ξ) (h' : IsDistinguishedAt f c ρ' ξ)
    (hf : 0 ≤ f (ξ.coeff 0 : A)) (hc : 0 < c) (hc1 : c ≠ 1) : ρ = ρ' := by
  have hρ : ρ ≠ 0 := fun h0 ↦ hc1 (by rw [← h.map_coeff_zero_rpow, h0, Real.rpow_zero])
  have h1 : f (ξ.coeff 0 : A) ≠ 1 := fun h1 ↦
    hc1 (by rw [← h.map_coeff_zero_rpow, h1, Real.one_rpow])
  exact (Real.rpow_right_inj (h.map_coeff_zero_pos hf hc hρ) h1).1
    (h.map_coeff_zero_rpow.trans h'.map_coeff_zero_rpow.symm)

/-- The zeroth coordinate of `ξ` is a nonzerodivisor of `A'`. -/
theorem coeff_zero_mem_nonZeroDivisors (h : IsDistinguishedAt f c ρ ξ) :
    ξ.coeff 0 ∈ nonZeroDivisors A' :=
  mem_nonZeroDivisors_of_injective (f := A'.val) Subtype.val_injective
    h.isUnit_coeff_zero.mem_nonZeroDivisors

/-- If `c ≠ 1`, the subalgebra `A'` contains `{f < 1}` and every element of `A'` is an `n`-th power,
then so is every element of `A`. Indeed, `ξ₀` is the `n`-th power of a unit of `A`, and
multiplication by a power of `ξ₀` or of `ξ₀⁻¹` makes every element small. -/
theorem pow_surjective (h : IsDistinguishedAt f c ρ ξ) (hc : c ≠ 1)
    (hA'' : ∀ a, f a < 1 → a ∈ A') {n : ℕ} (hn : Function.Surjective fun a : A' ↦ a ^ n) :
    Function.Surjective fun a : A ↦ a ^ n := by
  intro a
  have hroot (b : A) (hb : b ∈ A') : ∃ z : A, z ^ n = b := by
    obtain ⟨z, hz⟩ := hn ⟨b, hb⟩
    exact ⟨z, congrArg Subtype.val hz⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · -- then `1 = 0` in `A`
    obtain ⟨b, hb⟩ := hroot 0 A'.zero_mem
    exact ⟨a, eq_of_zero_eq_one (by rw [← hb, pow_zero]) _ _⟩
  obtain ⟨z, hz⟩ := hroot _ (ξ.coeff 0).property
  obtain ⟨u, rfl⟩ := (isUnit_pow_iff hn0).1 (hz ▸ h.isUnit_coeff_zero)
  suffices H : ∃ v : Aˣ, f ((v : A) ^ n * a) < 1 by
    obtain ⟨v, hv⟩ := H
    obtain ⟨b, hb⟩ := hroot _ (hA'' _ hv)
    exact ⟨↑v⁻¹ * b, by simp only [mul_pow, hb, ← mul_assoc, ← Units.val_pow_eq_pow_val,
      ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one, one_mul]⟩
  have hmul (k : ℕ) (b : A) : f (((u : A) ^ n) ^ k * b) = f (ξ.coeff 0 : A) ^ k * f b := by
    rw [hz, pow_mul_apply_eq_pow_mul f h.map_coeff_zero_mul]
  rcases lt_trichotomy (f (ξ.coeff 0 : A)) 1 with hlt | heq | hgt
  · obtain ⟨k, hk⟩ := exists_mul_pow_lt (f a) hlt one_pos
    exact ⟨u ^ k, by rwa [Units.val_pow_eq_pow_val, pow_right_comm, hmul, mul_comm]⟩
  · exact absurd (h.map_coeff_zero_rpow.symm.trans (by rw [heq, Real.one_rpow])) hc
  · obtain ⟨k, hk⟩ := exists_mul_pow_lt (f a) (inv_lt_one_of_one_lt₀ hgt) one_pos
    refine ⟨(u ^ k)⁻¹, ?_⟩
    have hu : ((u : A) ^ n) ^ k * (((u ^ k)⁻¹ : Aˣ) ^ n * a) = a := by
      rw [← mul_assoc, pow_right_comm, ← mul_pow, ← Units.val_pow_eq_pow_val, Units.mul_inv,
        one_pow, one_mul]
    rwa [← hu, hmul, inv_pow, mul_comm, inv_mul_cancel_left₀ (pow_pos (one_pos.trans hgt) k).ne']
      at hk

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

/-- If `π = 0` in `A`, then `[a] + π u` is distinguished of exponent `ρ` exactly when `u₀` is a
unit, `a` is a unit of `A` at which `f` is multiplicative, and `f(a) ^ ρ = c`. For instance,
`[a] - π` has exponent `1` for such `a` if `c = f(a)`. -/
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

/-- **The Frobenius divides the exponent of a distinguished element by `q`**, if `π = 0` in `A` and
`f(ξ₀)` is nonnegative. -/
theorem IsDistinguishedAt.frobenius (hπ : algebraMap O A π = 0) {f : A → ℝ} {c ρ : ℝ} {ξ : W A'}
    (h : IsDistinguishedAt f c ρ ξ) (hf : 0 ≤ f (ξ.coeff 0 : A)) :
    IsDistinguishedAt f c (ρ / q) (frobenius ξ) := by
  have hπ' : algebraMap O A' π = 0 := Subtype.ext (by simpa using hπ)
  have h₀ : ((RamifiedWittVector.frobenius ξ).coeff 0 : A) = (ξ.coeff 0 : A) ^ q := by
    simp [coeff_frobenius_of_algebraMap_eq_zero hπ']
  have hmul := pow_mul_apply_eq_pow_mul f h.map_coeff_zero_mul
  have hq := h.map_coeff_zero_pow (n := q) Nat.card_pos.ne'
  refine ⟨(isDistinguished_frobenius_iff hπ').2 h.isDistinguished, ?_, fun a ↦ ?_, ?_⟩
  · rw [h₀]
    exact h.isUnit_coeff_zero.pow _
  · rw [h₀, hmul, hq]
  · rw [h₀, hq, ← Real.rpow_natCast_mul hf,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Nat.card_pos.ne'), h.map_coeff_zero_rpow]

/-- The `n`-th iterate of the Frobenius divides the exponent of a distinguished element by `qⁿ`, if
`π = 0` in `A` and `f(ξ₀)` is nonnegative. -/
theorem IsDistinguishedAt.frobenius_pow (hπ : algebraMap O A π = 0) {f : A → ℝ} {c ρ : ℝ} {ξ : W A'}
    (h : IsDistinguishedAt f c ρ ξ) (hf : 0 ≤ f (ξ.coeff 0 : A)) (n : ℕ) :
    IsDistinguishedAt f c (ρ / q ^ n) ((RamifiedWittVector.frobenius ^ n) ξ) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ (q : ℝ) n, ← div_div,
      pow_succ' (RamifiedWittVector.frobenius : W A' →ₐ[O] W A') n, AlgHom.mul_apply]
    refine ih.frobenius hπ ?_
    rw [coeff_frobenius_pow_of_algebraMap_eq_zero (Subtype.ext (by simpa using hπ)),
      Subalgebra.coe_pow, h.map_coeff_zero_pow (pow_pos Nat.card_pos n).ne']
    exact pow_nonneg hf _

/-- **Multiplication by a unit does not change the exponent.** Let `f` be nonnegative and
submultiplicative, for instance a ring seminorm, with `f ≤ 1` on `A'`. If `ξ` has exponent `ρ` and
`ξ₀` lies in the Jacobson radical of `A'`, then `y ξ` has exponent `ρ` for every unit `y` of
`W(A')`. -/
theorem IsDistinguishedAt.mul_left {F : Type*} [FunLike F A ℝ] [NonnegHomClass F A ℝ]
    [SubmultiplicativeHomClass F A ℝ] {f : F} {c ρ : ℝ} {ξ : W A'} (hA' : ∀ a ∈ A', f a ≤ 1)
    (h : IsDistinguishedAt f c ρ ξ) (hξ₀ : ξ.coeff 0 ∈ Ring.jacobson A') {y : W A'}
    (hy : IsUnit y) : IsDistinguishedAt f c ρ (y * ξ) := by
  have hy₀ : IsUnit (y.coeff 0) := ghostComponent_zero y ▸ hy.map (ghostComponent 0)
  have hmul := apply_mul_eq_of_isUnit hA' hy₀
  have h₀ : ((y * ξ).coeff 0 : A) = (y.coeff 0 : A) * (ξ.coeff 0 : A) := by
    rw [mul_coeff_zero, Subalgebra.coe_mul]
  exact {
    isDistinguished := (isDistinguished_mul_iff_isUnit_ghostComponent_one hξ₀ y).2
      ⟨hy.map _, h.isDistinguished⟩
    isUnit_coeff_zero := h₀ ▸ (hy₀.map A'.val).mul h.isUnit_coeff_zero
    map_coeff_zero_mul a := by rw [h₀, mul_assoc, hmul, hmul, h.map_coeff_zero_mul]
    map_coeff_zero_rpow := by rw [h₀, hmul, h.map_coeff_zero_rpow] }

variable {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r s ρ : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1) (hr : 0 < r) (hs : 0 < s)

/-- The bounded ramified Witt vectors. -/
local notation "Wᵇ" => boundedSubalgebra (π := π) (f := f)
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ

local notation "B" => IntervalRing hpow hπ hc hr hs

/-! ### Closed Cartier divisors -/

section CartierDivisor

variable {R : Type*} [CommRing R] [Algebra O R] [Algebra R A] [IsScalarTower O R A]
  (hR : ∀ a, f (algebraMap R A a) ≤ 1) {ξ : RamifiedWittVector π R}

/-- **Multiplication by a distinguished element `ξ` of `W_π(R)` is bounded below by the value `c`
of `π`** on every interval ring. Here `R` is any algebra whose image in `A` lies in `{f ≤ 1}`. -/
theorem IsDistinguished.mul_norm_le_intervalRing (hξ : ξ.IsDistinguished) (x : B) :
    c * ‖x‖ ≤ ‖toIntervalRing hpow hπ hc hr hs hR ξ * x‖ := by
  -- `f` is invariant under multiplication by the image of the unit `ξ₁` of `R`
  have hmul (a : A) : f (algebraMap R A (ξ.coeff 1) * a) = f a := by
    simpa only [RingHom.coe_rangeRestrict] using
      apply_mul_eq_of_isUnit (M := (algebraMap R A).range) (by rintro _ ⟨a, rfl⟩; exact hR a)
        ((isDistinguished_iff.1 hξ).map (algebraMap R A).rangeRestrict) a
  simpa using pow_mul_norm_le_toIntervalRing_mul hpow hπ hc hr hs hR (m := 1) hmul x

/-- Multiplication by a distinguished element is a closed embedding of `B_[r,s]` into itself. -/
theorem IsDistinguished.isClosedEmbedding_toIntervalRing_mul (hξ : ξ.IsDistinguished) :
    Topology.IsClosedEmbedding (toIntervalRing hpow hπ hc hr hs hR ξ * ·) :=
  isClosedEmbedding_mul_left_of_bound hc.1 <|
    hξ.mul_norm_le_intervalRing hpow hπ hc hr hs hR

/-- **Distinguished elements are nonzerodivisors of `B_[r,s]`.** -/
theorem IsDistinguished.toIntervalRing_mem_nonZeroDivisors (hξ : ξ.IsDistinguished) :
    toIntervalRing hpow hπ hc hr hs hR ξ ∈ nonZeroDivisors B :=
  isRegular_iff_mem_nonZeroDivisors.1 <| isRegular_of_bound hc.1 <|
    hξ.mul_norm_le_intervalRing hpow hπ hc hr hs hR

/-- **Distinguished elements generate closed ideals of `B_[r,s]`.** Since they are also
nonzerodivisors (`IsDistinguished.toIntervalRing_mem_nonZeroDivisors`), they define closed Cartier
divisors on the annulus. -/
theorem IsDistinguished.isClosed_span_toIntervalRing (hξ : ξ.IsDistinguished) :
    IsClosed (Ideal.span {toIntervalRing hpow hπ hc hr hs hR ξ} : Set B) :=
  isClosed_span_singleton_of_bound hc.1 <|
    hξ.mul_norm_le_intervalRing hpow hπ hc hr hs hR

end CartierDivisor

variable (hA' : ∀ a : A', f (algebraMap A' A a) ≤ 1) {ξ : RamifiedWittVector π A'}

/-- If the exponent `ρ` of `ξ` is smaller than `r` and `s`, then `ξ` is a unit of `B_[r,s]`. -/
private theorem IsDistinguishedAt.isUnit_toIntervalRing_of_lt (h : IsDistinguishedAt f c ρ ξ)
    (hρr : ρ < r) (hρs : ρ < s) : IsUnit (toIntervalRing hpow hπ hc hr hs hA' ξ) := by
  have hρ := h.exponent_pos (apply_nonneg f _) (by simpa using hA' (ξ.coeff 0)) hc
  have h0 := h.map_coeff_zero_pos (apply_nonneg f _) hc.1 hρ.ne'
  have h1 := h.map_coeff_zero_lt_one hc.2 hρ.le
  have hT : ‖toIntervalRing hpow hπ hc hr hs hA' (teichmuller (ξ.coeff 0))‖ < c := by
    rw [toIntervalRing_teichmuller, Subalgebra.algebraMap_apply,
      norm_teichmuller_intervalRing, ← h.map_coeff_zero_rpow]
    exact max_lt (Real.rpow_lt_rpow_of_exponent_gt h0 h1 hρr)
      (Real.rpow_lt_rpow_of_exponent_gt h0 h1 hρs)
  -- `V [ξ₁]` is the dominant term of `ξ = [ξ₀] + V [ξ₁] + V ^ 2 y`, and its inverse is
  -- `V [ξ₁⁻¹] / π ^ 2`
  obtain ⟨u, hu⟩ := isDistinguished_iff.1 h.isDistinguished
  have hV : verschiebung (teichmuller (ξ.coeff 1)) * verschiebung (teichmuller ((u⁻¹ : A'ˣ) : A')) =
      algebraMap O (W A') π ^ 2 := by
    rw [verschiebung_mul_verschiebung, ← map_mul teichmuller, ← hu, u.mul_inv, map_one,
      verschiebung_one (Subtype.ext (by simpa using hπ)), sq]
  let p := intervalRingUniformizer hpow hπ hc hr hs
  have hp : algebraMap O B π ^ 2 * (↑p⁻¹ : B) ^ 2 = 1 :=
    pow_mul_pow_eq_one 2 (by rw [← coe_intervalRingUniformizer hpow hπ hc hr hs, p.mul_inv])
  obtain ⟨y, hy⟩ : ∃ y, ξ = verschiebung (teichmuller (ξ.coeff 1)) +
      (teichmuller (ξ.coeff 0) + (verschiebung ^ 2) y) := by
    have h := sum_verschiebung_pow_teichmuller_add ξ 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, one_apply_eq_self] at h
    exact ⟨RamifiedWittVector.mk fun i ↦ ξ.coeff (2 + i), by linear_combination -h⟩
  have hz : toIntervalRing hpow hπ hc hr hs hA' (verschiebung (teichmuller (ξ.coeff 1))) *
      ((↑p⁻¹ : B) ^ 2 * toIntervalRing hpow hπ hc hr hs hA'
        (verschiebung (teichmuller ((u⁻¹ : A'ˣ) : A')))) = 1 := by
    replace hV := congrArg (toIntervalRing hpow hπ hc hr hs hA') hV
    simp only [map_mul, map_pow, AlgHom.commutes] at hV
    linear_combination (↑p⁻¹ : B) ^ 2 * hV + hp
  rw [hy, map_add]
  refine NormedRing.isUnit_add_of_norm_inv_mul_lt_one (.mk _ _ hz ((mul_comm _ _).trans hz)) ?_
  rw [Units.inv_mk, mul_assoc, norm_intervalRingUniformizer_inv_pow_mul,
    inv_mul_lt_one₀ (pow_pos hc.1 2), sq c]
  refine (norm_mul_le _ _).trans_lt (mul_lt_mul' ?_ ?_ (norm_nonneg _) hc.1)
  · simpa using norm_toIntervalRing_verschiebung_pow_le hpow hπ hc hr hs hA' 1 (teichmuller _)
  · rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hT <|
      (norm_toIntervalRing_verschiebung_pow_le hpow hπ hc hr hs hA' 2 _).trans_lt
        (pow_lt_self_of_lt_one₀ hc.1 hc.2 one_lt_two))

/-- If the exponent `ρ` of `ξ` is larger than `r` and `s`, then `ξ` is a unit of `B_[r,s]`. -/
private theorem IsDistinguishedAt.isUnit_toIntervalRing_of_gt (h : IsDistinguishedAt f c ρ ξ)
    (hrρ : r < ρ) (hsρ : s < ρ) : IsUnit (toIntervalRing hpow hπ hc hr hs hA' ξ) := by
  have hρ := h.exponent_pos (apply_nonneg f _) (by simpa using hA' (ξ.coeff 0)) hc
  have h0 := h.map_coeff_zero_pos (apply_nonneg f _) hc.1 hρ.ne'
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
  -- `[ξ₀]` is the dominant term of `ξ = [ξ₀] + V y`
  obtain ⟨y, hy⟩ : ∃ y, ξ = teichmuller (ξ.coeff 0) + (verschiebung ^ 1) y :=
    ⟨_, by simpa using (sum_verschiebung_pow_teichmuller_add ξ 1).symm⟩
  have hz : toIntervalRing hpow hπ hc hr hs hA' (teichmuller (ξ.coeff 0)) *
      algebraMap Wᵇ B (boundedTeichmuller _ _ hπ b) = 1 := by
    rw [toIntervalRing_teichmuller, Subalgebra.algebraMap_apply]
    simp only [← map_mul, hb, map_one]
  rw [hy, map_add]
  refine NormedRing.isUnit_add_of_norm_inv_mul_lt_one (.mk _ _ hz ((mul_comm _ _).trans hz)) ?_
  rw [Units.inv_mk]
  refine (norm_mul_le _ _).trans_lt <| (mul_le_mul_of_nonneg_left
    (norm_toIntervalRing_verschiebung_pow_le hpow hπ hc hr hs hA' 1 _)
      (norm_nonneg _)).trans_lt ?_
  rw [pow_one, ← lt_div_iff₀ hc.1, one_div, norm_teichmuller_intervalRing]
  exact max_lt (hlt hr hrρ) (hlt hs hsρ)

/-- **The divisor of `ξ` lies on the circle whose exponent is that of `ξ`**: if `ξ` has exponent
`ρ ∉ [r, s]`, then `ξ` is a unit of `B_[r,s]`. The order of `r` and `s` does not matter. -/
theorem IsDistinguishedAt.isUnit_toIntervalRing (h : IsDistinguishedAt f c ρ ξ)
    (hρ : ρ ∉ Set.uIcc r s) : IsUnit (toIntervalRing hpow hπ hc hr hs hA' ξ) := by
  rcases lt_or_ge ρ (min r s) with hlt | hge
  · exact h.isUnit_toIntervalRing_of_lt hpow hπ hc hr hs hA' (hlt.trans_le (min_le_left r s))
      (hlt.trans_le (min_le_right r s))
  · have hgt : max r s < ρ := lt_of_not_ge fun hle ↦ hρ ⟨hge, hle⟩
    exact h.isUnit_toIntervalRing_of_gt hpow hπ hc hr hs hA' ((le_max_left r s).trans_lt hgt)
      ((le_max_right r s).trans_lt hgt)

/-- If `y` is associated to a distinguished element of exponent `ρ`, then `φⁿ(y)` is a unit of
`B_[r,s]` for `ρ / qⁿ ∉ [r, s]`. -/
theorem IsDistinguishedAt.isUnit_toIntervalRing_frobenius_pow {y : W A'}
    (h : IsDistinguishedAt f c ρ ξ) (hy : Associated ξ y) {n : ℕ}
    (hn : ρ / q ^ n ∉ Set.uIcc r s) :
    IsUnit (toIntervalRing hpow hπ hc hr hs hA' ((RamifiedWittVector.frobenius ^ n) y)) :=
  ((hy.map (RamifiedWittVector.frobenius ^ n)).map _).isUnit <|
    (h.frobenius_pow hπ (apply_nonneg f _) n).isUnit_toIntervalRing hpow hπ hc hr hs hA' hn

end TauCeti.RamifiedWittVector
