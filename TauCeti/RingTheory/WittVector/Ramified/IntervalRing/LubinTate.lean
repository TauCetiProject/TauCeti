/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Map

import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.RingTheory.Robba.Basic

/-!
# The Teichmüller series attached to the Lubin–Tate universal cover

Let `O` be a local ring with finite residue field of cardinality `q` and maximal ideal generated
by a nonzerodivisor `π`. Let `A` be a commutative `O`-algebra with `π = 0` and a
power-multiplicative ring seminorm `f`. For a family `x : ℤ → A` with `x (i + 1) ^ q = x i`
and `f (x 0) < 1`, take the series `∑ᵢ πⁱ [x i]` with Teichmüller representatives.

In Proposition II.2.2, Fargues and Scholze use this series to identify the Lubin–Tate
universal cover with the global sections of `O(1)` on the relative Fargues–Fontaine curve.
This file proves two results on annuli needed for that comparison. The global
isomorphism remains outside its scope.

* `IsPowMul.summable_zpow_mul_teichmuller_intervalRing`
  proves summability in the interval ring for positive exponents `r, s` and
  value `0 < c < 1` of `π`.
* `IsPowMul.intervalRingFrobenius_tsum_zpow_mul_teichmuller`
  gives the eigenvalue `π` under the Frobenius from `[q r, q s]` to `[r, s]`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition II.2.2, p. 60.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing Filter

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r s : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1)
  (hr : 0 < r) (hs : 0 < s)

local notation "q" => Nat.card (ResidueField O)
local notation "Wᵇ" => boundedSubalgebra (π := π) (f := f)
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ
local notation "B" => IntervalRing hpow hπ hc hr hs
local notation "τ" => MonoidHom.comp (RingHom.toMonoidHom (algebraMap Wᵇ B))
  (boundedTeichmuller _ _ hπ)
local notation "u" =>
  IsUnit.unit (Huber.IsPseudoUniformizer.isUnit
    (isPseudoUniformizer_algebraMap_self_intervalRing hpow hπ hc hr hs))

variable (x : ℤ → A)

/-- If `x (i + 1) ^ q = x i` for all `i` and `f (x 0) < 1`, the Teichmüller series
`∑ᵢ πⁱ [x i]` over `i : ℤ` is summable in the interval ring. -/
theorem _root_.IsPowMul.summable_zpow_mul_teichmuller_intervalRing
    (hx : ∀ i, x (i + 1) ^ q = x i) (hx₀ : f (x 0) < 1) :
    Summable fun i : ℤ ↦ ((u ^ i : Bˣ) : B) * τ (x i) := by
  have hq : 1 < q := Finite.one_lt_card
  have ht : ‖τ (x 0)‖ < 1 := by
    rw [MonoidHom.comp_apply, RingHom.coe_toMonoidHom, norm_teichmuller_intervalRing]
    exact max_lt (Real.rpow_lt_one (apply_nonneg f _) hx₀ hr)
      (Real.rpow_lt_one (apply_nonneg f _) hx₀ hs)
  have ha : (fun i ↦ τ (x i)) ∈ TauCeti.annularCoeff B 0 := by
    refine TauCeti.mem_annularCoeff_of_pow_eq (d := 1)
      (isPowMul_norm_intervalRing hpow hπ hc hr hs) hq ?_ ?_
    · intro i
      rw [← map_pow]
      simpa using congrArg τ (hx (i - 1))
    · intro j
      rw [Subsingleton.elim j 0]
      exact ht
  have hscale (y : B) : ‖u • y‖ = Units.mk0 c hc.1.ne' • ‖y‖ := by
    rw [Units.smul_def, Units.smul_def, smul_eq_mul, smul_eq_mul, IsUnit.unit_spec]
    exact norm_algebraMap_self_mul_intervalRing hpow hπ hc hr hs y
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (TauCeti.laurentConvergesAt_iff.mp
    (TauCeti.mem_annularCoeff.mp ha c hc.1 hc.1 hc.2)).congr' (Eventually.of_forall ?_)
  intro i
  have h := TauCeti.apply_zpow_smul (f := fun y : B ↦ ‖y‖) (a := u)
    (b := Units.mk0 c hc.1.ne') hscale i (τ (x i))
  rw [Units.smul_def, Units.smul_def, smul_eq_mul, smul_eq_mul, Units.val_zpow_eq_zpow_val] at h
  exact (mul_comm _ _).trans h.symm

local notation "hr'" => (mul_pos (Nat.cast_pos.mpr Nat.card_pos) hr : 0 < (q : ℝ) * r)
local notation "hs'" => (mul_pos (Nat.cast_pos.mpr Nat.card_pos) hs : 0 < (q : ℝ) * s)
local notation "B'" => IntervalRing hpow hπ hc hr' hs'
local notation "u'" =>
  IsUnit.unit (Huber.IsPseudoUniformizer.isUnit
    (isPseudoUniformizer_algebraMap_self_intervalRing hpow hπ hc hr' hs'))
local notation "τ'" => MonoidHom.comp (RingHom.toMonoidHom (algebraMap Wᵇ B'))
  (boundedTeichmuller _ _ hπ)

/-- The Frobenius on the rescaled interval sends the Teichmüller series to `π` times the
series on the original interval. -/
theorem _root_.IsPowMul.intervalRingFrobenius_tsum_zpow_mul_teichmuller
    (hx : ∀ i, x (i + 1) ^ q = x i) (hx₀ : f (x 0) < 1) :
    intervalRingFrobenius hpow hπ hc hr hs (∑' i : ℤ, ((u' ^ i : B'ˣ) : B') * τ' (x i)) =
      algebraMap O B π * ∑' i : ℤ, ((u ^ i : Bˣ) : B) * τ (x i) := by
  let g := intervalRingFrobenius hpow hπ hc hr hs
  have h := hpow.summable_zpow_mul_teichmuller_intervalRing hπ hc hr hs x hx hx₀
  rw [(hpow.summable_zpow_mul_teichmuller_intervalRing hπ hc hr' hs' x hx hx₀).map_tsum g
    continuous_intervalRingFrobenius, ← h.tsum_mul_left]
  refine (Equiv.addRight (1 : ℤ)).tsum_eq _ |>.symm.trans ?_
  refine tsum_congr fun i ↦ ?_
  rw [Equiv.coe_addRight, map_mul,
    Units.map_val_zpow (g := g) («u» := u') (v := u) (g.commutes π)]
  simp only [MonoidHom.comp_apply, RingHom.coe_toMonoidHom]
  rw [intervalRingFrobenius_algebraMap, boundedFrobenius_boundedTeichmuller, hx]
  rw [zpow_add, zpow_one, Units.val_mul, IsUnit.unit_spec]
  rw [mul_comm _ (algebraMap O B π), mul_assoc]

end TauCeti.RamifiedWittVector
