/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.CompletedGenericField.Coordinate
public import TauCeti.RingTheory.Derivation.FormalFlow
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Etale.PowerSeries

/-!
# The generic Taylor map of the completed generic field

Let `E` be the completed generic field of an affine lift `A` over `R`, with generic local ring
`A_(π)`, and let `d / dx` be the coordinate derivation of `E` for a coordinate `x ∈ A_(π)` which
is formally étale over `R[X]`. In characteristic zero, the **generic Taylor map** of `E` is the
formal Taylor expansion

```text
τ : E → E⟦u⟧,   τ (a) = ∑ₙ ((d / dx)ⁿ a / n!) uⁿ,
```

the ring homomorphism `Derivation.formalTaylor` of `d / dx`. It is the expansion of functions of
the generic point around a generic point `t` of `E`, in the variable `u = X - t`; generic
differential equations are pulled back along it to the generic disc, where their solutions are
computed.

The point of this file is that the generic disc is bounded: when the uniformizer `π` comes from
the coefficient ring `R`, every coefficient of `τ (a)` has valuation at most that of `a`
(`TauCeti.AdicCompletion.valuation_coeff_formalTaylor_completedGenericFieldCoordinateDerivation_le`).
So `τ` takes values in the power series with bounded coefficients, and it does not increase the
Gauss valuation; together with `constantCoeff (τ a) = a` this says that `τ` preserves it. Dividing
by `n!` makes this a genuinely `p`-adic statement: `(d / dx)ⁿ` alone is divisible by `n!` on the
valuation ring, not merely integral.

The integrality comes from the formally étale coordinate. The substitution `p ↦ p (x + u)` on
`R[X]` extends to an `R`-algebra map `A_(π) → A_(π)⟦u⟧` with constant term the identity
(`Algebra.FormallyEtale.extendPowerSeries`), and after the inclusion into `E` it is the Taylor map
of `d / dx` by uniqueness
(`TauCeti.AdicCompletion.exists_formalTaylor_completedGenericFieldCoordinateDerivation_eq_map`).
So the divided derivatives of elements of `A_(π)` lie in `A_(π)`, and those of the completion
follow by approximation modulo a power of `π` that `n!` divides.

## Main results

* `TauCeti.AdicCompletion.exists_formalTaylor_completedGenericFieldCoordinateDerivation_eq_map`:
  on the generic local ring the generic Taylor map is the image of an integral Taylor map
  `A_(π) → A_(π)⟦u⟧`.
* `TauCeti.AdicCompletion.valuation_coeff_formalTaylor_completedGenericFieldCoordinateDerivation_le`:
  the coefficients of `τ (a)` have valuation at most that of `a`.

## References

* [N. Tsuzuki, *Minimal slope conjecture of F-isocrystals*](https://arxiv.org/abs/1910.03871v3),
  §3.1, pp. 10–11, and §3.3, p. 13.
-/

public section

open Polynomial
open scoped PowerSeries

namespace TauCeti.AdicCompletion

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (π : A) [(Ideal.span {π}).IsPrime] [IsNoetherianRing A] (hπ : π ∈ nonZeroDivisors A)
  [Algebra ℚ (completedGenericField π hπ)]

local notation "L" => genericLocalRing π
local notation "E" => completedGenericField π hπ
local notation "Ô" => completedGenericIntegers π

/-- On the generic local ring, the generic Taylor map of the coordinate derivation `d / dx` is the
image of an `R`-algebra map `A_(π) → A_(π)⟦u⟧` sending `x` to `x + u`, with constant term the
identity. In particular the divided derivatives `(d / dx)ⁿ a / n!` of elements `a` of `A_(π)` lie
in `A_(π)`. -/
theorem exists_formalTaylor_completedGenericFieldCoordinateDerivation_eq_map (x : L)
    (hx : (aeval (R := R) x).toRingHom.FormallyEtale) :
    ∃ θ : L →ₐ[R] L⟦X⟧, θ x = PowerSeries.C x + PowerSeries.X ∧
      (∀ a, PowerSeries.constantCoeff (θ a) = a) ∧
      ∀ a, (completedGenericFieldCoordinateDerivation π hπ x hx).formalTaylor (algebraMap L E a) =
        PowerSeries.map (algebraMap L E) (θ a) := by
  let D := completedGenericFieldCoordinateDerivation π hπ x hx
  let f := aeval (R := R) x
  let : Algebra R[X] L := f.toRingHom.toAlgebra
  have : IsScalarTower R R[X] L := .of_algebraMap_eq fun r ↦ (f.commutes r).symm
  have : Algebra.FormallyEtale R[X] L := hx
  have : IsScalarTower R L E := .to₁₂₄ R L Ô E
  have hX : algebraMap R[X] L X = x := aeval_X x
  -- The substitution `X ↦ x + u` deforms the structure map `R[X] → A_(π)`.
  let φ : R[X] →ₐ[R] L⟦X⟧ := aeval (PowerSeries.C x + PowerSeries.X)
  have hφ (p : R[X]) : PowerSeries.constantCoeff (φ p) = algebraMap R[X] L p := by
    have hc : PowerSeries.constantCoeff.comp (algebraMap R L⟦X⟧) = algebraMap R L :=
      RingHom.ext fun r ↦ by simp [PowerSeries.algebraMap_apply]
    simp only [φ, aeval_def, hom_eval₂, hc, map_add, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, add_zero, RingHom.algebraMap_toAlgebra, f,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  let θ := Algebra.FormallyEtale.extendPowerSeries φ hφ
  have hθx : θ x = PowerSeries.C x + PowerSeries.X := by
    have h := Algebra.FormallyEtale.extendPowerSeries_algebraMap φ hφ X
    rw [hX] at h
    simp [θ, h, φ]
  refine ⟨θ, hθx, Algebra.FormallyEtale.constantCoeff_extendPowerSeries φ hφ, fun a ↦ ?_⟩
  -- The Taylor map of `d / dx`, restricted to `A_(π)`, deforms the inclusion into `E` and
  -- agrees on `R[X]` with the image of `φ`; by uniqueness it is the image of `θ`.
  let g : L →ₐ[R] E⟦X⟧ := D.formalTaylor.comp (IsScalarTower.toAlgHom R L E)
  let j : L⟦X⟧ →ₐ[R] E⟦X⟧ := PowerSeries.mapAlgHom (IsScalarTower.toAlgHom R L E)
  have hgj : g.comp (IsScalarTower.toAlgHom R R[X] L) = j.comp φ := by
    refine Polynomial.algHom_ext ?_
    have hD : D (algebraMap L E x) = 1 := completedGenericFieldCoordinateDerivation_self π hπ x hx
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', hX, g, j, φ, aeval_X,
      PowerSeries.mapAlgHom_apply, map_add, PowerSeries.map_C, PowerSeries.map_X]
    exact D.formalTaylor_apply_of_apply_eq_one hD
  exact Algebra.FormallyEtale.apply_eq_map_extendPowerSeries φ hφ
    (fun p ↦ by simpa [j, PowerSeries.mapAlgHom_apply] using AlgHom.congr_fun hgj p)
    (fun a ↦ by simp [g]) a

include hπ in
/-- In characteristic zero, `n!` divides a power of the uniformizer in the completed generic
ring. -/
private theorem exists_factorial_mul_eq_pow (n : ℕ) :
    ∃ (k : ℕ) (w : Ô), (n.factorial : Ô) * w = algebraMap A Ô π ^ k := by
  have := isRegularLocalRing_completedGenericIntegers π hπ
  have := isDiscreteValuationRing_completedGenericIntegers π hπ
  have hN : (n.factorial : Ô) ≠ 0 := fun h ↦
    (map_ne_zero (algebraMap ℚ E)).mpr (Nat.cast_ne_zero.mpr n.factorial_ne_zero) (by
      rw [map_natCast, ← map_natCast (algebraMap Ô E), h, map_zero])
  obtain ⟨k, w, hw⟩ := IsDiscreteValuationRing.associated_pow_irreducible hN
    (irreducible_completedGenericIntegers π hπ)
  exact ⟨k, w, hw⟩

omit [IsNoetherianRing A] in
/-- Every element of the completed generic ring is congruent modulo `π ^ k` to the image of an
element of the generic local ring. -/
private theorem exists_eq_algebraMap_add_pow_mul (c : Ô) (k : ℕ) :
    ∃ (y : L) (c' : Ô), c = algebraMap L Ô y + algebraMap A Ô π ^ k * c' := by
  obtain ⟨y, hy⟩ := _root_.AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (fg_maximalIdeal_genericLocalRing π) k c
  rw [Ideal.map_pow, ← _root_.AdicCompletion.maximalIdeal_eq_map_of_fg
    (fg_maximalIdeal_genericLocalRing π), maximalIdeal_completedGenericIntegers,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hy
  obtain ⟨c', hc'⟩ := hy
  exact ⟨y, c', by rw [← hc', add_sub_cancel]⟩

/-- The generic Taylor map sends the valuation ring into power series over the valuation ring. -/
private theorem valuation_coeff_formalTaylor_le_one (x : L)
    (hx : (aeval (R := R) x).toRingHom.FormallyEtale) (ϖ : R) (hϖ : algebraMap R A ϖ = π)
    (n : ℕ) {a : E} (ha : Valued.v a ≤ 1) :
    Valued.v (PowerSeries.coeff n
      ((completedGenericFieldCoordinateDerivation π hπ x hx).formalTaylor a)) ≤ 1 := by
  let D := completedGenericFieldCoordinateDerivation π hπ x hx
  have hv := completedGenericField_integers π hπ
  have hint (b : Ô) : Valued.v (algebraMap Ô E b) ≤ 1 := hv.map_le_one b
  obtain ⟨c, rfl⟩ := hv.exists_of_le_one ha
  -- Write `c = y + π ^ k c'` with `y` in the generic local ring and `n! w = π ^ k`.
  obtain ⟨k, w, hw⟩ := exists_factorial_mul_eq_pow π hπ n
  obtain ⟨y, c', hc⟩ := exists_eq_algebraMap_add_pow_mul π c k
  obtain ⟨θ, -, -, hθ⟩ :=
    exists_formalTaylor_completedGenericFieldCoordinateDerivation_eq_map π hπ x hx
  -- The image `t ^ k` of `π ^ k` is a constant for `D`.
  let t := algebraMap A E π
  have hDt : D (t ^ k) = 0 := by
    rw [D.leibniz_pow, completedGenericField_derivation_uniformizer_eq_zero π hπ ϖ hϖ,
      smul_zero, smul_zero]
  have htk : t ^ k = algebraMap ℚ E n.factorial * algebraMap Ô E w := by
    rw [map_natCast, ← map_natCast (algebraMap Ô E), ← map_mul, hw, map_pow,
      ← IsScalarTower.algebraMap_apply]
  have hcE : algebraMap Ô E c = algebraMap L E y + t ^ k * algebraMap Ô E c' := by
    rw [hc, map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply A Ô E,
      ← IsScalarTower.algebraMap_apply L Ô E]
  -- The divided derivatives of `y` are integral, and those of `t ^ k c'` are `w` times the
  -- derivatives of `c'`, since `n!` divides `t ^ k`.
  have hsplit : PowerSeries.coeff n (D.formalTaylor (algebraMap Ô E c)) =
      algebraMap L E (PowerSeries.coeff n (θ y)) +
        algebraMap Ô E w * D^[n] (algebraMap Ô E c') := by
    have hy := congrArg (PowerSeries.coeff n) (hθ y)
    rw [PowerSeries.coeff_map, Derivation.coeff_formalTaylor] at hy
    rw [Derivation.coeff_formalTaylor, hcE, iterate_map_add,
      D.iterate_apply_mul_of_apply_eq_zero hDt]
    simp only [Algebra.smul_def] at hy ⊢
    rw [mul_add, ← hy, htk, ← mul_assoc, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]
  rw [hsplit]
  refine (Valued.v.map_add _ _).trans (max_le ?_ ?_)
  · rw [IsScalarTower.algebraMap_apply L Ô E]
    exact hint _
  · rw [map_mul]
    exact mul_le_one (hint w) (Set.MapsTo.iterate (s := {b : E | Valued.v b ≤ 1})
      (fun _ ↦ valuation_completedGenericFieldCoordinateDerivation_le_one π hπ x hx) n (hint c'))

open scoped WithZero in
/-- **The generic disc is bounded.** If the uniformizer comes from the coefficient ring, every
coefficient `(d / dx)ⁿ a / n!` of the generic Taylor expansion of `a` has valuation at most that of
`a`. So the generic Taylor map takes values in the power series with bounded coefficients, and
does not increase the Gauss valuation. -/
theorem valuation_coeff_formalTaylor_completedGenericFieldCoordinateDerivation_le (x : L)
    (hx : (aeval (R := R) x).toRingHom.FormallyEtale) (ϖ : R) (hϖ : algebraMap R A ϖ = π)
    (n : ℕ) (a : E) :
    Valued.v (PowerSeries.coeff n
      ((completedGenericFieldCoordinateDerivation π hπ x hx).formalTaylor a)) ≤ Valued.v a := by
  let D := completedGenericFieldCoordinateDerivation π hπ x hx
  let v : Valuation E ℤᵐ⁰ := Valued.v
  let t := algebraMap A E π
  have ht : v t = WithZero.exp (-1 : ℤ) := valuation_completedGenericField_algebraMap π hπ
  by_cases ha : a = 0
  · simp [ha]
  -- Divide by a power of the uniformizer with the same valuation as `a`; it is a constant.
  have hva : v a ≠ 0 := by simpa [v] using ha
  let m := -WithZero.log (v a)
  have hm : v (t ^ m) = v a := by
    rw [map_zpow₀, ht, ← WithZero.exp_zsmul]
    simpa [m] using WithZero.exp_log hva
  have hne : t ^ m ≠ 0 := fun hz ↦ hva (by simpa [hz] using hm.symm)
  have hDt : D (t ^ m) = 0 := by
    rw [D.leibniz_zpow, completedGenericField_derivation_uniformizer_eq_zero π hπ ϖ hϖ,
      smul_zero, smul_zero]
  have hb : v (a / t ^ m) ≤ 1 := by rw [map_div₀, hm, div_self hva]
  have hcoeff : PowerSeries.coeff n (D.formalTaylor a) =
      t ^ m * PowerSeries.coeff n (D.formalTaylor (a / t ^ m)) := by
    rw [Derivation.coeff_formalTaylor, Derivation.coeff_formalTaylor, ← mul_div_cancel₀ a hne,
      D.iterate_apply_mul_of_apply_eq_zero hDt, mul_div_cancel_left₀ _ hne, mul_smul_comm]
  calc
    v (PowerSeries.coeff n (D.formalTaylor a)) =
        v (t ^ m) * v (PowerSeries.coeff n (D.formalTaylor (a / t ^ m))) := by
      rw [hcoeff, map_mul]
    _ ≤ v a := hm ▸ mul_le_of_le_one_right zero_le
      (valuation_coeff_formalTaylor_le_one π hπ x hx ϖ hϖ n hb)

end TauCeti.AdicCompletion
