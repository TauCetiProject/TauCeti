/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Eisenstein
import TauCeti.RingTheory.PowerSeries.Hensel

/-!
# Uniform denominators of tangent coordinates

Let `P ∈ ℚ⟦X⟧` be a nonconstant power series that is algebraic over `ℚ(X)`, for instance the
expansion at `0` of a nonconstant rational function regular at `0`. This file shows that there is
a positive integer `M`, depending only on `P`, such that every series `χ = X + O(X²)` along which
`P` pulls back to an integral series, `P (χ) ∈ ℤ⟦X⟧`, lies in the tangent lattice at scale `M`:
`χ (M X) / M ∈ X + X² ℤ⟦X⟧`. Consequently every `f ∈ ℚ⟦X⟧` with `f (χ) ∈ ℤ⟦X⟧` satisfies
`f (M X) ∈ ℤ⟦X⟧`, with `M` independent of `f` and of `χ`.

This is the uniform denominator bound behind the auxiliary functions of Calegari, Dimitrov and
Tang: arithmetic conditions are imposed along an arbitrary normalized coordinate `χ`, and the
bound converts them into geometric bounds on the denominators of the Taylor coefficients at `0`.

## Implementation notes

Write `P = P(0) + c Xᴺ u` with `N ≥ 1`, `c ≠ 0` and `u(0) = 1`, and let `ω = X u^{1/N}` be the
series tangent to the identity with `c ωᴺ = P - P(0)`. Then `ω` is algebraic over `ℚ(X)`, so
Eisenstein's theorem places it in the integral lattice at some scale `M₁`, hence in the tangent
lattice at scale `M₁²`, together with its compositional inverse. On the other side `ψ = ω (χ)`
satisfies `c ψᴺ = P (χ) - P(0)`, which is integral; writing `ψ = X s`, the series `sᴺ` lies in
the integral lattice at scale `c`, so `s` lies in the integral lattice at scale `c N²`
(`TauCeti.mem_scaledIntegralSeries_mul_sq_of_pow_mem`) and `ψ` in the tangent lattice at that
scale. Finally `χ = ω⁻¹ (ψ)`, and the tangent lattice is closed under composition, so
`M = M₁² |c| N²` works.

## Main results

* `TauCeti.exists_tangentIntegralSeries_of_integralSeries_subst`: a single positive integer `M`
  puts every normalized coordinate `χ` with `P (χ)` integral in the tangent lattice at scale `M`.
* `TauCeti.exists_mem_scaledIntegralSeries_of_integralSeries_subst`: for the same `M`, every
  `f` with `f (χ)` integral lies in the integral lattice at scale `M`.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), proof of Lemma 2.1.2, pp. 637–638.
-/

public section

open PowerSeries
open scoped LaurentSeries RatFunc

namespace TauCeti

/-- If `c ωᴺ = P - P(0)` with `ω = X + O(X²)` and `N ≠ 0`, then for every `χ = X + O(X²)` with
`P (χ)` integral, `c` is an integer `k` and `ω (χ)` lies in the tangent lattice at scale `|k| N²`.
-/
private theorem exists_tangentIntegralSeries_subst {P ω χ : ℚ⟦X⟧} {N : ℕ} {c : ℚ} (hN : N ≠ 0)
    (hω₀ : constantCoeff ω = 0) (hω₁ : coeff 1 ω = 1) (hωN : c • ω ^ N = P - C (constantCoeff P))
    (hχ₀ : constantCoeff χ = 0) (hχ₁ : coeff 1 χ = 1) (hP : IntegralSeries ℤ (P.subst χ)) :
    ∃ k : ℤ, (k : ℚ) = c ∧
      TangentIntegralSeries ℤ ((k.natAbs * N ^ 2 : ℕ) : ℚ) (ω.subst χ) := by
  have hχ : HasSubst χ := .of_constantCoeff_zero' hχ₀
  obtain ⟨χ₁, rfl⟩ := X_dvd_iff.mpr hχ₀
  obtain ⟨ω₁, rfl⟩ := X_dvd_iff.mpr hω₀
  have hχ₁₀ : constantCoeff χ₁ = 1 := by simpa using hχ₁
  have hω₁₀ : constantCoeff ω₁ = 1 := by simpa using hω₁
  -- `ω (χ) = X s` with `s (0) = 1`, and `c Xᴺ sᴺ = P (χ) - P(0)`
  set s := χ₁ * ω₁.subst (X * χ₁)
  have hψ : (X * ω₁).subst (X * χ₁) = X * s := by
    rw [subst_mul hχ, subst_X hχ]
    ring
  have hs₀ : constantCoeff s = 1 := by
    simp [s, hχ₁₀, constantCoeff_subst_of_constantCoeff_zero' hχ₀, hω₁₀]
  have hC : (C (constantCoeff P)).subst (X * χ₁) = C (constantCoeff P) := by
    rw [← algebraMap_eq, ← coe_substAlgHom hχ, AlgHom.commutes]
  have hsN : X ^ N * (c • s ^ N) = P.subst (X * χ₁) - C (constantCoeff P) := by
    have h := congrArg (subst (X * χ₁)) hωN
    rw [mul_smul_comm]
    rwa [subst_smul hχ, subst_pow hχ, hψ, subst_sub hχ, hC, mul_pow] at h
  -- `c sᴺ` is integral, so `c` is an integer `k` and `sᴺ` lies in the lattice at scale `c`
  have hint : IntegralSeries ℤ (c • s ^ N) := integralSeries_iff.mpr fun n ↦ by
    have h := congrArg (coeff (n + N)) hsN
    rw [coeff_X_pow_mul', ite_eq_left (Nat.le_add_left N n), Nat.add_sub_cancel, map_sub,
      coeff_C, ite_eq_right (by omega), sub_zero] at h
    rw [h]
    exact integralSeries_iff.mp hP _
  obtain ⟨k, hk⟩ := integralSeries_int_iff.mp hint 0
  have hkc : (k : ℚ) = c := by
    rw [hk, coeff_smul, coeff_zero_eq_constantCoeff_apply, map_pow, hs₀, one_pow, smul_eq_mul,
      mul_one]
  refine ⟨k, hkc, ?_⟩
  have hsc : s ^ N ∈ scaledIntegralSeries ℤ c := by
    rw [mem_scaledIntegralSeries_int_iff]
    rintro (_ | n)
    · exact ⟨1, by simp [hs₀]⟩
    · obtain ⟨b, hb⟩ := integralSeries_int_iff.mp hint (n + 1)
      rw [coeff_smul, smul_eq_mul] at hb
      refine ⟨k ^ n * b, ?_⟩
      push_cast
      rw [hb, hkc]
      ring
  have hsT : TangentIntegralSeries ℤ (c * (N : ℚ) ^ 2) (X * s) :=
    tangentIntegralSeries_X_mul_iff.mpr ⟨hs₀, mem_scaledIntegralSeries_mul_sq_of_pow_mem hN hs₀ hsc⟩
  have habs : ((k.natAbs : ℕ) : ℚ) = (k : ℚ) * (k.sign : ℚ) := by
    rw [← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, Int.cast_mul, mul_comm]
  rw [hψ]
  convert hsT.mul_algebraMap k.sign using 1
  rw [Nat.cast_mul, habs, ← hkc, algebraMap_int_eq, eq_intCast, Nat.cast_pow]
  ring

/-- **Uniform denominators of tangent coordinates.** Let `P ∈ ℚ⟦X⟧` be nonconstant and algebraic
over `ℚ(X)`. There is a positive integer `M` such that every `χ = X + O(X²)` with `P (χ)` integral
lies in the tangent lattice at scale `M`, that is, `χ (M X) / M ∈ X + X² ℤ⟦X⟧`. -/
theorem exists_tangentIntegralSeries_of_integralSeries_subst {P : ℚ⟦X⟧}
    (hP : IsAlgebraic ℚ⟮X⟯ (P : ℚ⸨X⸩)) (hP₀ : P ≠ C (constantCoeff P)) :
    ∃ M : ℕ, 0 < M ∧ ∀ χ : ℚ⟦X⟧, coeff 0 χ = 0 → coeff 1 χ = 1 →
      IntegralSeries ℤ (P.subst χ) → TangentIntegralSeries ℤ (M : ℚ) χ := by
  set D := P - C (constantCoeff P)
  have hD : D ≠ 0 := sub_ne_zero.mpr hP₀
  have hD₀ : constantCoeff D = 0 := by simp [D]
  have hN := toNat_order_ne_zero hD₀ hD
  obtain ⟨ω, hω₀, hω₁, hωN⟩ := exists_smul_pow_eq (Nat.cast_ne_zero.mpr hN)
  set N := D.order.toNat
  set c := constantCoeff D.divXPowOrder
  have hc : c ≠ 0 := constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hD
  -- `ω` is algebraic over `ℚ(X)`, so Eisenstein's theorem bounds its denominators
  have hCalg (a : ℚ) : IsAlgebraic ℚ⟮X⟯ ((C a : ℚ⟦X⟧) : ℚ⸨X⸩) := by
    rw [← Polynomial.coe_C, RatFunc.coe_coe]
    exact isAlgebraic_algebraMap _
  have hωalg : IsAlgebraic ℚ⟮X⟯ (ω : ℚ⸨X⸩) := by
    refine IsAlgebraic.of_pow (Nat.pos_of_ne_zero hN) ?_
    have h : ω ^ N = C c⁻¹ * D := by
      rw [← hωN, smul_eq_C_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    rw [← coe_pow, h, coe_mul, coe_sub]
    exact (hCalg _).mul (hP.sub (hCalg _))
  obtain ⟨M₁, hM₁, hωM⟩ := exists_pos_nat_mem_scaledIntegralSeries_rat hωalg ⟨0, by simp [hω₀]⟩
  have hωT : TangentIntegralSeries ℤ ((M₁ ^ 2 : ℕ) : ℚ) ω := by
    rw [Nat.cast_pow]
    exact tangentIntegralSeries_sq_of_mem_scaledIntegralSeries hωM ⟨M₁, by simp⟩
      (by rwa [coeff_zero_eq_constantCoeff_apply]) hω₁
  have hωu : IsUnit (coeff 1 ω) := hω₁ ▸ isUnit_one
  have hωinv := hωT.of_subst_eq_X (constantCoeff_substInvOfIsUnit ω hωu)
    (subst_substInvOfIsUnit_right ω hω₀ hωu)
  refine ⟨M₁ ^ 2 * c.num.natAbs * N ^ 2, Nat.pos_of_ne_zero (by simp [hM₁.ne', hc, hN]),
    fun χ hχ₀ hχ₁ hPχ ↦ ?_⟩
  have hχ₀' : constantCoeff χ = 0 := by rwa [← coeff_zero_eq_constantCoeff_apply]
  obtain ⟨k, hkc, hψ⟩ := exists_tangentIntegralSeries_subst hN hω₀ hω₁ hωN hχ₀' hχ₁ hPχ
  -- `χ = ω⁻¹ (ω (χ))`, a composite of two series in the tangent lattice at scale `M`
  have hχ : χ = (ω.substInvOfIsUnit hωu).subst (ω.subst χ) := by
    rw [← subst_comp_subst_apply (.of_constantCoeff_zero' hω₀) (.of_constantCoeff_zero' hχ₀'),
      subst_substInvOfIsUnit_left ω hω₀ hωu, subst_X (.of_constantCoeff_zero' hχ₀')]
  rw [hχ, ← hkc, Rat.num_intCast]
  exact (hωinv.of_dvd ⟨k.natAbs * N ^ 2, by ring⟩).subst (hψ.of_dvd ⟨M₁ ^ 2, by ring⟩)

/-- **Uniform denominators of integral pullbacks.** Let `P ∈ ℚ⟦X⟧` be nonconstant and algebraic
over `ℚ(X)`. There is a positive integer `M` such that for every `χ = X + O(X²)` with `P (χ)`
integral, every series `f` with `f (χ)` integral satisfies `f (M X) ∈ ℤ⟦X⟧`. -/
theorem exists_mem_scaledIntegralSeries_of_integralSeries_subst {P : ℚ⟦X⟧}
    (hP : IsAlgebraic ℚ⟮X⟯ (P : ℚ⸨X⸩)) (hP₀ : P ≠ C (constantCoeff P)) :
    ∃ M : ℕ, 0 < M ∧ ∀ χ : ℚ⟦X⟧, coeff 0 χ = 0 → coeff 1 χ = 1 →
      IntegralSeries ℤ (P.subst χ) → ∀ f : ℚ⟦X⟧, IntegralSeries ℤ (f.subst χ) →
        f ∈ scaledIntegralSeries ℤ (M : ℚ) := by
  obtain ⟨M, hM, h⟩ := exists_tangentIntegralSeries_of_integralSeries_subst hP hP₀
  exact ⟨M, hM, fun χ h₀ h₁ hPχ f hf ↦
    (h χ h₀ h₁ hPχ).mem_scaledIntegralSeries_of_integralSeries_subst ⟨M, by simp⟩ hf⟩

/-! ### Examples -/

/-- For `P = X` the hypothesis says that `χ` itself is integral, so `M = 1` works. -/
example {χ : ℚ⟦X⟧} (h₀ : coeff 0 χ = 0) (h₁ : coeff 1 χ = 1)
    (h : IntegralSeries ℤ ((X : ℚ⟦X⟧).subst χ)) : TangentIntegralSeries ℤ (1 : ℚ) χ := by
  rw [subst_X (.of_constantCoeff_zero' (by rwa [← coeff_zero_eq_constantCoeff_apply]))] at h
  rw [tangentIntegralSeries_iff_integralSeries_inv_smul_rescale]
  simpa [h₀, h₁] using h

end TauCeti
