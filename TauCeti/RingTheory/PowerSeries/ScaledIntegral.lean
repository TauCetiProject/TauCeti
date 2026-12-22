/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.RingTheory.PowerSeries.Rescale
public import TauCeti.RingTheory.PowerSeries.SubringCoeff
public import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Subst.Inv

/-!
# Integral coefficient lattices of power series

Let `A → R` be an algebra over a commutative ring. A power series `f = ∑ aₙ Xⁿ` over `R` is
`A`-integral (`TauCeti.IntegralSeries A f`) when every coefficient `aₙ` lies in the image of `A`.
For `A = ℤ` and `R = ℚ` these are the series with integer coefficients; for `A` the integral
closure of `ℤ` in an algebraic coefficient field they are the series with algebraic-integer
coefficients.

The *integral lattice at scale `M`* (`TauCeti.scaledIntegralSeries A M`) consists of the series
`f` for which `f(M X)` is `A`-integral, that is `Mⁿ aₙ` lies in the image of `A` for every `n`.
It is the preimage of the image of `A⟦X⟧` under the native rescaling `PowerSeries.rescale M`,
hence a subring of `R⟦X⟧`. Rescaling never changes the constant coefficient, so a constant series
lies in this lattice exactly when its value is integral, whatever the scale.

A series `χ = X + a₂ X² + a₃ X³ + ⋯` tangent to the identity lies in the *tangent lattice at
scale `M`* (`TauCeti.TangentIntegralSeries A M χ`) when `Mⁿ⁻¹ aₙ` is integral for every `n ≥ 2`.
Over a field this says that the normalized rescaling `χ(M X) / M` is `A`-integral
(`TauCeti.tangentIntegralSeries_iff_integralSeries_inv_smul_rescale`). The tangent lattice is
stronger than the ordinary lattice at the same integral scale: `X + X² / 4` lies in the ordinary
lattice at scale `2`, and in the tangent lattice at scale `4` (and at its multiples) but not at
scale `2`.

Over a field the tangent lattice at a fixed scale is closed under composition and compositional
inversion, since normalized rescaling `χ ↦ χ(M X) / M` commutes with substitution and the
`A`-integral series without constant term are closed under substitution. Pulling back along a
series in the tangent lattice at scale `M` therefore preserves and reflects the integral lattice
at scale `M`. The integral lattice also controls roots: if `s(0) = 1` and `sᴺ` lies in the
lattice at scale `M`, then `s` lies in the lattice at scale `M N²`.

These lattices measure the denominators of the Taylor coefficients of arithmetic power series,
such as algebraic series and the inverse series of a normalized coordinate, in the arithmetic
algebraization theorems of Calegari, Dimitrov and Tang.

## Main definitions

* `TauCeti.IntegralSeries A f`: every coefficient of `f` lies in the image of `A`.
* `TauCeti.scaledIntegralSeries A M`: the subring of series `f` with `f(M X)` `A`-integral.
* `TauCeti.TangentIntegralSeries A M χ`: `χ = X + O(X²)` and `Mⁿ⁻¹ aₙ` is integral for `n ≥ 2`.

## Main results

* `PowerSeries.isIntegral_pow_mul_coeff_of_eq_X_mul_aeval`: if `u = X * R(X, u)` and
  `M ^ (i + 1)` times each coefficient of `X ^ i` in `R` is integral over `A`, then so is
  `Mⁿ * coeff n u`.
* `TauCeti.mem_scaledIntegralSeries_iff`: membership means integrality of every `Mⁿ aₙ`.
* `TauCeti.mem_scaledIntegralSeries_iff_rescale_mem_range_map`: membership means that
  `f(M X)` is the coefficientwise image of a power series over `A`.
* `TauCeti.scaledIntegralSeries_integralClosure`: when `A` is integrally closed in `R`, the
  lattice over `integralClosure A R` coincides with the `A`-integral lattice.
* `TauCeti.scaledIntegralSeries_one`: at scale one the lattice is the image of `A⟦X⟧`.
* `TauCeti.scaledIntegralSeries_le_of_dvd`: the lattice grows along divisibility of scales.
* `TauCeti.C_mem_scaledIntegralSeries_iff`: a constant lies in the lattice iff it is integral.
* `TauCeti.tangentIntegralSeries_iff_integralSeries_inv_smul_rescale`: the tangent lattice
  condition as integrality of `χ(M X) / M`.
* `TauCeti.TangentIntegralSeries.mem_scaledIntegralSeries`: the tangent lattice at an integral
  scale lies in the ordinary lattice at that scale.
* `TauCeti.tangentIntegralSeries_sq_of_mem_scaledIntegralSeries`: a series `X + O(X²)` in the
  integral lattice at an integral scale `M` lies in the tangent lattice at scale `M²`.
* `TauCeti.tangentIntegralSeries_X_mul_iff`: `X s` lies in the tangent lattice exactly when
  `s(0) = 1` and `s` lies in the integral lattice at the same scale.
* `TauCeti.IntegralSeries.subst`: integral series are closed under substitution.
* `TauCeti.IntegralSeries.substInvOfIsUnit`: the compositional inverse of an integral series
  with linear coefficient `1` is integral.
* `TauCeti.TangentIntegralSeries.subst`, `TauCeti.TangentIntegralSeries.of_subst_eq_X`: the
  tangent lattice at scale `M` is closed under composition and compositional inversion.
* `TauCeti.TangentIntegralSeries.substInvOfIsUnit`: the compositional inverse of a series in the
  tangent lattice at scale `M` lies in the same tangent lattice.
* `TauCeti.TangentIntegralSeries.subst_mem_scaledIntegralSeries_iff`: for `χ` in the tangent
  lattice at scale `M`, `f (χ)` lies in the integral lattice at scale `M` iff `f` does.
* `TauCeti.TangentIntegralSeries.mem_scaledIntegralSeries_of_integralSeries_subst`: if moreover
  `M` is integral and `f (χ)` is integral, then `f(M X)` is integral.
* `TauCeti.mem_scaledIntegralSeries_mul_sq_of_pow_mem`: if `s(0) = 1` and `sᴺ` lies in the
  integral lattice at scale `M`, then `s` lies in the integral lattice at scale `M N²`.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  (2025), §2.1, proof of Lemma 2.1.2.
-/

public section

namespace PowerSeries

/-- If `u = X * R(X, u)` and `M ^ (i + 1)` times every coefficient of `X ^ i` in `R` is integral
over `A`, then `Mⁿ * coeff n u` is integral over `A` for all `n`. -/
theorem isIntegral_pow_mul_coeff_of_eq_X_mul_aeval {A K : Type*} [CommRing A] [CommRing K]
    [Algebra A K] {u : K⟦X⟧}
    {R : Polynomial (Polynomial K)} (hu : u = X * Polynomial.aeval u R) (M : K)
    (hRM : ∀ j i, IsIntegral A (M ^ (i + 1) * (R.coeff j).coeff i)) (n : ℕ) :
    IsIntegral A (M ^ n * coeff n u) := by
  let R' : Polynomial (Polynomial K) := Polynomial.C (Polynomial.C (M : K)) *
    R.map (Polynomial.compRingHom (Polynomial.C (M : K) * Polynomial.X))
  have hrescale_coe (p : Polynomial K) :
      rescale (M : K) (p : K⟦X⟧) =
        ((p.comp (Polynomial.C (M : K) * Polynomial.X) : Polynomial K) : K⟦X⟧) := by
    ext k
    rw [coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_coe,
      Polynomial.comp_C_mul_X_coeff, mul_comm]
  have huM : rescale (M : K) u = X * Polynomial.aeval (rescale (M : K) u) R' := by
    have h := congrArg (rescale (M : K)) hu
    rw [map_mul, rescale_X, mul_assoc, mul_left_comm (C (M : K)) X] at h
    have heq : (rescale (M : K)).comp (algebraMap (Polynomial K) K⟦X⟧) =
        (algebraMap (Polynomial K) K⟦X⟧).comp
          (Polynomial.compRingHom (Polynomial.C (M : K) * Polynomial.X)) :=
      RingHom.ext fun p ↦ by simpa [algebraMap_polynomial_powerSeries] using hrescale_coe p
    conv_lhs => rw [h]
    rw [map_mul, Polynomial.aeval_C, algebraMap_polynomial_powerSeries, Polynomial.coe_C,
      Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, ← heq,
      ← Polynomial.hom_eval₂]
  have hR' : ∀ j i, (R'.coeff j).coeff i ∈ (integralClosure A K).toSubring := by
    intro j i
    rw [Subalgebra.mem_toSubring, mem_integralClosure_iff, Polynomial.coeff_C_mul,
      Polynomial.coeff_map, Polynomial.coe_compRingHom_apply, Polynomial.coeff_C_mul,
      Polynomial.comp_C_mul_X_coeff, mul_comm ((R.coeff j).coeff i), ← mul_assoc, ← pow_succ']
    exact hRM j i
  have hmem := coeff_mem_subring_of_eq_X_mul_aeval (R := (integralClosure A K).toSubring) huM hR' n
  rwa [Subalgebra.mem_toSubring, mem_integralClosure_iff, coeff_rescale] at hmem

end PowerSeries

namespace TauCeti

open PowerSeries

variable (A : Type*) {R : Type*} [CommRing A] [CommRing R] [Algebra A R]

/-- A power series over `R` is `A`-integral when each of its coefficients lies in the image of
`A`. For `A = ℤ` and `R = ℚ` these are the power series with integer coefficients. -/
def IntegralSeries (f : R⟦X⟧) : Prop :=
  ∀ n, coeff n f ∈ (algebraMap A R).range

/-- The integral lattice at scale `M`: the power series `f` over `R` for which `f(M X)` is
`A`-integral, that is, `Mⁿ * coeff n f` lies in the image of `A` for every `n`. It is the
preimage under `PowerSeries.rescale M` of the image of `A⟦X⟧`, hence a subring. -/
noncomputable def scaledIntegralSeries (M : R) : Subring R⟦X⟧ :=
  (map (algebraMap A R)).range.comap (rescale M)

/-- A power series `χ = X + a₂ X² + a₃ X³ + ⋯` tangent to the identity lies in the tangent
lattice at scale `M` when `Mⁿ⁻¹ aₙ` lies in the image of `A` for every `n ≥ 2`. Over a field
this says that `χ(M X) / M` is `A`-integral
(`TauCeti.tangentIntegralSeries_iff_integralSeries_inv_smul_rescale`). -/
structure TangentIntegralSeries (M : R) (χ : R⟦X⟧) : Prop where
  /-- The series has no constant term. -/
  coeff_zero : coeff 0 χ = 0
  /-- The linear coefficient of the series is `1`. -/
  coeff_one : coeff 1 χ = 1
  /-- Every coefficient of degree `n ≥ 2`, multiplied by `Mⁿ⁻¹`, is integral. -/
  pow_mul_coeff_mem : ∀ n, 2 ≤ n → M ^ (n - 1) * coeff n χ ∈ (algebraMap A R).range

variable {A}

/-! ### Integral series -/

/-- A power series is `A`-integral exactly when each coefficient lies in the image of `A`. -/
theorem integralSeries_iff {f : R⟦X⟧} :
    IntegralSeries A f ↔ ∀ n, coeff n f ∈ (algebraMap A R).range :=
  Iff.rfl

/-- A power series is `A`-integral exactly when it is the coefficientwise image of a power series
over `A`. -/
theorem integralSeries_iff_mem_range_map {f : R⟦X⟧} :
    IntegralSeries A f ↔ f ∈ (map (algebraMap A R)).range :=
  (mem_map_range _).symm

/-- The zero power series is `A`-integral. -/
@[simp]
theorem integralSeries_zero : IntegralSeries A (0 : R⟦X⟧) :=
  integralSeries_iff.mpr fun n ↦ by simp

/-- A power series is `ℤ`-integral exactly when all its coefficients are integers. -/
theorem integralSeries_int_iff {f : R⟦X⟧} :
    IntegralSeries ℤ f ↔ ∀ n, ∃ a : ℤ, (a : R) = coeff n f := by
  simp [integralSeries_iff]

/-! ### The integral lattice at scale `M` -/

/-- A power series lies in the integral lattice at scale `M` exactly when `f(M X)` is the
coefficientwise image of a power series over `A`. -/
theorem mem_scaledIntegralSeries_iff_rescale_mem_range_map {M : R} {f : R⟦X⟧} :
    f ∈ scaledIntegralSeries A M ↔ rescale M f ∈ (map (algebraMap A R)).range :=
  Iff.rfl

/-- A power series lies in the integral lattice at scale `M` exactly when `Mⁿ * coeff n f` is
integral for every `n`. -/
theorem mem_scaledIntegralSeries_iff {M : R} {f : R⟦X⟧} :
    f ∈ scaledIntegralSeries A M ↔ ∀ n, M ^ n * coeff n f ∈ (algebraMap A R).range := by
  simp only [mem_scaledIntegralSeries_iff_rescale_mem_range_map, mem_map_range, coeff_rescale]

/-- The rescaling `f(M X)` is `A`-integral exactly when `f` lies in the integral lattice at
scale `M`. -/
@[simp]
theorem integralSeries_rescale_iff {M : R} {f : R⟦X⟧} :
    IntegralSeries A (rescale M f) ↔ f ∈ scaledIntegralSeries A M := by
  simp [mem_scaledIntegralSeries_iff, integralSeries_iff]

/-- At scale `M`, a power series lies in the `ℤ`-integral lattice exactly when every `Mⁿ aₙ` is an
integer. -/
theorem mem_scaledIntegralSeries_int_iff {M : R} {f : R⟦X⟧} :
    f ∈ scaledIntegralSeries ℤ M ↔ ∀ n, ∃ a : ℤ, (a : R) = M ^ n * coeff n f := by
  simp [mem_scaledIntegralSeries_iff]

/-- At scale `M`, a power series lies in the lattice of algebraic integers exactly when every
`Mⁿ aₙ` is integral over `ℤ`. -/
theorem mem_scaledIntegralSeries_integralClosure_iff {M : R} {f : R⟦X⟧} :
    f ∈ scaledIntegralSeries (integralClosure ℤ R) M ↔ ∀ n, IsIntegral ℤ (M ^ n * coeff n f) := by
  simp [mem_scaledIntegralSeries_iff, mem_integralClosure_iff]

/-- If `A` is integrally closed in `R`, then the integral lattice over the integral closure of `A`
in `R` coincides with the `A`-integral lattice. -/
@[simp]
theorem scaledIntegralSeries_integralClosure [IsIntegrallyClosedIn A R] (M : R) :
    scaledIntegralSeries (integralClosure A R) M = scaledIntegralSeries A M := by
  ext f
  simp [mem_scaledIntegralSeries_iff, mem_integralClosure_iff, IsIntegrallyClosedIn.isIntegral_iff]

/-- At scale one the integral lattice is the image of the power series over `A`. -/
theorem scaledIntegralSeries_one :
    scaledIntegralSeries A (1 : R) = (map (algebraMap A R)).range := by
  ext f
  simp [mem_scaledIntegralSeries_iff_rescale_mem_range_map]

/-- The integral lattice at scale one consists of the `A`-integral power series. -/
@[simp]
theorem mem_scaledIntegralSeries_one {f : R⟦X⟧} :
    f ∈ scaledIntegralSeries A (1 : R) ↔ IntegralSeries A f := by
  rw [scaledIntegralSeries_one, integralSeries_iff_mem_range_map]

/-- Rescaling by `N` moves the lattice at scale `N * M` onto the lattice at scale `M`. -/
@[simp]
theorem rescale_mem_scaledIntegralSeries_iff {M N : R} {f : R⟦X⟧} :
    rescale N f ∈ scaledIntegralSeries A M ↔ f ∈ scaledIntegralSeries A (N * M) := by
  simp only [mem_scaledIntegralSeries_iff_rescale_mem_range_map, rescale_rescale]

/-- Multiplying the scale by an integral factor enlarges the integral lattice. -/
theorem scaledIntegralSeries_le_mul (M : R) (c : A) :
    scaledIntegralSeries A M ≤ scaledIntegralSeries A (M * algebraMap A R c) := by
  rintro f ⟨g, hg⟩
  exact ⟨rescale c g, by rw [← rescale_map, hg, rescale_rescale]⟩

/-- If `M` divides `N`, the integral lattice at scale `M` is contained in the one at scale `N`. -/
theorem scaledIntegralSeries_le_of_dvd {M N : ℕ} (h : M ∣ N) :
    scaledIntegralSeries A (M : R) ≤ scaledIntegralSeries A (N : R) := by
  obtain ⟨c, rfl⟩ := h
  simpa using scaledIntegralSeries_le_mul (A := A) (M : R) c

/-- A constant power series lies in the integral lattice at any scale exactly when its value is
integral: rescaling does not change the constant coefficient. -/
@[simp]
theorem C_mem_scaledIntegralSeries_iff {M a : R} :
    C a ∈ scaledIntegralSeries A M ↔ a ∈ (algebraMap A R).range := by
  rw [← integralSeries_rescale_iff, rescale_C]
  refine ⟨fun h ↦ by simpa using h 0, fun h n ↦ ?_⟩
  rw [coeff_C]
  split_ifs
  exacts [h, zero_mem _]

/-! ### The tangent lattice at scale `M` -/

/-- The identity series `X` lies in the tangent lattice at every scale. -/
theorem tangentIntegralSeries_X (M : R) : TangentIntegralSeries A M (X : R⟦X⟧) where
  coeff_zero := by simp
  coeff_one := by simp
  pow_mul_coeff_mem n hn := by
    simp [coeff_X, show n ≠ 1 by omega]

/-- Over a field, `χ` lies in the tangent lattice at scale `M` exactly when it is tangent to the
identity, `χ = X + O(X²)`, and its normalized rescaling `χ(M X) / M` is `A`-integral. At `M = 0`
both the lattice condition and the integrality condition hold trivially. -/
theorem tangentIntegralSeries_iff_integralSeries_inv_smul_rescale {K : Type*} [Field K]
    [Algebra A K] {M : K} {χ : K⟦X⟧} :
    TangentIntegralSeries A M χ ↔
      coeff 0 χ = 0 ∧ coeff 1 χ = 1 ∧ IntegralSeries A (M⁻¹ • rescale M χ) := by
  rcases eq_or_ne M 0 with rfl | hM
  · refine ⟨fun h ↦ ⟨h.coeff_zero, h.coeff_one, fun n ↦ by simp⟩,
      fun ⟨h₀, h₁, _⟩ ↦ ⟨h₀, h₁, fun n hn ↦ by simp [zero_pow (show n - 1 ≠ 0 by omega)]⟩⟩
  have hcoeff (n : ℕ) : coeff (n + 1) (M⁻¹ • rescale M χ) = M ^ n * coeff (n + 1) χ := by
    rw [coeff_smul, coeff_rescale, smul_eq_mul, pow_succ', mul_assoc, inv_mul_cancel_left₀ hM]
  refine ⟨fun h ↦ ⟨h.coeff_zero, h.coeff_one, fun n ↦ ?_⟩,
    fun ⟨h₀, h₁, h⟩ ↦ ⟨h₀, h₁, fun n hn ↦ ?_⟩⟩
  · rcases n with _ | _ | n
    · simp [h.coeff_zero]
    · simp [hcoeff, h.coeff_one]
    · simpa [hcoeff] using h.pow_mul_coeff_mem (n + 2) (by omega)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    simpa [hcoeff] using h (n + 1)

/-- A series in the tangent lattice at an integral scale `M` lies in the ordinary integral lattice
at scale `M`: `Mⁿ aₙ = M · Mⁿ⁻¹ aₙ`. -/
theorem TangentIntegralSeries.mem_scaledIntegralSeries {M : R} {χ : R⟦X⟧}
    (h : TangentIntegralSeries A M χ) (hM : M ∈ (algebraMap A R).range) :
    χ ∈ scaledIntegralSeries A M := by
  rw [mem_scaledIntegralSeries_iff]
  intro n
  rcases n with _ | _ | n
  · simp [h.coeff_zero]
  · simpa [h.coeff_one] using hM
  · have := mul_mem hM (h.pow_mul_coeff_mem (n + 2) (by omega))
    rwa [← mul_assoc, ← pow_succ'] at this

/-- Multiplying the scale by an integral factor preserves the tangent lattice condition. -/
theorem TangentIntegralSeries.mul_algebraMap {M : R} {χ : R⟦X⟧}
    (h : TangentIntegralSeries A M χ) (c : A) :
    TangentIntegralSeries A (M * algebraMap A R c) χ where
  coeff_zero := h.coeff_zero
  coeff_one := h.coeff_one
  pow_mul_coeff_mem n hn := by
    obtain ⟨b, hb⟩ := h.pow_mul_coeff_mem n hn
    exact ⟨c ^ (n - 1) * b, by rw [map_mul, map_pow, hb]; ring⟩

/-- If `M` divides `N`, the tangent lattice at scale `M` is contained in the one at scale `N`. -/
theorem TangentIntegralSeries.of_dvd {M N : ℕ} {χ : R⟦X⟧}
    (h : TangentIntegralSeries A (M : R) χ) (hMN : M ∣ N) :
    TangentIntegralSeries A (N : R) χ := by
  obtain ⟨c, rfl⟩ := hMN
  simpa using h.mul_algebraMap (c : A)

/-! ### Normalization and squaring of the scale -/

/-- A series without constant term and with linear coefficient `1` in the integral lattice at an
integral scale `M` lies in the tangent lattice at scale `M ^ 2`: `M²⁽ⁿ⁻¹⁾ aₙ = Mⁿ⁻² · Mⁿ aₙ`. -/
theorem tangentIntegralSeries_sq_of_mem_scaledIntegralSeries {M : R} {χ : R⟦X⟧}
    (h : χ ∈ scaledIntegralSeries A M) (hM : M ∈ (algebraMap A R).range) (h₀ : coeff 0 χ = 0)
    (h₁ : coeff 1 χ = 1) : TangentIntegralSeries A (M ^ 2) χ where
  coeff_zero := h₀
  coeff_one := h₁
  pow_mul_coeff_mem n hn := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := mul_mem (pow_mem hM n) (mem_scaledIntegralSeries_iff.mp h (n + 2))
    rwa [← mul_assoc, ← pow_add, show n + (n + 2) = 2 * (n + 2 - 1) by omega, pow_mul] at this

/-- `X * s` lies in the tangent lattice at scale `M` exactly when `s` has constant coefficient
`1` and lies in the integral lattice at scale `M`. -/
theorem tangentIntegralSeries_X_mul_iff {M : R} {s : R⟦X⟧} :
    TangentIntegralSeries A M (X * s) ↔
      constantCoeff s = 1 ∧ s ∈ scaledIntegralSeries A M := by
  rw [mem_scaledIntegralSeries_iff]
  refine ⟨fun h ↦ ⟨by simpa using h.coeff_one, fun n ↦ ?_⟩, fun ⟨h₁, h⟩ ↦ ⟨by simp, by simp [h₁],
    fun n hn ↦ ?_⟩⟩
  · rcases n with _ | n
    · rw [pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply,
        show constantCoeff s = 1 by simpa using h.coeff_one]
      exact one_mem _
    · simpa using h.pow_mul_coeff_mem (n + 2) (by omega)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    simpa using h n

/-! ### Substitution -/

/-- Substituting a substitutable `A`-integral series into an `A`-integral series gives an
`A`-integral series. -/
theorem IntegralSeries.subst {f g : R⟦X⟧} (hf : IntegralSeries A f) (hg : IntegralSeries A g)
    (hg₀ : HasSubst g) : IntegralSeries A (f.subst g) := by
  refine integralSeries_iff.mpr fun n ↦ ?_
  rw [coeff_def (s := Finsupp.single () n) (by simp)]
  refine coeff_subst_mem hg₀ (fun d ↦ ?_) (integralSeries_iff.mp hf) _
  rw [← coeff_def rfl]
  exact integralSeries_iff.mp hg _

/-- The compositional inverse construction `substInvOfIsUnit` of an `A`-integral series with
linear coefficient `1` is `A`-integral. When the series has no constant term, this is its
compositional inverse. -/
theorem IntegralSeries.substInvOfIsUnit {φ : R⟦X⟧} (hφ : IntegralSeries A φ)
    (h₁ : coeff 1 φ = 1) : IntegralSeries A (φ.substInvOfIsUnit (h₁ ▸ isUnit_one)) := by
  -- lift `φ` to a series over `A` with linear coefficient `1`
  obtain ⟨φA, hφA⟩ := integralSeries_iff_mem_range_map.mp hφ
  have h₁A : algebraMap A R (coeff 1 φA) = 1 := by simpa [← hφA] using h₁
  set φ' := φA - C (coeff 1 φA - 1) * X
  have hφ' : map (algebraMap A R) φ' = φ := by simp [φ', hφA, h₁A]
  have hφ'₁ : coeff 1 φ' = 1 := by simp [φ']
  rw [integralSeries_iff_mem_range_map]
  refine ⟨φ'.substInvOfIsUnit (hφ'₁ ▸ isUnit_one), ?_⟩
  rw [map_substInvOfIsUnit]
  exact substInvOfIsUnit_congr hφ' _ _

section Field

variable {K : Type*} [Field K] [Algebra A K] {M : K} {f χ ψ τ : K⟦X⟧}

/-- The tangent lattice at scale `M` is closed under composition. -/
theorem TangentIntegralSeries.subst (hχ : TangentIntegralSeries A M χ)
    (hψ : TangentIntegralSeries A M ψ) : TangentIntegralSeries A M (χ.subst ψ) := by
  rw [tangentIntegralSeries_iff_integralSeries_inv_smul_rescale] at hχ hψ ⊢
  obtain ⟨hχ₀, hχ₁, hχA⟩ := hχ
  obtain ⟨hψ₀, hψ₁, hψA⟩ := hψ
  rw [coeff_zero_eq_constantCoeff_apply] at hχ₀ hψ₀
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_subst_of_constantCoeff_zero' hψ₀, hχ₀,
      map_zero]
  · rw [coeff_one_subst hψ₀, hχ₁, hψ₁, map_one, one_mul]
  · rw [inv_smul_rescale_subst hψ₀]
    exact hχA.subst hψA ((HasSubst.of_constantCoeff_zero' hψ₀).smul_rescale M⁻¹ M)

/-- The tangent lattice at scale `M` is closed under compositional inversion: a right inverse
`τ` of `χ` for substitution, without constant term, lies in the tangent lattice at scale `M`
whenever `χ` does. -/
theorem TangentIntegralSeries.of_subst_eq_X (hχ : TangentIntegralSeries A M χ)
    (hτ : constantCoeff τ = 0) (h : χ.subst τ = X) : TangentIntegralSeries A M τ := by
  rw [tangentIntegralSeries_iff_integralSeries_inv_smul_rescale] at hχ ⊢
  obtain ⟨hχ₀, hχ₁, hχA⟩ := hχ
  have hτ₁ : coeff 1 τ = 1 := by
    simpa [coeff_one_subst hτ, hχ₁] using congrArg (coeff 1) h
  refine ⟨by rwa [coeff_zero_eq_constantCoeff_apply], hτ₁, ?_⟩
  rcases eq_or_ne M 0 with rfl | hM
  · rw [inv_zero, zero_smul]
    exact integralSeries_zero
  set φ := M⁻¹ • rescale M χ
  have hφ₀ : constantCoeff φ = 0 := by
    simp [φ, show constantCoeff χ = 0 by rwa [← coeff_zero_eq_constantCoeff_apply]]
  have hφ₁ : coeff 1 φ = 1 := by simp [φ, hχ₁, hM]
  have hsubst : φ.subst (M⁻¹ • rescale M τ) = X := by
    rw [← inv_smul_rescale_subst hτ, h]
    simp [← smul_eq_C_mul, hM]
  rw [eq_substInvOfIsUnit_of_subst_eq_X φ hφ₀ (hφ₁ ▸ isUnit_one)
    ((HasSubst.of_constantCoeff_zero' hτ).smul_rescale M⁻¹ M) hsubst]
  exact hχA.substInvOfIsUnit hφ₁

/-- The compositional inverse of a series in the tangent lattice at scale `M` lies in the same
tangent lattice. -/
theorem TangentIntegralSeries.substInvOfIsUnit (hχ : TangentIntegralSeries A M χ) :
    TangentIntegralSeries A M (χ.substInvOfIsUnit (hχ.coeff_one ▸ isUnit_one)) :=
  hχ.of_subst_eq_X (constantCoeff_substInvOfIsUnit χ _) (subst_substInvOfIsUnit_right χ
    (by rw [← coeff_zero_eq_constantCoeff_apply, hχ.coeff_zero]) _)

/-- A series in the tangent lattice at scale `M` maps the integral lattice at scale `M` into
itself under substitution: `f (χ) (M X) = f (M X) (M⁻¹ χ (M X))`. -/
theorem TangentIntegralSeries.subst_mem_scaledIntegralSeries (hχ : TangentIntegralSeries A M χ)
    (hf : f ∈ scaledIntegralSeries A M) : f.subst χ ∈ scaledIntegralSeries A M := by
  rw [tangentIntegralSeries_iff_integralSeries_inv_smul_rescale] at hχ
  obtain ⟨hχ₀, -, hχA⟩ := hχ
  rw [coeff_zero_eq_constantCoeff_apply] at hχ₀
  rw [← integralSeries_rescale_iff, rescale_subst_eq_subst_inv_smul_rescale hχ₀]
  exact (integralSeries_rescale_iff.mpr hf).subst hχA
    ((HasSubst.of_constantCoeff_zero' hχ₀).smul_rescale M⁻¹ M)

/-- **Pulling back the integral lattice along a tangent coordinate.** For `χ` in the tangent
lattice at scale `M`, a series `f` lies in the integral lattice at scale `M` exactly when `f (χ)`
does. -/
theorem TangentIntegralSeries.subst_mem_scaledIntegralSeries_iff
    (hχ : TangentIntegralSeries A M χ) :
    f.subst χ ∈ scaledIntegralSeries A M ↔ f ∈ scaledIntegralSeries A M := by
  refine ⟨fun h ↦ ?_, hχ.subst_mem_scaledIntegralSeries⟩
  have hχ₀ : constantCoeff χ = 0 := by rw [← coeff_zero_eq_constantCoeff_apply, hχ.coeff_zero]
  have hχu : IsUnit (coeff 1 χ) := hχ.coeff_one ▸ isUnit_one
  have := hχ.substInvOfIsUnit.subst_mem_scaledIntegralSeries h
  rwa [subst_comp_subst_apply (.of_constantCoeff_zero' hχ₀) (HasSubst.substInvOfIsUnit χ hχu),
    subst_substInvOfIsUnit_right χ hχ₀ hχu, X_subst] at this

/-- If `χ` lies in the tangent lattice at an integral scale `M` and `f (χ)` is `A`-integral, then
`f` lies in the integral lattice at scale `M`. -/
theorem TangentIntegralSeries.mem_scaledIntegralSeries_of_integralSeries_subst
    (hχ : TangentIntegralSeries A M χ) (hM : M ∈ (algebraMap A K).range)
    (hf : IntegralSeries A (f.subst χ)) : f ∈ scaledIntegralSeries A M := by
  obtain ⟨c, rfl⟩ := hM
  rw [← hχ.subst_mem_scaledIntegralSeries_iff]
  simpa using scaledIntegralSeries_le_mul (A := A) (1 : K) c (mem_scaledIntegralSeries_one.mpr hf)

end Field

/-! ### Roots of integral series -/

section CharZero

variable {K : Type*} [Field K] [CharZero K] [Algebra A K]

/-- The binomial expansion of `(N Y + 1)ᴺ` for `N = L + 1`, with the terms of degree `0` and `1`
in `Y` split off: `(N Y + 1)ᴺ = 1 + N² (Y + ∑_{i < L} Nⁱ (N choose (i + 2)) Y^(i + 2))`. -/
private theorem C_mul_add_one_pow {S : Type*} [CommRing S] (Y : S⟦X⟧) (L : ℕ) :
    (C ((L + 1 : ℕ) : S) * Y + 1) ^ (L + 1) = 1 + C (((L + 1 : ℕ) : S) ^ 2) * (Y +
      ∑ i ∈ Finset.range L, C (((L + 1 : ℕ) : S) ^ i * ((L + 1).choose (i + 2) : S)) *
        Y ^ (i + 2)) := by
  rw [add_pow, Finset.sum_range_succ', Finset.sum_range_succ', mul_add, Finset.mul_sum]
  simp only [one_pow, mul_one, pow_zero, zero_add, pow_one, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.cast_one, ← map_natCast (C (R := S)) (L + 1)]
  rw [add_comm _ (1 : S⟦X⟧), add_comm (∑ i ∈ _, _)]
  congr 2
  · rw [map_pow]
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_natCast (C (R := S)), mul_pow, map_mul, map_pow, map_pow]
    ring

/-- The case `M = 1` of `TauCeti.mem_scaledIntegralSeries_mul_sq_of_pow_mem`. Writing
`s (N² X) = 1 + N Y`, the binomial expansion of `(1 + N Y)ᴺ = 1 + N² H` with `H` integral gives
`Y + ∑_{k ≥ 2} (N choose k) Nᵏ⁻² Yᵏ = H`, which determines the coefficients of `Y` recursively
as integral elements. -/
private theorem mem_scaledIntegralSeries_sq_of_integralSeries_pow {s : K⟦X⟧} {N : ℕ}
    (hN : N ≠ 0) (hs : constantCoeff s = 1) (h : IntegralSeries A (s ^ N)) :
    s ∈ scaledIntegralSeries A ((N : K) ^ 2) := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hN)
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : K, ((L + 1 : ℕ) : K) = n₀ := ⟨_, rfl⟩
  have hn₀0 : n₀ ≠ 0 := hn₀ ▸ Nat.cast_ne_zero.mpr hN
  have hn₀R : n₀ ∈ (algebraMap A K).range := hn₀ ▸ natCast_mem _ _
  rw [hn₀, mem_scaledIntegralSeries_iff]
  obtain ⟨a, ha_def⟩ : ∃ a, rescale (n₀ ^ 2) s = a := ⟨_, rfl⟩
  obtain ⟨Y, hY_def⟩ : ∃ Y, C n₀⁻¹ * (a - 1) = Y := ⟨_, rfl⟩
  have ha : a = C n₀ * Y + 1 := by simp [← hY_def, ← mul_assoc, ← map_mul, hn₀0]
  have hY₀ : constantCoeff Y = 0 := by simp [← hY_def, ← ha_def, hs]
  -- `Y + ∑ᵢ Nⁱ (N choose (i + 2)) Y^(i + 2) = N⁻² (sᴺ (N² X) - 1)` is integral
  have hsum : ∀ n, coeff n (Y + ∑ i ∈ Finset.range L,
      C (n₀ ^ i * ((L + 1).choose (i + 2) : K)) * Y ^ (i + 2)) ∈ (algebraMap A K).range := by
    intro n
    have hexp := C_mul_add_one_pow Y L
    rw [hn₀, ← ha] at hexp
    have hinv : C (n₀ ^ 2)⁻¹ * C (n₀ ^ 2) = (1 : K⟦X⟧) := by
      rw [← map_mul]
      simp [hn₀0]
    rw [show Y + _ = C (n₀ ^ 2)⁻¹ * (a ^ (L + 1) - 1) by
      linear_combination -(C (n₀ ^ 2)⁻¹ * hexp) - (Y + ∑ i ∈ Finset.range L,
        C (n₀ ^ i * ((L + 1).choose (i + 2) : K)) * Y ^ (i + 2)) * hinv]
    obtain ⟨b, hb⟩ := integralSeries_iff.mp h n
    rw [coeff_C_mul, map_sub, ← ha_def, ← map_pow, coeff_rescale, ← hb, coeff_one]
    rcases n with _ | m
    · rw [coeff_zero_eq_constantCoeff_apply, map_pow, hs, one_pow] at hb
      rw [ite_eq_left rfl, pow_zero, one_mul, ← hb, sub_self, mul_zero]
      exact zero_mem _
    · convert mul_mem (pow_mem (pow_mem hn₀R 2) m) ⟨b, rfl⟩ using 1
      simp [pow_succ' (n₀ ^ 2) m, mul_assoc, hn₀0]
  have hY := coeff_mem_of_coeff_add_sum_C_mul_pow_mem hY₀
    (fun i _ ↦ mul_mem (pow_mem hn₀R i) (natCast_mem _ _)) hsum
  intro n
  rw [← coeff_rescale, ha_def, ha, map_add, coeff_C_mul, coeff_one]
  refine add_mem (mul_mem hn₀R (hY n)) ?_
  split_ifs
  exacts [one_mem _, zero_mem _]

/-- **Roots of integral series.** If `s` has constant coefficient `1` and `sᴺ` lies in the
integral lattice at scale `M` for some `N ≠ 0`, then `s` lies in the integral lattice at scale
`M N²`. For instance `√(1 + X)` has coefficients `binomial(1/2, n)`, and `4ⁿ binomial(1/2, n)` is an
integer. -/
theorem mem_scaledIntegralSeries_mul_sq_of_pow_mem {M : K} {s : K⟦X⟧} {N : ℕ} (hN : N ≠ 0)
    (hs : constantCoeff s = 1) (h : s ^ N ∈ scaledIntegralSeries A M) :
    s ∈ scaledIntegralSeries A (M * (N : K) ^ 2) := by
  rw [← rescale_mem_scaledIntegralSeries_iff]
  refine mem_scaledIntegralSeries_sq_of_integralSeries_pow hN ?_ ?_
  · rw [constantCoeff_rescale, hs]
  · rwa [← map_pow, integralSeries_rescale_iff]

end CharZero

/-! ### Examples -/

section Examples

private theorem not_exists_intCast_eq_half : ¬ ∃ a : ℤ, (a : ℚ) = 1 / 2 := by
  rintro ⟨a, ha⟩
  have h : ((2 * a : ℤ) : ℚ) = 1 := by push_cast; rw [ha]; norm_num
  have : 2 * a = 1 := by exact_mod_cast h
  omega

/-- `∑ (X / 2)ⁿ` lies in the integral lattice at scale `2`, but not at scale `1`. -/
example : mk (fun n ↦ (1 / 2 : ℚ) ^ n) ∈ scaledIntegralSeries ℤ (2 : ℚ) ∧
    mk (fun n ↦ (1 / 2 : ℚ) ^ n) ∉ scaledIntegralSeries ℤ (1 : ℚ) := by
  refine ⟨mem_scaledIntegralSeries_int_iff.mpr fun n ↦ ⟨1, by simp⟩, fun h ↦ ?_⟩
  obtain ⟨a, ha⟩ := mem_scaledIntegralSeries_int_iff.mp h 1
  exact not_exists_intCast_eq_half ⟨a, by simpa using ha⟩

/-- The constant series `1 / 2` lies in the integral lattice at no scale. -/
example (M : ℚ) : C (1 / 2 : ℚ) ∉ scaledIntegralSeries ℤ M := by
  rw [C_mem_scaledIntegralSeries_iff]
  simpa using not_exists_intCast_eq_half

/-- `1 + X / 2` lies in the integral lattice at scale `2`, with scaled coefficients `1, 1`, but
not at scale `1`. -/
example : 1 + C (1 / 2 : ℚ) * X ∈ scaledIntegralSeries ℤ (2 : ℚ) ∧
    1 + C (1 / 2 : ℚ) * X ∉ scaledIntegralSeries ℤ (1 : ℚ) := by
  refine ⟨mem_scaledIntegralSeries_int_iff.mpr fun n ↦ ?_, fun h ↦ ?_⟩
  · rcases n with _ | _ | n
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp [coeff_one]⟩
    · exact ⟨0, by simp [coeff_one]⟩
  · obtain ⟨a, ha⟩ := mem_scaledIntegralSeries_int_iff.mp h 1
    exact not_exists_intCast_eq_half ⟨a, by simpa [coeff_one] using ha⟩

/-- `X + X² / 4` lies in the ordinary integral lattice at scale `2`, and in the tangent lattice
at scale `4`, but not at scale `2`. -/
example : X + C (1 / 4 : ℚ) * X ^ 2 ∈ scaledIntegralSeries ℤ (2 : ℚ) ∧
    ¬ TangentIntegralSeries ℤ (2 : ℚ) (X + C (1 / 4 : ℚ) * X ^ 2) ∧
    TangentIntegralSeries ℤ (4 : ℚ) (X + C (1 / 4 : ℚ) * X ^ 2) := by
  refine ⟨mem_scaledIntegralSeries_int_iff.mpr fun n ↦ ?_, fun h ↦ ?_, ⟨?_, ?_, fun n hn ↦ ?_⟩⟩
  · rcases n with _ | _ | _ | n
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp [coeff_X_pow]⟩
    · exact ⟨1, by norm_num [coeff_X, coeff_X_pow]⟩
    · exact ⟨0, by simp [coeff_X, coeff_X_pow]⟩
  · obtain ⟨a, ha⟩ := h.pow_mul_coeff_mem 2 le_rfl
    exact not_exists_intCast_eq_half ⟨a, by norm_num [coeff_X, coeff_X_pow] at ha; linarith⟩
  · simp
  · simp [coeff_X_pow]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rcases n with _ | n
    · exact ⟨1, by norm_num [coeff_X, coeff_X_pow]⟩
    · exact ⟨0, by simp [coeff_X, coeff_X_pow]⟩

/-- `X + X²` has normalized scale-one coefficients `0, 1, 1, 0, …`, all integral. -/
example : TangentIntegralSeries ℤ (1 : ℚ) (X + X ^ 2) := by
  refine ⟨by simp, by simp [coeff_X_pow], fun n hn ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases n with _ | n
  · exact ⟨1, by simp [coeff_X, coeff_X_pow]⟩
  · exact ⟨0, by simp [coeff_X, coeff_X_pow]⟩

/-- `X / 2` is not tangent to the identity, so it lies in the tangent lattice at no scale. -/
example (M : ℚ) : ¬ TangentIntegralSeries ℤ M (C (1 / 2 : ℚ) * X) := fun h ↦ by
  simpa using h.coeff_one

end Examples

end TauCeti
