/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU11.MatrixElement.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# The addition theorem for the boost matrix elements of `SU(1,1)`

The functions `𝔓^τ_{mn}(cosh t)` (`TauCeti.SU11.boostMatrixElement τ m n t`) are the matrix
elements of the principal series `T = TauCeti.SU11.principalSeries τ e` on the boosts, and
`D_{m'm}(g(α, t, γ)) = e^{i(m'α + mγ)} 𝔓^τ_{m'm}(cosh t)` in Euler angles
(`TauCeti.SU11.principalSeries_matrixElement_euler_eq`). The matrix of `T(gh)` is the product of
the matrices of `T(g)` and `T(h)` (`ContRepresentation.hasSum_matrixElement_mul`); at `g = b_{t₁}`
and `h = k_φ b_{t₂}` this is an identity among the functions `𝔓^τ`, the **addition theorem**:
if `b_{t₁} g(φ, t₂, 0) = g(α, t, γ)`, then for weights `m'`, `m` in `-e/2 + ℤ`
`Σ_k 𝔓^τ_{m'k}(cosh t₁) e^{ikφ} 𝔓^τ_{km}(cosh t₂) = e^{i(m'α + mγ)} 𝔓^τ_{m'm}(cosh t)`,
the sum over the weights `k ∈ -e/2 + ℤ`, where
`cosh t = cosh t₁ cosh t₂ + sinh t₁ sinh t₂ cos φ` (`TauCeti.SU11.cosh_of_boost_mul_euler`).
The identity holds for every complex degree `τ`.

At `m' = m = 0` the phase is `1`, and the addition theorem expresses the Legendre function
`P_τ(x) = 𝔓^τ_{00}(x)` at `x = cosh t₁ cosh t₂ + sinh t₁ sinh t₂ cos φ` as a Fourier series in `φ`.
At `φ = 0` the boosts compose, `b_{t₁} b_{t₂} = b_{t₁ + t₂}`, and at `t₂ = -t₁` they cancel, which
gives the matrix of `T(b_{t₁ + t₂})` and the inverse matrix of `T(b_t)`.

## Main results

* `TauCeti.SU11.hasSum_boostMatrixElement_addition`: the addition theorem.
* `TauCeti.SU11.hasSum_boostMatrixElement_zero_zero_addition`: at `m' = m = 0`,
  `𝔓^τ_{00}(x) = Σ_k e^{ikφ} 𝔓^τ_{0k}(cosh t₁) 𝔓^τ_{k0}(cosh t₂)`.
* `TauCeti.SU11.hasSum_boostMatrixElement_add`: at `φ = 0`,
  `Σ_k 𝔓^τ_{m'k}(cosh t₁) 𝔓^τ_{km}(cosh t₂) = 𝔓^τ_{m'm}(cosh (t₁ + t₂))`.
* `TauCeti.SU11.hasSum_boostMatrixElement_mul_boostMatrixElement_neg`: the inverse,
  `Σ_k 𝔓^τ_{m'k}(cosh t) 𝔓^τ_{km}(cosh (-t)) = δ_{m'm}`.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.6.1 (1)–(2), p. 326, and §6.6.2 (1), (4), p. 327. Their basis is `e^{-ikθ}`;
  in the basis `e^{ikθ}` the phases are `e^{+ikφ}` and `e^{+i(m'α + mγ)}`, and the factor `i`
  missing in their exponents `e^{-kφ}` (§6.6.1 (4), §6.6.2) is restored.
* W. Miller, *Lie Theory and Special Functions*, Academic Press, 1968, (5.160), p. 228.

The addition theorem is adapted from B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), file `SFVK/SU11/MatrixElements.lean`
(`hasSum_boostMatrixElement_addition`).
-/

public section

open Complex ContRepresentation
open scoped Real

namespace TauCeti.SU11

/-- The period `2π` of the Fourier basis is positive. -/
local instance additionTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- **The addition theorem.** If `b_{t₁} g(φ, t₂, 0) = g(α, t, γ)`, then for every complex degree
`τ` and the weights `m' = n' - e/2`, `m = n - e/2`,
`Σ_k 𝔓^τ_{m'k}(cosh t₁) e^{ikφ} 𝔓^τ_{km}(cosh t₂) = e^{i(m'α + mγ)} 𝔓^τ_{m'm}(cosh t)`,
the sum over the weights `k - e/2`, `k ∈ ℤ`. Here
`cosh t = cosh t₁ cosh t₂ + sinh t₁ sinh t₂ cos φ` by `TauCeti.SU11.cosh_of_boost_mul_euler`. -/
theorem hasSum_boostMatrixElement_addition (τ : ℂ) (e : Fin 2) (n' n : ℤ) (t₁ t₂ φ α t γ : ℝ)
    (h : boost t₁ * euler φ t₂ 0 = euler α t γ) :
    HasSum (fun k : ℤ =>
        boostMatrixElement τ (n' - (e : ℕ) / 2) (k - (e : ℕ) / 2) t₁ *
          exp ((((k - (e : ℕ) / 2 : ℝ) * φ : ℝ) : ℂ) * I) *
          boostMatrixElement τ (k - (e : ℕ) / 2) (n - (e : ℕ) / 2) t₂)
      (exp ((((n' - (e : ℕ) / 2 : ℝ) * α + (n - (e : ℕ) / 2 : ℝ) * γ : ℝ) : ℂ) * I) *
        boostMatrixElement τ (n' - (e : ℕ) / 2) (n - (e : ℕ) / 2) t) := by
  have hsum := hasSum_matrixElement_mul (principalSeries τ e)
    (AddCircle.fourierBasis (T := 2 * π)) n' n (boost t₁) (euler φ t₂ 0)
  rw [h, principalSeries_matrixElement_euler_eq] at hsum
  convert hsum using 2 with k
  rw [principalSeries_matrixElement_boost, principalSeries_matrixElement_euler_eq, mul_zero,
    add_zero, mul_assoc]

/-- **The Legendre addition theorem.** At `m' = m = 0`, with
`x = cosh t₁ cosh t₂ + sinh t₁ sinh t₂ cos φ`, the Legendre function `P_τ(x) = 𝔓^τ_{00}(x)`, the
value of `boostMatrixElement τ 0 0` at `arcosh x`, is
`Σ_{k ∈ ℤ} e^{ikφ} 𝔓^τ_{0k}(cosh t₁) 𝔓^τ_{k0}(cosh t₂)`. -/
theorem hasSum_boostMatrixElement_zero_zero_addition (τ : ℂ) (t₁ t₂ φ : ℝ) :
    HasSum (fun k : ℤ =>
        exp (((k * φ : ℝ) : ℂ) * I) * boostMatrixElement τ 0 k t₁ * boostMatrixElement τ k 0 t₂)
      (boostMatrixElement τ 0 0
        (Real.arcosh
          (Real.cosh t₁ * Real.cosh t₂ + Real.sinh t₁ * Real.sinh t₂ * Real.cos φ))) := by
  obtain ⟨α, t, γ, -, ht, -, h⟩ := exists_euler_eq (boost t₁ * euler φ t₂ 0)
  have hsum := hasSum_boostMatrixElement_addition τ 0 0 0 t₁ t₂ φ α t γ h.symm
  rw [← cosh_of_boost_mul_euler t₁ t₂ φ α t γ h.symm, Real.arcosh_cosh ht]
  -- at `e = 0` and `n' = n = 0` the weights are `0` and `k`, and the phase is `1`
  simp only [Int.cast_zero, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero,
    zero_div, sub_zero, zero_mul, add_zero, ofReal_zero, exp_zero, one_mul] at hsum
  convert hsum using 2 with k
  ring

/-- **Composition of boosts.** At `φ = 0` the addition theorem is the product of the matrices of
`b_{t₁}` and `b_{t₂}`: for the weights `m' = n' - e/2`, `m = n - e/2`,
`Σ_k 𝔓^τ_{m'k}(cosh t₁) 𝔓^τ_{km}(cosh t₂) = 𝔓^τ_{m'm}(cosh (t₁ + t₂))`, the sum over the
weights `k - e/2`, `k ∈ ℤ`. -/
theorem hasSum_boostMatrixElement_add (τ : ℂ) (e : Fin 2) (n' n : ℤ) (t₁ t₂ : ℝ) :
    HasSum (fun k : ℤ =>
        boostMatrixElement τ (n' - (e : ℕ) / 2) (k - (e : ℕ) / 2) t₁ *
          boostMatrixElement τ (k - (e : ℕ) / 2) (n - (e : ℕ) / 2) t₂)
      (boostMatrixElement τ (n' - (e : ℕ) / 2) (n - (e : ℕ) / 2) (t₁ + t₂)) := by
  simpa only [principalSeries_matrixElement_boost, ← boost_add] using
    hasSum_matrixElement_mul (principalSeries τ e) (AddCircle.fourierBasis (T := 2 * π)) n' n
      (boost t₁) (boost t₂)

/-- **The inverse matrix.** The matrix of `b_{-t}` inverts that of `b_t`: for the weights
`m' = n' - e/2`, `m = n - e/2`, `Σ_k 𝔓^τ_{m'k}(cosh t) 𝔓^τ_{km}(cosh (-t)) = δ_{m'm}`, the sum
over the weights `k - e/2`, `k ∈ ℤ`. -/
theorem hasSum_boostMatrixElement_mul_boostMatrixElement_neg (τ : ℂ) (e : Fin 2) (n' n : ℤ)
    (t : ℝ) :
    HasSum (fun k : ℤ =>
        boostMatrixElement τ (n' - (e : ℕ) / 2) (k - (e : ℕ) / 2) t *
          boostMatrixElement τ (k - (e : ℕ) / 2) (n - (e : ℕ) / 2) (-t))
      (if n' = n then 1 else 0) := by
  simpa only [principalSeries_matrixElement_boost, ← boost_add, add_neg_cancel, boost_zero,
    matrixElement_one] using
    hasSum_matrixElement_mul (principalSeries τ e) (AddCircle.fourierBasis (T := 2 * π)) n' n
      (boost t) (boost (-t))

end TauCeti.SU11
