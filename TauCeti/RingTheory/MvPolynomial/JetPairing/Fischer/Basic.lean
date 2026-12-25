/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic

/-!
# The real part of the Fischer pairing

Over `K = ℝ` or `ℂ` (`RCLike K`), the **Fischer pairing** of two polynomials is
`⟨P, Q⟩ = (conj P)(∂) Q (0) = ∑ d, d! conj (P_d) Q_d`, the jet pairing of `conj P` with `Q`. Its
real part `MvPolynomial.fischerRe P Q` is a symmetric, positive definite real bilinear form on
polynomials for which multiplication by `X i` is adjoint to `∂ / ∂ X i` on both sides. This is
what the unitarity arguments on the Fock module need: a sum of values `fischerRe Q Q` vanishes
only if every `Q` does.

## Main definitions

* `MvPolynomial.fischerRe P Q`: the real part of the Fischer pairing.

## Main results

* `MvPolynomial.fischerRe_eq_sum`, `MvPolynomial.fischerRe_comm`: the coefficient formula and
  symmetry; `MvPolynomial.fischerRe_smul_right` moves a scalar across the pairing.
* `MvPolynomial.fischerRe_X_mul_left`, `MvPolynomial.fischerRe_X_mul_right`: `X i` is adjoint to
  `∂ / ∂ X i`.
* `MvPolynomial.fischerRe_self_nonneg`, `MvPolynomial.fischerRe_self_eq_zero`: positivity.
* `MvPolynomial.pderiv_eq_zero_of_fischerRe_sum_X_mul_pderiv`: a polynomial `P` with
  `⟨E P, E P + k P⟩ = 0`, for an Euler operator `E` and `k ≥ 0`, does not depend on the variables
  of `E`.

## References

* E. Fischer, *Über die Differentiationsprozesse der Algebra*, J. Reine Angew. Math. 148 (1918),
  1--78.
* The Fischer inner product of leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
  `New.fockPairing` and `inner_X_mul` in `src/Lib/DiscreteSeries/Theta/FockDualPair.lean` and
  `src/Lib/Weil/Fock/Basic.lean`; here only its real part is used, so no inner product space
  structure on polynomials is needed.
-/

public section

namespace MvPolynomial

open Finset

variable {σ K : Type*} [RCLike K]

/-- The real part of the **Fischer pairing** `(conj P)(∂) Q (0)` of two polynomials: the real part
of the jet pairing of `P` with conjugated coefficients against `Q`, as a real bilinear form. -/
noncomputable def fischerRe : LinearMap.BilinForm ℝ (MvPolynomial σ K) :=
  LinearMap.mk₂ ℝ (fun P Q ↦ RCLike.re (jetPairing (map (starRingEnd K) P) (Q : MvPowerSeries σ K)))
    (fun _ _ _ ↦ by simp) (fun r P Q ↦ by
      rw [RCLike.real_smul_eq_coe_smul (K := K), smul_eq_C_mul, map_mul, map_C, RCLike.conj_ofReal,
        ← smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul, RCLike.re_ofReal_mul,
        smul_eq_mul])
    (fun _ _ _ ↦ by simp) (fun r P Q ↦ by
      rw [RCLike.real_smul_eq_coe_smul (K := K), MvPolynomial.coe_smul, map_smul, smul_eq_mul,
        RCLike.re_ofReal_mul, smul_eq_mul])

/-- `fischerRe` unfolded: the real part of the jet pairing of `conj P` against `Q`. -/
theorem fischerRe_apply (P Q : MvPolynomial σ K) :
    fischerRe P Q = RCLike.re (jetPairing (map (starRingEnd K) P) (Q : MvPowerSeries σ K)) := by
  rw [fischerRe, LinearMap.mk₂_apply]

/-- The Fischer pairing in coefficients: `∑ d ∈ s, d! re (conj P_d Q_d)` over any finite set `s`
of exponents containing the support of `P`. -/
theorem fischerRe_eq_sum (P Q : MvPolynomial σ K) {s : Finset (σ →₀ ℕ)} (hs : P.support ⊆ s) :
    fischerRe P Q = ∑ d ∈ s, ((d.prod fun _ n ↦ n.factorial : ℕ) : ℝ) *
      RCLike.re (starRingEnd K (P.coeff d) * Q.coeff d) := by
  classical
  rw [fischerRe_apply, jetPairing_eq_sum, support_map_of_injective _ (starRingEnd K).injective,
    map_sum]
  refine (sum_subset hs fun d _ hd ↦ ?_).trans (sum_congr rfl fun d _ ↦ ?_)
  · rw [coeff_map, notMem_support_iff.1 hd]
    simp
  · rw [coeff_map, MvPolynomial.coeff_coe, mul_right_comm, ← Nat.cast_finsuppProd,
      ← RCLike.ofReal_natCast, RCLike.re_mul_ofReal, mul_comm]

/-- The Fischer pairing is symmetric. -/
theorem fischerRe_comm (P Q : MvPolynomial σ K) : fischerRe P Q = fischerRe Q P := by
  classical
  rw [fischerRe_eq_sum P Q subset_union_left, fischerRe_eq_sum Q P subset_union_right]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [← RCLike.conj_re (starRingEnd K (P.coeff d) * Q.coeff d), map_mul, RCLike.conj_conj,
    mul_comm (P.coeff d)]

/-- Multiplication by `c` is adjoint to multiplication by `conj c` for the real Fischer pairing:
`fischerRe Q (c • P) = fischerRe (conj c • Q) P`. -/
theorem fischerRe_smul_right (c : K) (Q P : MvPolynomial σ K) :
    fischerRe Q (c • P) = fischerRe (starRingEnd K c • Q) P := by
  classical
  rw [fischerRe_eq_sum Q _ subset_rfl,
    fischerRe_eq_sum _ P (s := Q.support) (support_smul.trans subset_rfl)]
  refine sum_congr rfl fun d _ ↦ ?_
  simp only [smul_eq_C_mul, coeff_C_mul, map_mul, RCLike.conj_conj]
  ring_nf

/-- The Fischer pairing of a polynomial with itself is `∑ d, d! ‖P_d‖²`. -/
theorem fischerRe_self (P : MvPolynomial σ K) :
    fischerRe P P =
      ∑ d ∈ P.support, ((d.prod fun _ n ↦ n.factorial : ℕ) : ℝ) * ‖P.coeff d‖ ^ 2 := by
  rw [fischerRe_eq_sum P P subset_rfl]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- The Fischer pairing is positive semidefinite. -/
theorem fischerRe_self_nonneg (P : MvPolynomial σ K) : 0 ≤ fischerRe P P := by
  rw [fischerRe_self]
  exact sum_nonneg fun d _ ↦ by positivity

/-- The Fischer pairing is definite. -/
@[simp]
theorem fischerRe_self_eq_zero {P : MvPolynomial σ K} : fischerRe P P = 0 ↔ P = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [fischerRe_self, sum_eq_zero_iff_of_nonneg fun d _ ↦ by positivity] at h
  ext d
  by_contra hd
  have h_pos : 0 < ((d.prod fun _ n ↦ n.factorial : ℕ) : ℝ) * ‖P.coeff d‖ ^ 2 :=
    mul_pos (Nat.cast_pos.2 (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _))
      (pow_pos (norm_pos_iff.2 hd) 2)
  exact h_pos.ne' (h d (mem_support_iff.2 hd))

/-- **Multiplication by a variable is adjoint to differentiation**, on the left:
`⟨X i P, Q⟩ = ⟨P, ∂ Q / ∂ X i⟩`. -/
theorem fischerRe_X_mul_left (i : σ) (P Q : MvPolynomial σ K) :
    fischerRe (X i * P) Q = fischerRe P (pderiv i Q) := by
  rw [fischerRe_apply, map_mul, map_X, mul_comm, jetPairing_mul_X, MvPowerSeries.pderiv_coe,
    fischerRe_apply]

/-- **Multiplication by a variable is adjoint to differentiation**, on the right:
`⟨P, X i Q⟩ = ⟨∂ P / ∂ X i, Q⟩`. -/
theorem fischerRe_X_mul_right (i : σ) (P Q : MvPolynomial σ K) :
    fischerRe P (X i * Q) = fischerRe (pderiv i P) Q := by
  rw [fischerRe_comm, fischerRe_X_mul_left, fischerRe_comm]

/-- The Fischer pairing of `∑ i ∈ T, X i ∂ P / ∂ X i` with `P` is
`∑ i ∈ T, ⟨∂ P / ∂ X i, ∂ P / ∂ X i⟩`. -/
theorem fischerRe_sum_X_mul_pderiv_left (T : Finset σ) (P : MvPolynomial σ K) :
    fischerRe (∑ i ∈ T, X i * pderiv i P) P = ∑ i ∈ T, fischerRe (pderiv i P) (pderiv i P) := by
  simp only [map_sum, LinearMap.sum_apply, fischerRe_X_mul_left]

/-- Let `E = ∑ i ∈ T, X i ∂ / ∂ X i` be the Euler operator of a finite set `T` of variables. If
`⟨E P, E P + k P⟩ = 0` for some real `k ≥ 0`, then `P` does not depend on the variables of `T`. -/
theorem pderiv_eq_zero_of_fischerRe_sum_X_mul_pderiv {T : Finset σ} {P : MvPolynomial σ K}
    {k : ℝ} (hk : 0 ≤ k)
    (h : fischerRe (∑ i ∈ T, X i * pderiv i P)
      (∑ i ∈ T, X i * pderiv i P + (k : K) • P) = 0) {i : σ} (hi : i ∈ T) :
    pderiv i P = 0 := by
  -- Both `⟨E P, E P⟩` and `k ⟨E P, P⟩ = k ∑ i ∈ T, ⟨∂ P / ∂ X i, ∂ P / ∂ X i⟩` are nonnegative.
  rw [← RCLike.real_smul_eq_coe_smul, map_add, map_smul, fischerRe_sum_X_mul_pderiv_left,
    smul_eq_mul] at h
  have h_nonneg : 0 ≤ ∑ i ∈ T, fischerRe (pderiv i P) (pderiv i P) :=
    sum_nonneg fun i _ ↦ fischerRe_self_nonneg _
  have h_zero : fischerRe (∑ i ∈ T, X i * pderiv i P) (∑ i ∈ T, X i * pderiv i P) = 0 :=
    le_antisymm (by nlinarith [mul_nonneg hk h_nonneg]) (fischerRe_self_nonneg _)
  have h_sum : ∑ i ∈ T, fischerRe (pderiv i P) (pderiv i P) = 0 := by
    rw [← fischerRe_sum_X_mul_pderiv_left, fischerRe_self_eq_zero.1 h_zero, map_zero,
      LinearMap.zero_apply]
  exact fischerRe_self_eq_zero.1
    ((sum_eq_zero_iff_of_nonneg fun i _ ↦ fischerRe_self_nonneg _).1 h_sum i hi)

end MvPolynomial
