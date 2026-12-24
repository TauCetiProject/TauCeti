/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Cauchy.Kernel
public import TauCeti.RingTheory.MvPowerSeries.HomogeneousComponentSeries

/-!
# Diagonal series of symmetric functions in two alphabets

For a family of tensors `zₙ ∈ Λⁿ ⊗ Λⁿ` of symmetric functions over `R`, the power series
`TauCeti.SymmetricFunction.diagonalSeries z` is the sum `∑ₙ κ(zₙ)` in two countable families of
variables, for `κ(f ⊗ g) = f(x) g(y)` the map `TauCeti.SymmetricFunction.twoAlphabetMap`. This file
records the degree in all the variables by a further variable `t`, through the homomorphism
`MvPowerSeries.homogeneousComponentSeries`: as `κ(zₙ)` has degree `2 n`, it is multiplied by `t²ⁿ`.

It also defines the diagonal series in the power sums `∑_(k ≥ 1) c_k p_k(x) p_k(y)`, for a sequence
`c` of coefficients in `R`. The Cauchy kernels `∏_(i,j) (1 - x_i y_j)⁻¹` and
`∏_(i,j) (1 + x_i y_j)` are exponentials of such series over a `ℚ`-algebra.

## Main definitions

* `TauCeti.SymmetricFunction.psumDiagonalSeries c`: the power series `∑_(k ≥ 1) c_k p_k(x) p_k(y)`.

## Main results

* `TauCeti.SymmetricFunction.homogeneousComponentSeries_diagonalSeries`: replacing each variable by
  its product with `t` turns `∑ₙ κ(zₙ)` into `∑ₙ κ(zₙ) t²ⁿ`.
* `TauCeti.SymmetricFunction.coeff_sumElim_psumDiagonalSeries`,
  `TauCeti.SymmetricFunction.hasSum_psumDiagonalSeries`: the coefficients of
  `∑_(k ≥ 1) c_k p_k(x) p_k(y)`, and its convergence.
* `TauCeti.SymmetricFunction.map_psumDiagonalSeries`: its compatibility with the change of
  coefficients.
* `TauCeti.SymmetricFunction.homogeneousComponentSeries_psumDiagonalSeries`: replacing each variable
  by its product with `t` turns it into `∑_(k ≥ 1) c_k p_k(x) p_k(y) t²ᵏ`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter VI,
  Section 2, the proof of (2.6), for the coefficients `c_k = (1 - tᵏ)/(k (1 - qᵏ))`.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press, 1999:
  Proposition 7.7.4, for the coefficients `1/k` and `(-1)^(k - 1)/k`.
* The Lean formalization of Stanley's book by C. Defant and AxiomProver,
  <https://github.com/AxiomMath/EnumerativeCombinatorics> at commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0), in
  `EnumerativeCombinatorics/SymmetricFunction/Cauchy/ExpFormula.lean`:
  `EnumerativeCombinatorics.coeff_eq_of_hasSum_psumFun` computes the coefficients of
  `∑_(k ≥ 1) c_k p_k(x) p_k(y)`, and `EnumerativeCombinatorics.xGrade_eq_cycleSeries` records the
  degree of its terms in `x` by a further variable, where the degree in all the variables is used
  here.
-/

public section

namespace TauCeti.SymmetricFunction

open TensorProduct

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- **The diagonal power-sum series** `∑_(k ≥ 1) c_k p_k(x) p_k(y)` in `R⟦x, y⟧`, for a sequence `c`
of coefficients. The value `c 0` is not used. The sum is
`TauCeti.SymmetricFunction.hasSum_psumDiagonalSeries`. -/
noncomputable def psumDiagonalSeries (c : ℕ → R) : MvPowerSeries (ℕ ⊕ ℕ) R :=
  diagonalSeries fun k =>
    if hk : k = 0 then 0 else c k • (stablePsum R hk ⊗ₜ[R] stablePsum R hk)

/-- The term of index `k` of the diagonal power-sum series, placed in `Λ_R ⊗ Λ_R`. -/
private theorem map_lof_dite_smul_stablePsum_tmul (c : ℕ → R) (k : ℕ) :
    TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) k)
        (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) k)
        (if hk : k = 0 then 0 else c k • (stablePsum R hk ⊗ₜ[R] stablePsum R hk)) =
      c k • (psumOrZero R k ⊗ₜ[R] psumOrZero R k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp [hk, DirectSum.lof_eq_of]

/-- **The coefficients of the diagonal power-sum series**: the coefficient of `x^s y^t` in
`∑_(k ≥ 1) c_k p_k(x) p_k(y)` is its coefficient in the term of index `k = |s|`. The term for
`k = 0` is `0`. -/
theorem coeff_sumElim_psumDiagonalSeries (c : ℕ → R) (s t : ℕ →₀ ℕ) :
    MvPowerSeries.coeff (s.sumElim t) (psumDiagonalSeries c) =
      c s.degree * (MvPowerSeries.coeff s (toMvPowerSeries R (psumOrZero R s.degree)) *
        MvPowerSeries.coeff t (toMvPowerSeries R (psumOrZero R s.degree))) := by
  rw [psumDiagonalSeries, coeff_sumElim_diagonalSeries, map_lof_dite_smul_stablePsum_tmul, map_smul,
    map_smul, coeff_sumElim_twoAlphabetMap_tmul, smul_eq_mul]

open scoped MvPowerSeries.WithPiTopology in
/-- **The diagonal power-sum series is `∑_(k ≥ 1) c_k p_k(x) p_k(y)`.** The term for `k = 0` is `0`,
since `TauCeti.SymmetricFunction.psumOrZero R 0 = 0`. -/
theorem hasSum_psumDiagonalSeries [TopologicalSpace R] (c : ℕ → R) :
    HasSum (fun k => c k •
      (MvPowerSeries.rename Function.Embedding.inl (toMvPowerSeries R (psumOrZero R k)) *
        MvPowerSeries.rename Function.Embedding.inr (toMvPowerSeries R (psumOrZero R k))))
      (psumDiagonalSeries c) := by
  simpa only [psumDiagonalSeries, map_lof_dite_smul_stablePsum_tmul, map_smul,
    twoAlphabetMap_tmul] using
    hasSum_twoAlphabetMap_diagonalSeries fun k =>
      if hk : k = 0 then 0 else c k • (stablePsum R hk ⊗ₜ[R] stablePsum R hk)

/-- The diagonal power-sum series depends only on the coefficients `c_k` with `k ≥ 1`. -/
theorem psumDiagonalSeries_congr {c c' : ℕ → R} (h : ∀ k, 0 < k → c k = c' k) :
    psumDiagonalSeries c = psumDiagonalSeries c' := by
  rw [psumDiagonalSeries, psumDiagonalSeries]
  refine congrArg diagonalSeries (funext fun k => ?_)
  split_ifs with hk
  · rfl
  · rw [h k (Nat.pos_of_ne_zero hk)]

/-- The diagonal power-sum series has constant coefficient `0`. -/
@[simp]
theorem constantCoeff_psumDiagonalSeries (c : ℕ → R) :
    MvPowerSeries.constantCoeff (psumDiagonalSeries c) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← Finsupp.sumElim_zero_zero,
    coeff_sumElim_psumDiagonalSeries]
  simp

/-- **The diagonal power-sum series is compatible with the change of coefficients.** -/
@[simp]
theorem map_psumDiagonalSeries {S : Type*} [CommSemiring S] (f : R →+* S) (c : ℕ → R) :
    MvPowerSeries.map f (psumDiagonalSeries c) = psumDiagonalSeries fun k => f (c k) := by
  ext v
  obtain ⟨⟨s, t⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective v
  rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, MvPowerSeries.coeff_map,
    coeff_sumElim_psumDiagonalSeries, coeff_sumElim_psumDiagonalSeries, ← map_psumOrZero f,
    toMvPowerSeries_map]
  simp only [map_mul, MvPowerSeries.coeff_map]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- The diagonal power-sum series can be substituted into power series in one variable. -/
theorem hasSubst_psumDiagonalSeries (c : ℕ → R) :
    PowerSeries.HasSubst (psumDiagonalSeries c) :=
  .of_constantCoeff_zero (constantCoeff_psumDiagonalSeries c)

/-- Replacing each variable by its product with `t` turns the series `∑ₙ κ(zₙ)` of a family of
tensors `zₙ ∈ Λⁿ ⊗ Λⁿ` into `∑ₙ κ(zₙ) t²ⁿ`, for `κ` the map
`TauCeti.SymmetricFunction.twoAlphabetMap`. -/
theorem homogeneousComponentSeries_diagonalSeries
    (z : ∀ n, stableSymmetricSubmodule R n ⊗[R] stableSymmetricSubmodule R n) :
    MvPowerSeries.homogeneousComponentSeries (ℕ ⊕ ℕ) R (diagonalSeries z) =
      PowerSeries.expand 2 two_ne_zero (PowerSeries.mk fun n => twoAlphabetMap R
        (TensorProduct.map (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (DirectSum.lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (z n))) := by
  ext1 m
  rw [MvPowerSeries.coeff_homogeneousComponentSeries, homogeneousComponent_diagonalSeries,
    PowerSeries.coeff_expand, PowerSeries.coeff_mk]

/-- Replacing each variable by its product with `t` turns `∑_k c_k p_k(x) p_k(y)` into
`∑_k c_k p_k(x) p_k(y) t²ᵏ`. -/
theorem homogeneousComponentSeries_psumDiagonalSeries (c : ℕ → R) :
    MvPowerSeries.homogeneousComponentSeries (ℕ ⊕ ℕ) R (psumDiagonalSeries c) =
      PowerSeries.expand 2 two_ne_zero (PowerSeries.mk fun k =>
        twoAlphabetMap R (c k • (psumOrZero R k ⊗ₜ[R] psumOrZero R k))) := by
  rw [psumDiagonalSeries, homogeneousComponentSeries_diagonalSeries]
  simp only [map_lof_dite_smul_stablePsum_tmul]

end CommRing

end TauCeti.SymmetricFunction
