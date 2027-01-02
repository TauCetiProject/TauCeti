/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.SphericalFunction
public import TauCeti.RepresentationTheory.SU11.Borel
public import TauCeti.RepresentationTheory.SU11.MatrixElement.Basic
import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.DifferentialEquation

/-!
# The zonal spherical functions of `SU(1,1)`

Let `K = {k_α}` be the diagonal subgroup of `SU(1,1)` (`TauCeti.SU11.diagonalSubgroup`), with an
invariant probability measure `ν`, and let `D_{m'm}` be the matrix elements of the principal series
`T = TauCeti.SU11.principalSeries τ e` in the basis `e^{inθ}`, which consists of weight vectors
of `K`. For the Fourier index `j`, let `w = j - e/2` and write `a` for the upper-left entry of `k`.
Multiplying the addition theorem `D(xky) = D(x) D(k) D(y)` by the conjugate character `a^{-2w}`
and averaging over `K` selects the single term `D_{m'w}(x) D_{wm}(y)` for every degree `τ ∈ ℂ`.

For `e = 0` and the weights `0` this is the functional equation of a spherical function: the
function `g ↦ D_{00}(g)`, with value `𝔓^τ_{00}(cosh t)` at `g(α, t, γ)`, is a zonal spherical
function of the pair `(SU(1,1), K)` for every `τ ∈ ℂ`. The functions of the degrees `σ` and `τ`
agree exactly when `σ = τ` or `σ = -τ - 1`. The functions `D_{m0}`, with value
`e^{imα} 𝔓^τ_{m0}(cosh t)` at `g(α, t, γ)`, are the associated spherical functions, for which the
average of `D_{m0}(xky)` over `K` is `D_{m0}(x) D_{00}(y)`.

## Main results

* `TauCeti.SU11.integral_entryA_zpow`: the orthogonality of the characters of `K`.
* `TauCeti.SU11.integral_entryA_zpow_mul_principalSeries_matrixElement`: the average of a matrix
  element over `K` against a character.
* `TauCeti.SU11.isSphericalFunction_principalSeries_matrixElement`: `D_{00}` is a spherical
  function for every `τ ∈ ℂ`.
* `TauCeti.SU11.principalSeries_matrixElement_zero_zero_eq_iff`: the zonal spherical functions of
  the degrees `σ` and `τ` agree exactly when `σ = τ` or `σ = -τ - 1`.
* `TauCeti.SU11.integral_principalSeries_matrixElement`: the product formula of the associated
  spherical functions.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.5.7, pp. 322–323, and §6.5.10 (1)–(2), pp. 325–326.
* J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, CBMS Regional
  Conference Series in Mathematics 42, AMS, 1980, §14 (175), p. 50.
-/

public section

open Complex ContRepresentation MeasureTheory
open scoped Real

namespace TauCeti.SU11

local instance sphericalFunctionTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

variable (ν : Measure diagonalSubgroup) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

/-- **Orthogonality of the characters of `K`.** The characters of the diagonal subgroup are the
powers `k ↦ a^m`, `m ∈ ℤ`, of the upper-left entry, and the mean of `a^m` is `0` unless `m = 0`. -/
theorem integral_entryA_zpow (m : ℤ) :
    ∫ k : diagonalSubgroup, (k : SU11).entryA ^ m ∂ν = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · simp [hm]
  -- translation by the rotation of angle `2π / m` changes the sign of the integrand
  refine integral_eq_zero_of_mul_left_eq_neg
    (g := ⟨rotation (2 * π / m), rotation_mem_diagonalSubgroup _⟩) fun k ↦ ?_
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hexp : (rotation (2 * π / m)).entryA ^ m = -1 := by
    rw [entryA_rotation_zpow, ← exp_pi_mul_I]
    congr 1
    push_cast
    field_simp
  simp only [Subgroup.coe_mul, entryA_mul, entryB_rotation, zero_mul, add_zero, mul_zpow, hexp,
    neg_mul, one_mul]

/-- **Averages of matrix elements over `K`.** For the principal series `T_{(τ,e/2)}` of every
degree `τ ∈ ℂ` and the weights `m' = n' - e/2`, `m = n - e/2`, `j - e/2`, the mean over `k ∈ K` of
`D_{m'm}(xky)` against the character `k ↦ a^{e - 2j}` is `D_{m',j-e/2}(x) D_{j-e/2,m}(y)`. -/
theorem integral_entryA_zpow_mul_principalSeries_matrixElement (τ : ℂ) (e : Fin 2) (n' n j : ℤ)
    (x y : SU11) :
    ∫ k : diagonalSubgroup, (k : SU11).entryA ^ ((e : ℕ) - 2 * j) *
        matrixElement (principalSeries τ e) (AddCircle.fourierBasis (T := 2 * π)) n' n
          (x * k * y) ∂ν =
      matrixElement (principalSeries τ e) (AddCircle.fourierBasis (T := 2 * π)) n' j x *
        matrixElement (principalSeries τ e) (AddCircle.fourierBasis (T := 2 * π)) j n y := by
  set D := matrixElement (principalSeries τ e) (AddCircle.fourierBasis (T := 2 * π))
  let F (i : ℤ) (k : diagonalSubgroup) : ℂ :=
    (k : SU11).entryA ^ (2 * (i - j)) * (D n' i x * D i n y)
  -- the addition theorem for `x (k y)`, in which `k` acts on the row `i` of `D(y)` by its weight
  have hsum (k : diagonalSubgroup) :
      HasSum (F · k) ((k : SU11).entryA ^ ((e : ℕ) - 2 * j) * D n' n (x * k * y)) := by
    have hk := norm_ne_zero_iff.1 ((norm_entryA_of_mem_diagonalSubgroup k.property).trans_ne
      one_ne_zero)
    rw [mul_assoc x]
    refine ((hasSum_matrixElement_mul (principalSeries τ e) (AddCircle.fourierBasis (T := 2 * π))
      n' n x (k * y)).mul_left _).congr_fun fun i ↦ ?_
    have hexp : 2 * (i - j) = ((e : ℕ) - 2 * j) + (2 * i - (e : ℕ)) := by ring
    simp only [F, D]
    rw [principalSeries_matrixElement_mul_left τ e i n k.property, hexp, zpow_add₀ hk]
    ring
  have hF (i : ℤ) : ∫ k, F i k ∂ν = if i = j then D n' j x * D j n y else 0 := by
    simp only [F]
    rw [integral_mul_const, integral_entryA_zpow]
    by_cases hij : i = j <;> simp [hij, sub_eq_zero]
  have hnorm (i : ℤ) (k : diagonalSubgroup) : ‖F i k‖ = ‖D n' i x * D i n y‖ := by
    rw [norm_mul, norm_zpow, norm_entryA_of_mem_diagonalSubgroup k.property, one_zpow, one_mul]
  have hcont (i : ℤ) : Continuous (F i) :=
    ((continuous_entryA.comp continuous_subtypeVal).zpow₀ _ fun k ↦ .inl <| norm_ne_zero_iff.1 <|
      (norm_entryA_of_mem_diagonalSubgroup k.property).trans_ne one_ne_zero).mul continuous_const
  have hsummable : Summable fun i ↦ ∫ k, ‖F i k‖ ∂ν := by
    simp only [hnorm, integral_const, probReal_univ, one_smul]
    exact summable_norm_matrixElement_mul (principalSeries τ e)
      (AddCircle.fourierBasis (T := 2 * π)) n' n x y
  have hint := hasSum_integral_of_summable_integral_norm (μ := ν) (F := F)
    (fun i ↦ .of_bound (hcont i).aestronglyMeasurable _ (.of_forall fun k ↦ (hnorm i k).le))
    hsummable
  have htsum (k : diagonalSubgroup) := (hsum k).tsum_eq
  simp only [hF, htsum] at hint
  exact hint.unique (hasSum_ite_eq j _)

/-- **The product formula of the associated spherical functions.** For the principal series
`T_{(τ,0)}` of every degree `τ ∈ ℂ`, the mean of `D_{n'n}(xky)` over `k ∈ K` is
`D_{n'0}(x) D_{0n}(y)`. For `n = 0` it says that the mean of `D_{n'0}(xky)` is `D_{n'0}(x) φ(y)`
with the zonal spherical function `φ = D_{00}`. -/
theorem integral_principalSeries_matrixElement (τ : ℂ) (n' n : ℤ) (x y : SU11) :
    ∫ k : diagonalSubgroup,
        matrixElement (principalSeries τ 0) (AddCircle.fourierBasis (T := 2 * π)) n' n
          (x * k * y) ∂ν =
      matrixElement (principalSeries τ 0) (AddCircle.fourierBasis (T := 2 * π)) n' 0 x *
        matrixElement (principalSeries τ 0) (AddCircle.fourierBasis (T := 2 * π)) 0 n y := by
  simpa using integral_entryA_zpow_mul_principalSeries_matrixElement ν τ 0 n' n 0 x y

/-- **The zonal spherical functions of `SU(1,1)`.** For every degree `τ ∈ ℂ` the matrix element
`D_{00}` of the principal series `T_{(τ,0)}` at the constant function is a spherical function of
the pair `(SU(1,1), K)`. Its value at `g(α, t, γ)` is `𝔓^τ_{00}(cosh t)`
(`TauCeti.SU11.principalSeries_matrixElement_zero_zero_euler`). -/
theorem isSphericalFunction_principalSeries_matrixElement (τ : ℂ) :
    diagonalSubgroup.IsSphericalFunction ν
      (matrixElement (principalSeries τ 0) (AddCircle.fourierBasis (T := 2 * π)) 0 0) where
  continuous := continuous_matrixElement _ _ _ _ (continuous_principalSeries_apply τ 0 _)
  biInvariant := Subgroup.biInvariant_iff.2 fun a b g ↦ by
    simp [principalSeries_matrixElement_mul_left, principalSeries_matrixElement_mul_right]
  map_one := by simp
  integral_eq_mul := integral_principalSeries_matrixElement ν τ 0 0

/-- The value of the zonal spherical function of degree `τ` at `g(α, t, γ)` is
`𝔓^τ_{00}(cosh t)`. -/
theorem principalSeries_matrixElement_zero_zero_euler (τ : ℂ) (α t γ : ℝ) :
    matrixElement (principalSeries τ 0) (AddCircle.fourierBasis (T := 2 * π)) 0 0 (euler α t γ) =
      boostMatrixElement τ 0 0 t := by
  simpa using principalSeries_matrixElement_euler_eq τ 0 0 0 α t γ

/-- At each fixed parity and diagonal Fourier index, the matrix element determines the
degree up to the reflection `τ ↦ -τ - 1`. -/
theorem principalSeries_matrixElement_diagonal_eq_iff {σ τ : ℂ} (e : Fin 2) (n : ℤ) :
    matrixElement (principalSeries σ e) (AddCircle.fourierBasis (T := 2 * π)) n n =
        matrixElement (principalSeries τ e) (AddCircle.fourierBasis (T := 2 * π)) n n ↔
      σ = τ ∨ σ = -τ - 1 := by
  rw [← boostMatrixElement_diagonal_eq_iff (n - (e : ℕ) / 2)]
  refine ⟨fun h ↦ funext fun t ↦ ?_, fun h ↦ funext fun g ↦ ?_⟩
  · simpa only [principalSeries_matrixElement_boost] using congrFun h (boost t)
  · obtain ⟨α, t, γ, -, -, -, rfl⟩ := exists_euler_eq g
    simp only [principalSeries_matrixElement_euler_eq, h]

/-- The zonal spherical functions of the degrees `σ` and `τ` agree exactly when `σ = τ` or
`σ = -τ - 1`. -/
theorem principalSeries_matrixElement_zero_zero_eq_iff {σ τ : ℂ} :
    matrixElement (principalSeries σ 0) (AddCircle.fourierBasis (T := 2 * π)) 0 0 =
        matrixElement (principalSeries τ 0) (AddCircle.fourierBasis (T := 2 * π)) 0 0 ↔
      σ = τ ∨ σ = -τ - 1 := by
  exact principalSeries_matrixElement_diagonal_eq_iff 0 0

end TauCeti.SU11
