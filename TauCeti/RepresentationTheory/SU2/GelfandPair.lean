/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.GelfandPair
public import TauCeti.RepresentationTheory.SU2.MatrixElement.Orthogonality

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Group.Convolution.SphericalFunction
import TauCeti.RepresentationTheory.SU2.Euler.Basic
import TauCeti.RepresentationTheory.SU2.MatrixElement.TorusAverage

/-!
# The Gel'fand pair `(SU(2), T)` and its zonal spherical functions

Let `T` be the diagonal maximal torus of `SU(2)` (`TauCeti.SU2.torus`). Every `g⁻¹` lies in the
double coset `T g T`: for `g = euler α β γ` this is the reflection
`diag(i, -i) b_β diag(-i, i) = b_{-β}` of the middle Euler factor. By Gel'fand's criterion for the
anti-automorphism `g ↦ g⁻¹`, `(SU(2), T)` is a Gel'fand pair: convolution of continuous
bi-`T`-invariant functions is commutative.

For integral spin `l`, the central matrix element `D^l_{00}`, which in Euler angles is the
Legendre polynomial `P_l(cos β)` (`TauCeti.SU2.wignerSmallD_two_mul_self`), is bi-`T`-invariant
and satisfies the functional equation
`(2π)⁻¹ ∫_0^{2π} D^l_{00}(g · torusExp t · h) dt = D^l_{00}(g) D^l_{00}(h)`
(`TauCeti.SU2.integral_matrixElement_mul_torusExp_mul`). It is therefore an eigenfunction of
convolution on the left by every continuous left `T`-invariant function `f`, with eigenvalue
`∫ f conj D^l_{00}`. Conversely, these are the only zonal spherical functions: a continuous
bi-`T`-invariant `φ` with `φ 1 = 1` that is an eigenfunction of convolution by every continuous
bi-`T`-invariant function is one of the `D^l_{00}`, and so is every continuous `φ` with
`φ 1 = 1` satisfying the functional equation.

## Main results

* `TauCeti.SU2.exists_torus_mul_mul_eq_inv`: **Gel'fand's criterion**, `g⁻¹ ∈ T g T`.
* `TauCeti.SU2.isGelfandPair_torus`: `(SU(2), T)` is a Gel'fand pair for every Haar measure.
* `TauCeti.SU2.mconvolution_comm_of_biInvariant`: bi-`T`-invariant functions commute under
  convolution.
* `TauCeti.SU2.integral_mul_conj_matrixElement_eq_zero_of_mul_left`,
  `TauCeti.SU2.integral_mul_conj_matrixElement_eq_zero_of_mul_right`: a left (right)
  `T`-invariant function is orthogonal to the matrix elements `D_{m'm}` with `m' ≠ 0` (`m ≠ 0`).
* `TauCeti.SU2.mconvolution_matrixElement_eq_smul`: `D^l_{00}` is an eigenfunction of
  convolution by continuous left `T`-invariant functions.
* `TauCeti.SU2.exists_eq_matrixElement_iff_mconvolution_eq_smul`: the zonal spherical functions
  of `(SU(2), T)` are the `D^l_{00}`.
* `TauCeti.SU2.exists_eq_matrixElement_iff_integral_mul_torusExp_mul`: the continuous solutions
  `φ` of the functional equation with `φ 1 = 1` are the `D^l_{00}`.

## Implementation notes

Convolution is Tau Ceti's `MeasureTheory.mconvolution`, `(f ⋆ₘ[μ] h) x = ∫ y, f y * h (y⁻¹ * x) ∂μ`.
The eigenfunction property comes from the general theory of spherical functions
(`Subgroup.IsSphericalFunction.mconvolution_eq_smul`), applied to the image of the normalized
Lebesgue measure on `(0, 2π]` under `t ↦ torusExp t`, for which the functional equation above is
the defining identity of a spherical function. For the converse, convolution with `D^l_{00}`
gives `c_l φ = (∫ φ conj D^l_{00}) D^l_{00}` by commutativity; if every coefficient
`∫ φ conj D^l_{00}` vanished, `φ` would be orthogonal to every matrix element, by
bi-invariance, and hence zero by the Plancherel formula.

## References

* J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, CBMS Regional
  Conference Series in Mathematics 42, AMS, 1980, §§6–7, pp. 18–21.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, Ch. 8.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.3.11, p. 297.
-/

public section

open MeasureTheory Complex
open scoped Real ComplexConjugate

namespace TauCeti.SU2

/-! ### Gel'fand's criterion -/

/-- Conjugation by `torusExp (π / 2) = diag(i, -i)` reverses the angle of the middle Euler
factor: in Euler angles, `eulerMiddle (-β) = euler π β (-π)`. -/
private theorem eulerMiddle_neg_eq_euler (β : ℝ) : eulerMiddle (-β) = euler π β (-π) := by
  have h₀ : I * (((π : ℝ) + ((-π : ℝ) : ℂ)) / 2) = 0 := by
    push_cast
    ring
  have h₁ : I * (((π : ℝ) - ((-π : ℝ) : ℂ)) / 2) = π * I := by
    push_cast
    ring
  refine eq_of_topRow_eq ?_ ?_
  · rw [coe_eulerMiddle, coe_euler, h₀]
    simp [neg_div]
  · rw [coe_eulerMiddle, coe_euler, h₁, exp_pi_mul_I]
    simp [neg_div]

/-- **Gel'fand's criterion for `(SU(2), T)`.** Every `g⁻¹` lies in the double coset `T g T` of
the maximal torus `T`. -/
theorem exists_torus_mul_mul_eq_inv (g : SU2) :
    ∃ k₁ ∈ torus, ∃ k₂ ∈ torus, k₁ * g * k₂ = g⁻¹ := by
  obtain ⟨α, β, γ, -, -, -, rfl⟩ := exists_euler_eq g
  refine ⟨torusExp (π / 2 - γ / 2 - α / 2), torusExp_mem_torus _,
    torusExp (-(π / 2) - γ / 2 - α / 2), torusExp_mem_torus _, ?_⟩
  rw [torusExp_mul_euler, euler_mul_torusExp, euler_inv, euler_def (-γ), eulerMiddle_neg_eq_euler,
    torusExp_mul_euler, euler_mul_torusExp]
  congr 1 <;> ring

/-- Gel'fand's criterion in the form `g⁻¹ = k₁ * g * k₂` consumed by
`MeasureTheory.Measure.isGelfandPair_of_antiAut`. -/
private theorem exists_inv_eq_torus_mul_mul (g : SU2) :
    ∃ k₁ ∈ torus, ∃ k₂ ∈ torus, g⁻¹ = k₁ * g * k₂ := by
  obtain ⟨k₁, hk₁, k₂, hk₂, h⟩ := exists_torus_mul_mul_eq_inv g
  exact ⟨k₁, hk₁, k₂, hk₂, h.symm⟩

/-- **`(SU(2), T)` is a Gel'fand pair** for every Haar measure: convolution of continuous
bi-`T`-invariant functions is commutative. -/
theorem isGelfandPair_torus (μ : Measure SU2) [μ.IsHaarMeasure] : μ.IsGelfandPair torus :=
  Measure.isGelfandPair_of_antiAut μ torus continuous_inv mul_inv_rev inv_inv
    exists_inv_eq_torus_mul_mul

/-- **Bi-`T`-invariant functions commute under convolution**, for every left and inversion
invariant measure on `SU(2)`, such as the normalized Haar measure. The functions need not be
continuous or integrable. -/
theorem mconvolution_comm_of_biInvariant {𝕜 : Type*} [RCLike 𝕜] (μ : Measure SU2)
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] {f h : SU2 → 𝕜} (hfT : torus.BiInvariant f)
    (hhT : torus.BiInvariant h) : f ⋆ₘ[μ] h = h ⋆ₘ[μ] f := by
  have hf := congrFun (hfT.comp_eq_of_forall_mem_doubleCoset exists_inv_eq_torus_mul_mul)
  have hh := congrFun (hhT.comp_eq_of_forall_mem_doubleCoset exists_inv_eq_torus_mul_mul)
  -- `g ↦ g⁻¹` fixes `f`, `h` and `f ⋆ₘ[μ] h`, and the substitutions `y ↦ y⁻¹` and `y ↦ x * y`
  -- carry `(f ⋆ₘ[μ] h) x⁻¹` to `(h ⋆ₘ[μ] f) x`
  ext x
  calc (f ⋆ₘ[μ] h) x = (f ⋆ₘ[μ] h) x⁻¹ :=
        (congrFun ((hfT.mconvolution (μ := μ) hhT).comp_eq_of_forall_mem_doubleCoset
          exists_inv_eq_torus_mul_mul) x).symm
    _ = ∫ y, f y⁻¹ * h (x * y⁻¹) ∂μ := by
      rw [mconvolution_def, ← integral_inv_eq_self _ μ]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [← hh (x * y⁻¹), mul_inv_rev, inv_inv]
    _ = ∫ y, h (x * y) * f ((x * y)⁻¹ * x) ∂μ := by
      rw [← integral_inv_eq_self _ μ]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [inv_inv, mul_inv_rev, inv_mul_cancel_right, hf, mul_comm]
    _ = (h ⋆ₘ[μ] f) x := by
      rw [mconvolution_def]
      exact integral_mul_left_eq_self (fun y ↦ h y * f (y⁻¹ * x)) x

/-! ### Invariant functions and the matrix elements -/

/-- The phase `e^{2imθ}` of the torus element `torusExp θ` on the weight vector of a nonzero
magnetic quantum number `m` is `-1` when `2mθ = π`. -/
private theorem exp_two_mul_mul_pi_div_mul_I {m : ℝ} (hm : m ≠ 0) :
    exp (2 * (m : ℂ) * (π / (2 * m)) * I) = -1 := by
  have h : 2 * (m : ℂ) * (π / (2 * m)) = π := by
    field_simp
  rw [h, exp_pi_mul_I]

/-- **A left `T`-invariant function is orthogonal to the rows `m' ≠ 0`.** If `F` is invariant
under left translation by the torus, then `∫ F conj D^j_{m'm} = 0` for every left invariant
measure as soon as `m' ≠ 0`. -/
theorem integral_mul_conj_matrixElement_eq_zero_of_mul_left {μ : Measure SU2}
    [μ.IsMulLeftInvariant] {F : SU2 → ℂ} (hF : ∀ t ∈ torus, ∀ g, F (t * g) = F g) {d : ℕ}
    {i : Fin (d + 1)} (hi : magneticWeight d i ≠ 0) (k : Fin (d + 1)) :
    ∫ g, F g * conj (matrixElement d i k g) ∂μ = 0 := by
  refine integral_eq_zero_of_mul_left_eq_neg (g := torusExp (π / (2 * magneticWeight d i)))
    fun g ↦ ?_
  simp [hF _ (torusExp_mem_torus _), matrixElement_mul, exp_two_mul_mul_pi_div_mul_I hi]

/-- **A right `T`-invariant function is orthogonal to the columns `m ≠ 0`.** If `F` is invariant
under right translation by the torus, then `∫ F conj D^j_{m'm} = 0` for every right invariant
measure as soon as `m ≠ 0`. -/
theorem integral_mul_conj_matrixElement_eq_zero_of_mul_right {μ : Measure SU2}
    [μ.IsMulRightInvariant] {F : SU2 → ℂ} (hF : ∀ t ∈ torus, ∀ g, F (g * t) = F g) {d : ℕ}
    (i : Fin (d + 1)) {k : Fin (d + 1)} (hk : magneticWeight d k ≠ 0) :
    ∫ g, F g * conj (matrixElement d i k g) ∂μ = 0 := by
  refine integral_eq_zero_of_mul_right_eq_neg (g := torusExp (π / (2 * magneticWeight d k)))
    fun g ↦ ?_
  simp [hF _ (torusExp_mem_torus _), matrixElement_mul, exp_two_mul_mul_pi_div_mul_I hk]

/-- A bi-`T`-invariant function is orthogonal to every matrix element other than the central
ones `D^l_{00}`, for the normalized Haar measure. -/
private theorem integral_mul_conj_matrixElement_eq_zero_of_biInvariant {F : SU2 → ℂ}
    (hF : torus.BiInvariant F)
    (h0 : ∀ l : ℕ, ∫ g, F g * conj (matrixElement (2 * l) ⟨l, by omega⟩ ⟨l, by omega⟩ g)
      ∂haarProb SU2 = 0) (d : ℕ) (i k : Fin (d + 1)) :
    ∫ g, F g * conj (matrixElement d i k g) ∂haarProb SU2 = 0 := by
  by_cases hi : magneticWeight d i = 0
  · by_cases hk : magneticWeight d k = 0
    · -- both indices have weight zero: `d = 2 * i` and `k = i`
      obtain ⟨i, hi'⟩ := i
      obtain ⟨k, hk'⟩ := k
      rw [magneticWeight_def, sub_eq_zero] at hi hk
      have hd : d = 2 * i := by
        have : (d : ℝ) = 2 * i := by linarith
        exact_mod_cast this
      have hki : k = i := by exact_mod_cast hk.trans hi.symm
      subst hd hki
      exact h0 k
    · exact integral_mul_conj_matrixElement_eq_zero_of_mul_right (fun t ht g ↦ hF.mul_right g ht)
        i hk
  · exact integral_mul_conj_matrixElement_eq_zero_of_mul_left (fun t ht g ↦ hF.mul_left g ht) hi k

/-! ### The zonal spherical functions -/

/-- The normalized arc length on the torus: the image of `(2π)⁻¹ dt` on `(0, 2π]` under
`t ↦ torusExp t`. -/
private noncomputable def torusAverage : Measure torus :=
  (ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Set.Ioc 0 (2 * π))).map
    fun t : ℝ ↦ (⟨torusExp t, torusExp_mem_torus t⟩ : torus)

/-- Integrals against `torusAverage` are averages over `t ∈ [0, 2π]`. -/
private theorem integral_torusAverage {F : torus → ℂ} (hF : Continuous F) :
    ∫ k, F k ∂torusAverage =
      ((2 * π)⁻¹ : ℂ) * ∫ t in (0 : ℝ)..(2 * π), F ⟨torusExp t, torusExp_mem_torus t⟩ := by
  have hc : Continuous fun t : ℝ ↦ (⟨torusExp t, torusExp_mem_torus t⟩ : torus) :=
    continuous_torusExp.subtype_mk _
  rw [torusAverage, integral_map hc.aemeasurable hF.aestronglyMeasurable, integral_smul_measure,
    intervalIntegral.integral_of_le (by positivity),
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  push_cast
  rfl

/-- A continuous bi-`T`-invariant function with `φ 1 = 1` that satisfies the functional equation
over the torus is a spherical function for `torusAverage`. -/
private theorem isSphericalFunction_torusAverage {φ : SU2 → ℂ} (hφ : Continuous φ)
    (hφT : torus.BiInvariant φ) (h1 : φ 1 = 1)
    (hfe : ∀ g h, ((2 * π)⁻¹ : ℂ) * ∫ t in (0 : ℝ)..(2 * π), φ (g * torusExp t * h) = φ g * φ h) :
    torus.IsSphericalFunction torusAverage φ where
  continuous := hφ
  biInvariant := hφT
  map_one := h1
  integral_eq_mul g h := by
    rw [integral_torusAverage (by fun_prop)]
    exact hfe g h

/-- The central matrix element `D^l_{00}` is bi-`T`-invariant. -/
private theorem biInvariant_matrixElement (l : ℕ) :
    torus.BiInvariant (matrixElement (2 * l) ⟨l, by omega⟩ ⟨l, by omega⟩) := by
  refine Subgroup.biInvariant_iff.2 fun ⟨a, ha⟩ ⟨b, hb⟩ g ↦ ?_
  obtain ⟨θ, rfl⟩ := mem_torus_iff_exists_torusExp.1 ha
  obtain ⟨θ', rfl⟩ := mem_torus_iff_exists_torusExp.1 hb
  simp [matrixElement_mul]

/-- **The central matrix elements are eigenfunctions of convolution.** For every continuous
function `f` invariant under left translation by the torus and every left invariant measure `μ`
that is finite on compact sets, `f ⋆ₘ[μ] D^l_{00} = (∫ f conj D^l_{00}) • D^l_{00}`. -/
theorem mconvolution_matrixElement_eq_smul (l : ℕ) {μ : Measure SU2} [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] {f : SU2 → ℂ} (hf : Continuous f)
    (hfT : ∀ t ∈ torus, ∀ g, f (t * g) = f g) :
    f ⋆ₘ[μ] matrixElement (2 * l) ⟨l, by omega⟩ ⟨l, by omega⟩ =
      (∫ g, f g * conj (matrixElement (2 * l) ⟨l, by omega⟩ ⟨l, by omega⟩ g) ∂μ) •
        matrixElement (2 * l) ⟨l, by omega⟩ ⟨l, by omega⟩ := by
  have hs := isSphericalFunction_torusAverage (continuous_matrixElement _ _ _)
    (biInvariant_matrixElement l) (by simp [matrixElement_one])
    (integral_matrixElement_mul_torusExp_mul l _ _)
  rw [hs.mconvolution_eq_smul (isCompact_iff_compactSpace.2 (inferInstanceAs (CompactSpace torus)))
    hf (.of_compactSpace f) hfT, Measure.sphericalTransform_def]
  simp only [matrixElement_inv]

/-- **The zonal spherical functions of `(SU(2), T)`.** A continuous bi-`T`-invariant function
`φ` with `φ 1 = 1` is one of the central matrix elements `D^l_{00} = P_l(cos β)` if and only if
it is an eigenfunction of convolution on the left by every continuous bi-`T`-invariant function,
for the normalized Haar measure. -/
theorem exists_eq_matrixElement_iff_mconvolution_eq_smul {φ : SU2 → ℂ} (hφ : Continuous φ)
    (hφT : torus.BiInvariant φ) (h1 : φ 1 = 1) :
    (∃ l : ℕ, φ = matrixElement (2 * l) ⟨l, by omega⟩ ⟨l, by omega⟩) ↔
      ∀ f : SU2 → ℂ, Continuous f → torus.BiInvariant f →
        ∃ c : ℂ, f ⋆ₘ[haarProb SU2] φ = c • φ := by
  refine ⟨?_, fun H ↦ ?_⟩
  · rintro ⟨l, rfl⟩ f hf hfT
    exact ⟨_, mconvolution_matrixElement_eq_smul l hf fun t ht g ↦ hfT.mul_left g ht⟩
  -- convolving with `D^l_{00}` gives `c_l • φ = a_l • D^l_{00}`, with `a_l = ∫ φ conj D^l_{00}`
  have key (l : ℕ) : ∃ c : ℂ, c • φ =
      (∫ g, φ g * conj (matrixElement (2 * l) ⟨l, by omega⟩ ⟨l, by omega⟩ g) ∂haarProb SU2) •
        matrixElement (2 * l) ⟨l, by omega⟩ ⟨l, by omega⟩ := by
    obtain ⟨c, hc⟩ := H _ (continuous_matrixElement _ _ _) (biInvariant_matrixElement l)
    refine ⟨c, ?_⟩
    rw [← hc, mconvolution_comm_of_biInvariant _ (biInvariant_matrixElement l) hφT,
      mconvolution_matrixElement_eq_smul l hφ fun t ht g ↦ hφT.mul_left g ht]
  by_contra hne
  simp only [not_exists] at hne
  -- every coefficient `a_l` vanishes, since otherwise `φ = D^l_{00}`
  have ha (l : ℕ) :
      ∫ g, φ g * conj (matrixElement (2 * l) ⟨l, by omega⟩ ⟨l, by omega⟩ g) ∂haarProb SU2 = 0 := by
    by_contra ha
    obtain ⟨c, hc⟩ := key l
    have hc1 := congrFun hc 1
    simp only [Pi.smul_apply, smul_eq_mul, h1, matrixElement_one, ite_true, mul_one] at hc1
    rw [hc1] at hc
    exact hne l (smul_right_injective _ ha hc)
  -- so `φ` is orthogonal to every matrix element, and vanishes by the Plancherel formula
  have h0 := eq_zero_of_forall_integral_mul_conj_matrixElement_eq_zero hφ
    (integral_mul_conj_matrixElement_eq_zero_of_biInvariant hφT ha)
  simp [h0] at h1

/-- Averaging over `t ∈ [0, 2π]` is invariant under translating `torusExp t` by `torusExp s`. -/
private theorem integral_torusExp_add (ψ : SU2 → ℂ) (s : ℝ) :
    ∫ t in (0 : ℝ)..(2 * π), ψ (torusExp (t + s)) = ∫ t in (0 : ℝ)..(2 * π), ψ (torusExp t) := by
  have hper : Function.Periodic (fun t ↦ ψ (torusExp t)) (2 * π) := fun t ↦ by
    dsimp only
    rw [torusExp_add, (torusExp_eq_one_iff.2 ⟨1, by simp⟩ : torusExp (2 * π) = 1), mul_one]
  rw [intervalIntegral.integral_comp_add_right (fun t ↦ ψ (torusExp t)), zero_add, add_comm,
    hper.intervalIntegral_add_eq s 0, zero_add]

/-- **The zonal spherical functions through the functional equation.** A continuous function `φ`
on `SU(2)` with `φ 1 = 1` is one of the central matrix elements `D^l_{00}` if and only if it
satisfies `(2π)⁻¹ ∫_0^{2π} φ(g · torusExp t · h) dt = φ(g) φ(h)` for all `g` and `h`. No
invariance under the torus is assumed: the functional equation implies it. -/
theorem exists_eq_matrixElement_iff_integral_mul_torusExp_mul {φ : SU2 → ℂ} (hφ : Continuous φ)
    (h1 : φ 1 = 1) :
    (∃ l : ℕ, φ = matrixElement (2 * l) ⟨l, by omega⟩ ⟨l, by omega⟩) ↔
      ∀ g h, ((2 * π)⁻¹ : ℂ) * ∫ t in (0 : ℝ)..(2 * π), φ (g * torusExp t * h) = φ g * φ h := by
  refine ⟨fun ⟨l, hl⟩ ↦ hl ▸ integral_matrixElement_mul_torusExp_mul l _ _, fun hfe ↦ ?_⟩
  -- the functional equation at `g = 1` and at `h = 1` gives the invariance under the torus
  have hleft (s : ℝ) (h : SU2) : φ (torusExp s * h) = φ h := by
    have e₁ := hfe 1 (torusExp s * h)
    have e₂ := hfe 1 h
    simp only [one_mul, h1] at e₁ e₂
    rw [← e₁, ← e₂]
    simp_rw [← mul_assoc, ← torusExp_add]
    rw [integral_torusExp_add (fun k ↦ φ (k * h))]
  have hright (s : ℝ) (g : SU2) : φ (g * torusExp s) = φ g := by
    have e₁ := hfe (g * torusExp s) 1
    have e₂ := hfe g 1
    simp only [mul_one, h1] at e₁ e₂
    rw [← e₁, ← e₂]
    simp_rw [mul_assoc, ← torusExp_add, add_comm s]
    rw [integral_torusExp_add (fun k ↦ φ (g * k))]
  have hφT : torus.BiInvariant φ := Subgroup.biInvariant_iff.2 fun ⟨a, ha⟩ ⟨b, hb⟩ g ↦ by
    obtain ⟨θ, rfl⟩ := mem_torus_iff_exists_torusExp.1 ha
    obtain ⟨θ', rfl⟩ := mem_torus_iff_exists_torusExp.1 hb
    simp only [hright, hleft]
  -- so `φ` is spherical, an eigenfunction of convolution, and one of the `D^l_{00}`
  have hs := isSphericalFunction_torusAverage hφ hφT h1 hfe
  refine (exists_eq_matrixElement_iff_mconvolution_eq_smul hφ hφT h1).2 fun f hf hfT ↦ ?_
  exact ⟨_, hs.mconvolution_eq_smul
    (isCompact_iff_compactSpace.2 (inferInstanceAs (CompactSpace torus))) hf (.of_compactSpace f)
    fun t ht g ↦ hfT.mul_left g ht⟩

end TauCeti.SU2
