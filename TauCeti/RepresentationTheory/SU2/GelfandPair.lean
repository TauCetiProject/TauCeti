/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.GelfandPair
public import TauCeti.RepresentationTheory.SU2.Borel
public import TauCeti.RepresentationTheory.SU2.MatrixElement.Basic
import TauCeti.RepresentationTheory.SU2.Euler.Basic

/-!
# `(SU(2), T)` is a Gel'fand pair

Let `T = {torusExp θ}` be the maximal torus of `SU(2)` (`TauCeti.SU2.torus`). In Euler angles
`g = g_α b_β g_γ`, conjugation by `D = torusExp (π / 2) = diag(i, -i)` reverses the middle factor,
`D b_β D⁻¹ = b_{-β}`, so every `g⁻¹` lies in the double coset `T g T`
(`TauCeti.SU2.exists_torus_mul_mul_eq_inv`). By Gel'fand's trick with the inversion
(`MeasureTheory.mconvolution_comm_of_inv_mem_doubleCoset`), the convolution
`(f ⋆ₘ[μ] h) x = ∫ y, f y * h (y⁻¹ * x) ∂μ` of bi-`T`-invariant functions is commutative for every
left invariant measure `μ`, for instance for the normalized Haar measure `TauCeti.haarProb SU2`,
so `(SU(2), T)` is a Gel'fand pair.

The zonal matrix element `D^l_{00}` of integral spin `l` is bi-`T`-invariant, and it is an
eigenfunction of convolution by every integrable left `T`-invariant `f`, with eigenvalue
`∫ f · conj D^l_{00}`: more generally `f ⋆ₘ[μ] D^l_{0m} = (∫ f · conj D^l_{00}) D^l_{0m}`, since
left `T`-invariance of `f` kills the integrals `∫ f(h) D^l_{0k}(h⁻¹) dh` of the weights `k ≠ 0`.
The functional equation of `D^l_{00}` is the case `m' = m = 0` of
`TauCeti.SU2.integral_matrixElement_mul_torusExp_mul`.

## Main results

* `TauCeti.SU2.exists_torus_mul_mul_eq_inv`: Gel'fand's criterion, `g⁻¹ ∈ T g T`.
* `TauCeti.SU2.mconvolution_comm`: bi-`T`-invariant functions commute under convolution.
* `TauCeti.SU2.isGelfandPair_torus`: `(SU(2), T)` is a Gel'fand pair for every left invariant
  measure.
* `TauCeti.SU2.integral_mul_matrixElement_inv_eq_zero`: for left `T`-invariant `f`,
  `∫ f(h) D^j_{m'm}(h⁻¹) dh = 0` when `m ≠ 0`.
* `TauCeti.SU2.biInvariant_matrixElement_zonal`: `D^l_{00}` is bi-`T`-invariant.
* `TauCeti.SU2.mconvolution_matrixElement_eq_smul`:
  `f ⋆ₘ[μ] D^l_{0m} = (∫ f · conj D^l_{00}) D^l_{0m}` for integrable left `T`-invariant `f`.

## References

* J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, CBMS Regional
  Conference Series in Mathematics 42, AMS, 1980, §§6–7, pp. 18–21.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, Ch. 8.
* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.3.11, p. 297.
-/

public section

open MeasureTheory Complex
open scoped Real ComplexConjugate

namespace TauCeti.SU2

/-- **Gel'fand's criterion for `(SU(2), T)`.** Every `g⁻¹` lies in the double coset `T g T` of
the maximal torus `T`. -/
theorem exists_torus_mul_mul_eq_inv (g : SU2) :
    ∃ k₁ ∈ torus, ∃ k₂ ∈ torus, k₁ * g * k₂ = g⁻¹ := by
  obtain ⟨α, β, γ, -, -, -, rfl⟩ := exists_euler_eq g
  have hT {θ : ℝ} := torusExp_mem_torus θ
  refine ⟨(torusExp (γ / 2))⁻¹ * torusExp (π / 2) * (torusExp (α / 2))⁻¹,
    mul_mem (mul_mem (inv_mem hT) hT) (inv_mem hT),
    (torusExp (γ / 2))⁻¹ * (torusExp (π / 2))⁻¹ * (torusExp (α / 2))⁻¹,
    mul_mem (mul_mem (inv_mem hT) (inv_mem hT)) (inv_mem hT), ?_⟩
  rw [euler_def, mul_inv_rev, mul_inv_rev, ← eulerMiddle_neg,
    ← torusExp_pi_div_two_mul_eulerMiddle_mul_inv]
  group

/-- **The bi-`T`-invariant functions commute.** For every left invariant measure `μ` on `SU(2)`,
for instance the normalized Haar measure, the convolution of two functions that are invariant
under left and right multiplication by the maximal torus is commutative. -/
theorem mconvolution_comm {𝕜 : Type*} [RCLike 𝕜] (μ : Measure SU2) [μ.IsMulLeftInvariant]
    {f₁ f₂ : SU2 → 𝕜} (hT₁ : torus.BiInvariant f₁) (hT₂ : torus.BiInvariant f₂) :
    f₁ ⋆ₘ[μ] f₂ = f₂ ⋆ₘ[μ] f₁ :=
  mconvolution_comm_of_inv_mem_doubleCoset (fun g ↦
    let ⟨k₁, h₁, k₂, h₂, h⟩ := exists_torus_mul_mul_eq_inv g; ⟨k₁, h₁, k₂, h₂, h.symm⟩) hT₁ hT₂

/-- **`(SU(2), T)` is a Gel'fand pair** for the maximal torus `T` and every left invariant
measure on `SU(2)`. -/
theorem isGelfandPair_torus (μ : Measure SU2) [μ.IsMulLeftInvariant] : μ.IsGelfandPair torus :=
  Measure.isGelfandPair_iff.2 fun _ _ _ _ hf _ _ hh ↦ mconvolution_comm μ hf hh

/-- If `f` is invariant under left multiplication by the maximal torus, then
`∫ f(h) D^j_{m'm}(h⁻¹) dh = 0` for every left invariant measure whenever the magnetic quantum
number `m = j - d / 2` is not `0`. -/
theorem integral_mul_matrixElement_inv_eq_zero (μ : Measure SU2) [μ.IsMulLeftInvariant]
    {f : SU2 → ℂ} (hfT : ∀ k ∈ torus, ∀ g, f (k * g) = f g) {d : ℕ} (i j : Fin (d + 1))
    (hj : magneticWeight d j ≠ 0) :
    ∫ h, f h * matrixElement d i j h⁻¹ ∂μ = 0 := by
  -- translating by `(torusExp θ)⁻¹` multiplies the integral by `e^{2imθ}`, `m = magneticWeight d j`
  have key (θ : ℝ) : (∫ h, f h * matrixElement d i j h⁻¹ ∂μ) *
      Complex.exp (2 * magneticWeight d j * θ * Complex.I) =
        ∫ h, f h * matrixElement d i j h⁻¹ ∂μ := by
    rw [← integral_mul_const]
    conv_rhs => rw [← integral_mul_left_eq_self _ (torusExp θ)⁻¹]
    refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
    simp only [hfT _ (inv_mem (torusExp_mem_torus θ)), mul_inv_rev, inv_inv, matrixElement_mul,
      matrixElement_torusExp, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      mul_assoc]
  have h := key (π / (2 * magneticWeight d j))
  rw [show 2 * (magneticWeight d j : ℂ) * ((π / (2 * magneticWeight d j) : ℝ) : ℂ) = π by
    push_cast
    field_simp [show (magneticWeight d j : ℂ) ≠ 0 by exact_mod_cast hj],
    Complex.exp_pi_mul_I, mul_neg_one] at h
  exact CharZero.neg_eq_self_iff.1 h

/-- The zonal matrix element `D^l_{00}` of integral spin `l` is invariant under left and right
multiplication by the maximal torus. -/
theorem biInvariant_matrixElement_zonal (l : ℕ) :
    torus.BiInvariant (matrixElement (2 * l) ⟨l, by omega⟩ ⟨l, by omega⟩) := by
  refine Subgroup.biInvariant_iff.2 ?_
  rintro ⟨a, ha⟩ ⟨b, hb⟩ x
  obtain ⟨θ, rfl⟩ := mem_torus_iff_exists_torusExp.1 ha
  obtain ⟨φ, rfl⟩ := mem_torus_iff_exists_torusExp.1 hb
  have h0 : magneticWeight (2 * l) l = 0 := by
    rw [magneticWeight_def]
    push_cast
    ring
  simp [matrixElement_mul, h0]

/-- **The zonal matrix elements are convolution eigenfunctions.** For a left invariant measure `μ`
and an integrable `f` that is invariant under left multiplication by the maximal torus,
`f ⋆ₘ[μ] D^l_{0m} = (∫ f · conj D^l_{00}) D^l_{0m}` for every `m = j - l`, where the weight `0`
is the index `l`. In particular `D^l_{00}` is an eigenfunction with eigenvalue
`∫ f · conj D^l_{00}`. -/
theorem mconvolution_matrixElement_eq_smul (μ : Measure SU2) [μ.IsMulLeftInvariant]
    {f : SU2 → ℂ} (hf : Integrable f μ) (hfT : ∀ k ∈ torus, ∀ g, f (k * g) = f g) (l : ℕ)
    (j : Fin (2 * l + 1)) :
    f ⋆ₘ[μ] matrixElement (2 * l) ⟨l, by omega⟩ j =
      (∫ h, f h * conj (matrixElement (2 * l) ⟨l, by omega⟩ ⟨l, by omega⟩ h) ∂μ) •
        matrixElement (2 * l) ⟨l, by omega⟩ j := by
  set o : Fin (2 * l + 1) := ⟨l, by omega⟩
  have hint (k : Fin (2 * l + 1)) :
      Integrable (fun h ↦ f h * matrixElement (2 * l) o k h⁻¹) μ := by
    have hc := (continuous_matrixElement _ o k).comp continuous_inv
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support (.of_compactSpace _)
    exact hf.mul_bdd hc.aestronglyMeasurable (ae_of_all _ hC)
  have hw {k : Fin (2 * l + 1)} (hk : k ≠ o) : magneticWeight (2 * l) k ≠ 0 := fun h ↦ hk <| by
    rw [magneticWeight_def, sub_eq_zero] at h
    push_cast at h
    have hkl : (k : ℝ) = l := by linarith
    exact Fin.ext (by exact_mod_cast hkl)
  ext g
  rw [mconvolution_def, Pi.smul_apply, smul_eq_mul]
  simp_rw [matrixElement_mul (h := g), Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ fun k _ ↦ (hint k).mul_const _]
  simp_rw [integral_mul_const]
  rw [Finset.sum_eq_single o (fun k _ hk ↦ by
    rw [integral_mul_matrixElement_inv_eq_zero μ hfT o k (hw hk), zero_mul]) (by simp)]
  simp only [matrixElement_inv]

end TauCeti.SU2
