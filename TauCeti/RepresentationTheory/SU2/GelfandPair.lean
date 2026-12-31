/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.GelfandPair
public import TauCeti.RepresentationTheory.SU2.MatrixElement.Orthogonality

public import TauCeti.MeasureTheory.Group.Convolution.SphericalFunction

import TauCeti.MeasureTheory.Group.Circle
import TauCeti.MeasureTheory.Integral.ContinuousMap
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

* `TauCeti.SU2.exists_inv_eq_torus_mul_mul`: **Gel'fand's criterion**, `g⁻¹ ∈ T g T`.
* `TauCeti.SU2.mconvolution_comm_of_biInvariant`: bi-`T`-invariant functions commute under
  convolution, for every left invariant measure.
* `TauCeti.SU2.isGelfandPair_torus`: `(SU(2), T)` is a Gel'fand pair for every left invariant
  measure.
* `TauCeti.SU2.integral_mul_conj_matrixElement_eq_zero_of_mul_left`,
  `TauCeti.SU2.integral_mul_conj_matrixElement_eq_zero_of_mul_right`: a left (right)
  `T`-invariant function is orthogonal to the matrix elements `D_{m'm}` with `m' ≠ 0` (`m ≠ 0`).
* `TauCeti.SU2.integral_haarProb_torus_eq_intervalIntegral`: integrating over the torus is
  averaging over `torusExp t`, `t ∈ [0, 2π]`.
* `TauCeti.SU2.biInvariant_matrixElement_two_mul_self`,
  `TauCeti.SU2.isSphericalFunction_matrixElement_two_mul_self`: `D^l_{00}` is bi-`T`-invariant
  and a spherical function for the normalized Haar measure of the torus.
* `TauCeti.SU2.mconvolution_matrixElement_eq_smul`: `D^l_{0m}` is an eigenfunction of
  convolution by integrable left `T`-invariant functions.
* `TauCeti.SU2.exists_eq_matrixElement_iff_mconvolution_eq_smul`: the zonal spherical functions
  of `(SU(2), T)` are the `D^l_{00}`.
* `TauCeti.SU2.exists_eq_matrixElement_iff_integral_mul_torusExp_mul`: the continuous solutions
  `φ` of the functional equation with `φ 1 = 1` are the `D^l_{00}`.

## Implementation notes

Convolution is Tau Ceti's `MeasureTheory.mconvolution`, `(f ⋆ₘ[μ] h) x = ∫ y, f y * h (y⁻¹ * x) ∂μ`.
Commutativity is the general criterion
`MeasureTheory.mconvolution_comm_of_forall_inv_mem_doubleCoset` for inversion.

For integrable left `T`-invariant `f`, expanding `D^l_{0m}(y⁻¹ * x)` by matrix multiplication
and integrating against `f y` leaves only the weight-zero term by torus orthogonality.
This gives the same eigenvalue for every entry of the weight-zero row.
For the converse in the zonal characterization, convolution with `D^l_{00}` gives
`c_l φ = (∫ φ conj D^l_{00}) D^l_{00}` by commutativity. If every coefficient
`∫ φ conj D^l_{00}` vanished, `φ` would be orthogonal to every matrix element by
bi-invariance, and hence zero by the Plancherel formula.

For the functional equation, normalized Haar measure on the torus is the image of
`(2π)⁻¹ dt` on `(0, 2π]` under `t ↦ torusExp t`. Thus `Subgroup.isSphericalFunction_iff`
makes a continuous solution with `φ 1 = 1` spherical, and
`Subgroup.IsSphericalFunction.mconvolution_eq_smul` gives the eigenfunction property for
continuous left `T`-invariant inputs.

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

/-- **Gel'fand's criterion for `(SU(2), T)`.** Every `g⁻¹` lies in the double coset `T g T` of
the maximal torus `T`. -/
theorem exists_inv_eq_torus_mul_mul (g : SU2) :
    ∃ k₁ ∈ torus, ∃ k₂ ∈ torus, g⁻¹ = k₁ * g * k₂ := by
  obtain ⟨α, β, γ, -, -, -, rfl⟩ := exists_euler_eq g
  refine ⟨torusExp (π / 2 - γ / 2 - α / 2), torusExp_mem_torus _,
    torusExp (-(π / 2) - γ / 2 - α / 2), torusExp_mem_torus _, ?_⟩
  rw [torusExp_mul_euler, euler_mul_torusExp, euler_inv, euler_def (-γ), eulerMiddle_neg_eq_euler,
    torusExp_mul_euler, euler_mul_torusExp]
  congr 1 <;> ring

/-- **Bi-`T`-invariant functions commute under convolution**, for every left invariant measure
on `SU(2)`, such as the normalized Haar measure. The functions need not be continuous or
integrable. -/
theorem mconvolution_comm_of_biInvariant {𝕜 : Type*} [RCLike 𝕜] (μ : Measure SU2)
    [μ.IsMulLeftInvariant] {f h : SU2 → 𝕜} (hfT : torus.BiInvariant f)
    (hhT : torus.BiInvariant h) : f ⋆ₘ[μ] h = h ⋆ₘ[μ] f :=
  mconvolution_comm_of_forall_inv_mem_doubleCoset exists_inv_eq_torus_mul_mul hfT hhT

/-- **`(SU(2), T)` is a Gel'fand pair** for every left invariant measure: convolution of
continuous bi-`T`-invariant functions is commutative. -/
theorem isGelfandPair_torus (μ : Measure SU2) [μ.IsMulLeftInvariant] : μ.IsGelfandPair torus :=
  Measure.isGelfandPair_iff.2 fun _ _ _ _ hfT _ _ hhT ↦ mconvolution_comm_of_biInvariant μ hfT hhT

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

/-- **Integrals over the maximal torus.** Integrating a function against the normalized Haar
measure of the torus is averaging it over `torusExp t`, `t ∈ [0, 2π]`. No regularity is required
of the integrand. -/
theorem integral_haarProb_torus_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : torus → E) :
    ∫ k, F k ∂haarProb torus =
      (2 * π)⁻¹ • ∫ t in (0 : ℝ)..(2 * π), F ⟨torusExp t, torusExp_mem_torus t⟩ := by
  -- `torusContinuousMulEquiv` carries normalized arc length on the circle, the image of
  -- `(2π)⁻¹ dt` on `(0, 2π]`, to the normalized Haar measure of `T`
  have hexp := (measurePreserving_circleExp_restrict_Ioc 0).map_eq
  have hμ : (volume.restrict (Set.Ioc 0 (2 * π))).restrict (Set.Ioc 0 (0 + 2 * π)) =
      volume.restrict (Set.Ioc 0 (2 * π)) := by
    rw [zero_add, Measure.restrict_restrict_of_subset subset_rfl]
  rw [← measurePreserving_torusContinuousMulEquiv.integral_comp
      torusContinuousMulEquiv.toHomeomorph.measurableEmbedding,
    haarProb_circle_eq_normalizedCircleArcLength, normalizedCircleArcLength_def,
    integral_smul_measure, ← hexp, zero_add, integral_map_circleExp_of_restrict_Ioc hμ,
    intervalIntegral.integral_of_le (by positivity), ENNReal.toReal_ofReal (by positivity)]
  congr 2
  funext t
  exact congrArg F (Subtype.ext ((torusContinuousMulEquiv_apply _).trans (torusExp_def t).symm))

/-- The central matrix element `D^l_{00}` is bi-`T`-invariant. -/
theorem biInvariant_matrixElement_two_mul_self (l : ℕ) :
    torus.BiInvariant (matrixElement (2 * l) ⟨l, by omega⟩ ⟨l, by omega⟩) := by
  refine Subgroup.biInvariant_iff.2 fun ⟨a, ha⟩ ⟨b, hb⟩ g ↦ ?_
  obtain ⟨θ, rfl⟩ := mem_torus_iff_exists_torusExp.1 ha
  obtain ⟨θ', rfl⟩ := mem_torus_iff_exists_torusExp.1 hb
  simp [matrixElement_mul]

/-- **The central matrix element `D^l_{00}` is a spherical function** of `(SU(2), T)` for the
normalized Haar measure of the torus. -/
theorem isSphericalFunction_matrixElement_two_mul_self (l : ℕ) :
    torus.IsSphericalFunction (haarProb torus)
      (matrixElement (2 * l) ⟨l, by omega⟩ ⟨l, by omega⟩) where
  continuous := continuous_matrixElement _ _ _
  biInvariant := biInvariant_matrixElement_two_mul_self l
  map_one := by simp [matrixElement_one]
  integral_eq_mul g h := by
    rw [integral_haarProb_torus_eq_intervalIntegral, Complex.real_smul]
    push_cast
    exact integral_matrixElement_mul_torusExp_mul l _ _ g h

/-- **Every entry of the weight-zero row is a convolution eigenfunction.**
For a left invariant measure `μ`
and an integrable `f` that is invariant under left multiplication by the maximal torus,
`f ⋆ₘ[μ] D^l_{0m} = (∫ f · conj D^l_{00}) D^l_{0m}` for every `m = j - l`, where the weight `0`
is the index `l`. In particular `D^l_{00}` is an eigenfunction with eigenvalue given by the
spherical transform `μ.sphericalTransform D^l_{00} f = ∫ f · conj D^l_{00}`. -/
theorem mconvolution_matrixElement_eq_smul (l : ℕ) (j : Fin (2 * l + 1)) {μ : Measure SU2}
    [μ.IsMulLeftInvariant]
    {f : SU2 → ℂ} (hf : Integrable f μ) (hfT : ∀ k ∈ torus, ∀ g, f (k * g) = f g) :
    f ⋆ₘ[μ] matrixElement (2 * l) ⟨l, by omega⟩ j =
      μ.sphericalTransform (matrixElement (2 * l) ⟨l, by omega⟩ ⟨l, by omega⟩) f •
        matrixElement (2 * l) ⟨l, by omega⟩ j := by
  set o : Fin (2 * l + 1) := ⟨l, by omega⟩
  have hint (k : Fin (2 * l + 1)) :
      Integrable (fun h ↦ f h * matrixElement (2 * l) o k h⁻¹) μ :=
    hf.mul_continuous_of_compactSpace ((continuous_matrixElement _ o k).comp continuous_inv)
  have hw {k : Fin (2 * l + 1)} (hk : k ≠ o) : magneticWeight (2 * l) k ≠ 0 :=
    fun h ↦ hk (Fin.ext (by simpa [magneticWeight_two_mul, sub_eq_zero] using h))
  ext g
  rw [mconvolution_def, Pi.smul_apply, smul_eq_mul]
  simp_rw [matrixElement_mul (h := g), Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ fun k _ ↦ (hint k).mul_const _]
  simp_rw [integral_mul_const]
  rw [Finset.sum_eq_single o (fun k _ hk ↦ by
    simp only [matrixElement_inv, integral_mul_conj_matrixElement_eq_zero_of_mul_left hfT (hw hk),
      zero_mul]) (by simp)]
  rw [Measure.sphericalTransform_def]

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
    exact ⟨_, mconvolution_matrixElement_eq_smul l ⟨l, by omega⟩
      hf.integrable_of_compactSpace fun t ht g ↦ hfT.mul_left g ht⟩
  -- convolving with `D^l_{00}` gives `c_l • φ = a_l • D^l_{00}`, with `a_l = ∫ φ conj D^l_{00}`
  have key (l : ℕ) : ∃ c : ℂ, c • φ =
      (∫ g, φ g * conj (matrixElement (2 * l) ⟨l, by omega⟩ ⟨l, by omega⟩ g) ∂haarProb SU2) •
        matrixElement (2 * l) ⟨l, by omega⟩ ⟨l, by omega⟩ := by
    obtain ⟨c, hc⟩ := H _ (continuous_matrixElement _ _ _)
      (biInvariant_matrixElement_two_mul_self l)
    refine ⟨c, ?_⟩
    rw [← hc, mconvolution_comm_of_biInvariant _ (biInvariant_matrixElement_two_mul_self l) hφT,
      mconvolution_matrixElement_eq_smul l _ hφ.integrable_of_compactSpace
        (fun t ht g ↦ hφT.mul_left g ht), Measure.sphericalTransform_def]
    simp only [matrixElement_inv]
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
  have h0 : φ = 0 := (hφ.ae_eq_iff_eq _ continuous_zero).1
    (ae_eq_zero_of_forall_integral_mul_conj_matrixElement_eq_zero
      (hφ.memLp_of_hasCompactSupport (.of_compactSpace φ))
      (integral_mul_conj_matrixElement_eq_zero_of_biInvariant hφT ha))
  simp [h0] at h1

/-- **The zonal spherical functions through the functional equation.** A continuous function `φ`
on `SU(2)` with `φ 1 = 1` is one of the central matrix elements `D^l_{00}` if and only if it
satisfies `(2π)⁻¹ ∫_0^{2π} φ(g · torusExp t · h) dt = φ(g) φ(h)` for all `g` and `h`. No
invariance under the torus is assumed: the functional equation implies it. -/
theorem exists_eq_matrixElement_iff_integral_mul_torusExp_mul {φ : SU2 → ℂ} (hφ : Continuous φ)
    (h1 : φ 1 = 1) :
    (∃ l : ℕ, φ = matrixElement (2 * l) ⟨l, by omega⟩ ⟨l, by omega⟩) ↔
      ∀ g h, ((2 * π)⁻¹ : ℂ) * ∫ t in (0 : ℝ)..(2 * π), φ (g * torusExp t * h) = φ g * φ h := by
  refine ⟨fun ⟨l, hl⟩ ↦ hl ▸ integral_matrixElement_mul_torusExp_mul l _ _, fun hfe ↦ ?_⟩
  -- the functional equation makes `φ` spherical, in particular bi-`T`-invariant
  have hs : torus.IsSphericalFunction (haarProb torus) φ :=
    (Subgroup.isSphericalFunction_iff hφ).2 ⟨⟨1, by simp [h1]⟩, fun g h ↦ by
      rw [integral_haarProb_torus_eq_intervalIntegral, Complex.real_smul]
      push_cast
      exact hfe g h⟩
  -- so `φ` is an eigenfunction of convolution, and one of the `D^l_{00}`
  refine (exists_eq_matrixElement_iff_mconvolution_eq_smul hφ hs.biInvariant h1).2
    fun f hf hfT ↦ ?_
  exact ⟨_, hs.mconvolution_eq_smul
    (isCompact_iff_compactSpace.2 (inferInstanceAs (CompactSpace torus))) hf (.of_compactSpace f)
    fun t ht g ↦ hfT.mul_left g ht⟩

end TauCeti.SU2
