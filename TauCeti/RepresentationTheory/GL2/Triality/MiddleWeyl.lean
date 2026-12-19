/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.LinearAlgebra.Matrix.Determinant.Polarization
public import TauCeti.NumberTheory.LocalField.AddChar.PartialFourier
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.RepresentationTheory.GL2.Triality.Kernel
import TauCeti.LinearAlgebra.Matrix.Kronecker.MulLeftMulRight
import TauCeti.NumberTheory.LocalField.Haar.Module
import TauCeti.NumberTheory.LocalField.Units.Decomposition
import TauCeti.Topology.Algebra.Group.Shear

/-!
# The middle Weyl operator on the triality kernel

Let `K` be a nonarchimedean local field, `ψ` a nontrivial continuous additive character of `K`,
`B = Matrix.detFinTwoBilin K` the determinant pairing `B(m, n) = tr m tr n - tr (m n)` on
`M₂(K)` and `μ` an additive Haar measure on `M₂(K)`. The triality kernel of Dor is the space
`Y = S(M₂(K) × Kˣ)` of locally constant compactly supported functions `Ψ(m, y)`. The middle copy of
`GL₂(K)` acts on it, and the Weyl element `w = !![0, -1; 1, 0]` acts by the negative `B`-Fourier
transform in `m` for the character `ψ(y ·)`, normalized by `|y|²`:

`(w Ψ)(m, y) = |y|² ∫ ψ(-y B(m, n)) Ψ(n, y) dμ(n)`.

This file constructs this operator, `TauCeti.GL2Triality.middleWeyl`, and proves that for the
self-dual measure of `ψ` and `B` its square is the reflection `Ψ(m, y) ↦ Ψ(-m, y)`, the action of
`w² = -1`. The operator is the partial Fourier transform in `m`
(`LocallyConstant.compactlySupportedPartialFourier`) evaluated at `(y m, y)` and multiplied by
`|y|²`. Dilating by `y` scales the transform by `|y|⁻⁴`, since `M₂(K)` has dimension four, and the
two factors `|y|²` in the square cancel this exactly.

For every additive Haar measure `μ`, the operator commutes with the outer actions
`(g₁, g₃) · Ψ (m, y) = Ψ (g₁⁻¹ m g₃⁻ᵀ, y det (g₁ g₃))` of `GL₂(K) × GL₂(K)`
(`TauCeti.GL2Triality.outerRep`) and with the transpose symmetry `Ψ (m, y) ↦ Ψ (mᵀ, y)`
(`TauCeti.GL2Triality.kernelTranspose`). For the outer actions, the substitution `n = g₁ n' g₃ᵀ`
has Jacobian `|det (g₁ g₃)|²` and turns `B(m, n)` into `det (g₁ g₃) B(g₁⁻¹ m g₃⁻ᵀ, n')`, since `B`
is the polarization of the determinant (`Matrix.detFinTwoBilin_mul_mul`); the Jacobian is the
factor by which `|y det (g₁ g₃)|²` exceeds `|y|²`. For the transpose, `B(mᵀ, nᵀ) = B(m, n)` and
transposition preserves `μ`. The outer actions and the transpose also commute with the middle
mirabolic action (`TauCeti.GL2Triality.commute_outerRep_mirabolicRep`,
`TauCeti.GL2Triality.kernelTranspose_mirabolicRep_apply`), and the mirabolic subgroup together
with `w` generates `GL₂(K)`. So both commute with the operators of a generating set of the middle
copy of `GL₂(K)`; the middle action itself is not assembled here.

## Main definitions

* `TauCeti.GL2Triality.middleWeyl`: the operator `w` as a `ℂ`-linear endomorphism of
  `S(M₂(K) × Kˣ)`.

## Main results

* `TauCeti.GL2Triality.middleWeyl_apply`: the explicit integral formula.
* `TauCeti.GL2Triality.middleWeyl_middleWeyl`: for the self-dual measure, `w² Ψ(m, y) = Ψ(-m, y)`.
* `TauCeti.GL2Triality.middleWeyl_bijective`: for the self-dual measure, `w` is a bijection.
* `TauCeti.GL2Triality.middleWeyl_outerRep_apply`,
  `TauCeti.GL2Triality.commute_outerRep_middleWeyl`: `w` commutes with the outer actions.
* `TauCeti.GL2Triality.kernelTranspose_middleWeyl_apply`: `w` commutes with the transpose.

## References

* Gal Dor, *Exotic Monoidal Structures and Abstractly Automorphic Representations for GL(2)*,
  Forum of Mathematics, Pi 11 (2023), e20, Construction 2.13 and Examples 2.14–2.15.
-/

public section

open MeasureTheory ValuativeRel LocallyConstant VectorFourier

namespace TauCeti.GL2Triality

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The dilation `(m, y) ↦ (y m, y)` of `M₂(K) × Kˣ`, the shear `TauCeti.prodSMulHomeomorph` with
the factors exchanged. -/
private noncomputable def dilation :
    Matrix (Fin 2) (Fin 2) K × Kˣ ≃ₜ Matrix (Fin 2) (Fin 2) K × Kˣ :=
  (Homeomorph.prodComm _ _).trans <|
    (prodSMulHomeomorph (Y := Matrix (Fin 2) (Fin 2) K) id continuous_id).trans
      (Homeomorph.prodComm _ _)

private theorem dilation_apply (p : Matrix (Fin 2) (Fin 2) K × Kˣ) :
    dilation p = (p.2 • p.1, p.2) := by
  simp [dilation]

/-- The function `(m, y) ↦ |y|²` on `M₂(K) × Kˣ`, locally constant because the normalized
absolute value is locally constant on `Kˣ`. -/
private noncomputable def absSq : LocallyConstant (Matrix (Fin 2) (Fin 2) K × Kˣ) ℂ where
  toFun p := ((normalizedAbsoluteValue K (p.2 : K) : ℝ) : ℂ) ^ 2
  isLocallyConstant :=
    ((isLocallyConstant_normalizedAbsoluteValue_units K).comp
      fun r : ℚ≥0 ↦ ((r : ℝ) : ℂ) ^ 2).comp_continuous continuous_snd

private theorem absSq_apply (p : Matrix (Fin 2) (Fin 2) K × Kˣ) :
    absSq p = ((normalizedAbsoluteValue K (p.2 : K) : ℝ) : ℂ) ^ 2 :=
  (rfl)

/-- The operator `Φ ↦ ((m, y) ↦ |y|² Φ(y m, y))` on `S(M₂(K) × Kˣ)`. -/
private noncomputable def dilateMul :
    compactlySupported ℂ (Matrix (Fin 2) (Fin 2) K × Kˣ) ℂ →ₗ[ℂ]
      compactlySupported ℂ (Matrix (Fin 2) (Fin 2) K × Kˣ) ℂ where
  toFun Φ := compactlySupported.smulLocallyConstant
    ⟨(Φ : LocallyConstant (Matrix (Fin 2) (Fin 2) K × Kˣ) ℂ).comap
      (dilation (K := K)).toContinuousMap,
      mem_compactlySupported.2 <| (mem_compactlySupported.1 Φ.property).comp_homeomorph dilation⟩
    absSq
  map_add' Φ Φ' := compactlySupported.ext fun p ↦ by simp [add_mul]
  map_smul' c Φ := compactlySupported.ext fun p ↦ by simp [mul_assoc]

private theorem dilateMul_apply (Φ : compactlySupported ℂ (Matrix (Fin 2) (Fin 2) K × Kˣ) ℂ)
    (m : Matrix (Fin 2) (Fin 2) K) (y : Kˣ) :
    (dilateMul Φ : LocallyConstant _ ℂ) (m, y) =
      ((normalizedAbsoluteValue K (y : K) : ℝ) : ℂ) ^ 2 * (Φ : LocallyConstant _ ℂ) (y • m, y) :=
  (compactlySupported.smulLocallyConstant_apply _ _ _).trans <| by
    rw [smul_eq_mul, mul_comm]
    exact congrArg₂ (· * ·) (absSq_apply (m, y)) (congrArg _ (dilation_apply (m, y)))

variable [MeasurableSpace K] [BorelSpace K] {ψ : AddChar K Circle} (hψ : Continuous ψ) (h1 : ψ ≠ 1)
  (μ : Measure (Matrix (Fin 2) (Fin 2) K))

/-- **The middle Weyl operator on the triality kernel.** For a continuous nontrivial `ψ` and a
translation invariant measure `μ` on `M₂(K)`, finite on compact sets, the operator
`Ψ ↦ ((m, y) ↦ |y|² ∫ ψ(-y B(m, n)) Ψ(n, y) dμ(n))` on `S(M₂(K) × Kˣ)`, where `B` is the
determinant pairing (`middleWeyl_apply`). -/
noncomputable def middleWeyl [μ.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ] :
    compactlySupported ℂ (Matrix (Fin 2) (Fin 2) K × Kˣ) ℂ →ₗ[ℂ]
      compactlySupported ℂ (Matrix (Fin 2) (Fin 2) K × Kˣ) ℂ :=
  dilateMul ∘ₗ
    compactlySupportedPartialFourier hψ h1 Matrix.instIsPerfPairDetFinTwoBilin.nondegenerate μ

/-- The middle Weyl operator is `|y|²` times the partial Fourier transform in `m` at `(y m, y)`. -/
private theorem middleWeyl_apply_eq [μ.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ]
    (Ψ : compactlySupported ℂ (Matrix (Fin 2) (Fin 2) K × Kˣ) ℂ) (m : Matrix (Fin 2) (Fin 2) K)
    (y : Kˣ) :
    (middleWeyl hψ h1 μ Ψ : LocallyConstant _ ℂ) (m, y) =
      ((normalizedAbsoluteValue K (y : K) : ℝ) : ℂ) ^ 2 *
        fourierIntegral ψ μ (Matrix.detFinTwoBilin K)
          (fun n ↦ (Ψ : LocallyConstant _ ℂ) (n, y)) (y • m) := by
  rw [middleWeyl, LinearMap.comp_apply, dilateMul_apply, compactlySupportedPartialFourier_apply]

/-- **The integral formula** `(w Ψ)(m, y) = |y|² ∫ ψ(-y B(m, n)) Ψ(n, y) dμ(n)`. -/
theorem middleWeyl_apply [μ.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ]
    (Ψ : compactlySupported ℂ (Matrix (Fin 2) (Fin 2) K × Kˣ) ℂ) (m : Matrix (Fin 2) (Fin 2) K)
    (y : Kˣ) :
    (middleWeyl hψ h1 μ Ψ : LocallyConstant _ ℂ) (m, y) =
      ((normalizedAbsoluteValue K (y : K) : ℝ) : ℂ) ^ 2 *
        ∫ n, ψ (-((y : K) * Matrix.detFinTwoBilin K m n)) • (Ψ : LocallyConstant _ ℂ) (n, y)
          ∂μ := by
  rw [middleWeyl_apply_eq, fourierIntegral]
  congr 2
  ext n
  rw [Units.smul_def, map_smul, smul_eq_mul, Matrix.isSymm_detFinTwoBilin.eq n m]

/-- **The square of the middle Weyl operator** is the reflection `Ψ(m, y) ↦ Ψ(-m, y)`, the action
of `w² = -1`, when `μ` is the self-dual Haar measure of `ψ` and the determinant pairing, that is,
when `μ(L) μ(L^∨) = 1` for every lattice `L` of `M₂(K)`. -/
theorem middleWeyl_middleWeyl [μ.IsAddHaarMeasure]
    (hvol : ∀ L : Submodule 𝒪[K] (Matrix (Fin 2) (Fin 2) K), L.IsFullLattice K →
      μ.real L * μ.real (L.characterAnnihilator ψ (Matrix.detFinTwoBilin K)) = 1)
    (Ψ : compactlySupported ℂ (Matrix (Fin 2) (Fin 2) K × Kˣ) ℂ) (m : Matrix (Fin 2) (Fin 2) K)
    (y : Kˣ) :
    (middleWeyl hψ h1 μ (middleWeyl hψ h1 μ Ψ) : LocallyConstant _ ℂ) (m, y) =
      (Ψ : LocallyConstant _ ℂ) (-m, y) := by
  set B := Matrix.detFinTwoBilin K
  set g : Matrix (Fin 2) (Fin 2) K → ℂ := fun n ↦ (Ψ : LocallyConstant _ ℂ) (n, y)
  set c : ℂ := ((normalizedAbsoluteValue K (y : K) : ℝ) : ℂ) with hcdef
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.2 (coe_normalizedAbsoluteValue_pos y).ne'
  have hflip : B.flip = B := LinearMap.BilinForm.isSymm_iff_flip.mp Matrix.isSymm_detFinTwoBilin
  have hdim : Module.finrank K (Matrix (Fin 2) (Fin 2) K) = 4 := by
    simp [Module.finrank_matrix]
  -- The inner operator is `|y|²` times the transform of `g` dilated by `y`.
  have hinner : (fun n ↦ (middleWeyl hψ h1 μ Ψ : LocallyConstant _ ℂ) (n, y)) =
      (c ^ 2) • fun n ↦ fourierIntegral ψ μ B g (y • n) :=
    funext fun n ↦ middleWeyl_apply_eq hψ h1 μ Ψ n y
  -- Dilating by `y` scales the transform by `|y|⁻⁴` and dilates the frequency by `y⁻¹`.
  have hdil := AddChar.fourierIntegral_comp_smul_of_isNonarchimedeanLocalField ψ μ B
    (fourierIntegral ψ μ B g) y (y • m)
  -- Fourier inversion for the symmetric pairing `B`, applied to the slice `g` of `Ψ` at `y`.
  have hg : ⇑(compactlySupported.sliceLeft ℂ ℂ y Ψ : LocallyConstant _ ℂ) = g :=
    funext (compactlySupported.sliceLeft_apply y Ψ)
  have hinv := congrFun (fourierIntegral_fourierIntegral_of_isLocallyConstant hψ h1
    Matrix.instIsPerfPairDetFinTwoBilin.nondegenerate μ μ hvol
    (f := ⇑(compactlySupported.sliceLeft ℂ ℂ y Ψ : LocallyConstant _ ℂ))
    (LocallyConstant.isLocallyConstant _)
    (mem_compactlySupported.1 (compactlySupported.sliceLeft ℂ ℂ y Ψ).property)) m
  rw [hflip, hg] at hinv
  rw [middleWeyl_apply_eq, hinner, fourierIntegral_const_smul, Pi.smul_apply, hdil, inv_smul_smul,
    hinv, hdim]
  simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
  -- The two `|y|²` factors cancel the factor `|y|⁻⁴` of the dilation.
  have hcancel : c ^ 2 * (c ^ 2 * (c ^ 4)⁻¹) = 1 := by field_simp
  rw [← hcdef, ← mul_assoc, ← mul_assoc, mul_assoc (c ^ 2), hcancel, one_mul]

/-- The fourth power of the middle Weyl operator is the identity, for the self-dual measure. -/
private theorem middleWeyl_four [μ.IsAddHaarMeasure]
    (hvol : ∀ L : Submodule 𝒪[K] (Matrix (Fin 2) (Fin 2) K), L.IsFullLattice K →
      μ.real L * μ.real (L.characterAnnihilator ψ (Matrix.detFinTwoBilin K)) = 1)
    (Ψ : compactlySupported ℂ (Matrix (Fin 2) (Fin 2) K × Kˣ) ℂ) :
    middleWeyl hψ h1 μ (middleWeyl hψ h1 μ (middleWeyl hψ h1 μ (middleWeyl hψ h1 μ Ψ))) = Ψ :=
  compactlySupported.ext fun ⟨m, y⟩ ↦ by
    rw [middleWeyl_middleWeyl hψ h1 μ hvol, middleWeyl_middleWeyl hψ h1 μ hvol, neg_neg]

/-- **The middle Weyl operator is a bijection** of `S(M₂(K) × Kˣ)` for the self-dual measure of
`ψ` and the determinant pairing: its fourth power is the identity. -/
theorem middleWeyl_bijective [μ.IsAddHaarMeasure]
    (hvol : ∀ L : Submodule 𝒪[K] (Matrix (Fin 2) (Fin 2) K), L.IsFullLattice K →
      μ.real L * μ.real (L.characterAnnihilator ψ (Matrix.detFinTwoBilin K)) = 1) :
    Function.Bijective (middleWeyl hψ h1 μ) :=
  Function.bijective_iff_has_inverse.2
    ⟨fun Ψ ↦ middleWeyl hψ h1 μ (middleWeyl hψ h1 μ (middleWeyl hψ h1 μ Ψ)),
      middleWeyl_four hψ h1 μ hvol, middleWeyl_four hψ h1 μ hvol⟩

/-! ### Commutation with the outer actions and the transpose -/

section Commute

open Matrix

/-- **The middle Weyl operator commutes with the outer actions**:
`w ((g₁, g₃) · Ψ) = (g₁, g₃) · (w Ψ)`, for every additive Haar measure `μ`. -/
theorem middleWeyl_outerRep_apply [μ.IsAddHaarMeasure] (g : GL (Fin 2) K × GL (Fin 2) K)
    (Ψ : KernelSpace K) :
    middleWeyl hψ h1 μ (outerRep K g Ψ) = outerRep K g (middleWeyl hψ h1 μ Ψ) := by
  refine compactlySupported.ext fun ⟨m, y⟩ ↦ ?_
  set d := GeneralLinearGroup.det g.1 * GeneralLinearGroup.det g.2 with hd
  set A := ((g.1⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * m *
    ((g.2⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)ᵀ with hA
  rw [middleWeyl_apply, outerRep_apply_apply, middleWeyl_apply]
  simp only [outerRep_apply_apply]
  set f : Matrix (Fin 2) (Fin 2) K → ℂ := fun n ↦ ψ (-((y : K) * Matrix.detFinTwoBilin K m n)) •
      (Ψ : LocallyConstant _ ℂ)
        (((g.1⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * n *
          ((g.2⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)ᵀ, y * d) with hf
  -- The change of variables `n = g₁ n' g₃ᵀ`, of determinant `det (g₁ g₃) ^ 2`.
  set T : Matrix (Fin 2) (Fin 2) K ≃ₗ[K] Matrix (Fin 2) (Fin 2) K :=
    ((GeneralLinearGroup.transposeMulEquiv (Fin 2) g.2).unop.mulRightLinearEquiv K).trans
      (g.1.mulLeftLinearEquiv K _) with hT
  have hTapply (n : Matrix (Fin 2) (Fin 2) K) :
      T n = (g.1 : Matrix (Fin 2) (Fin 2) K) * n * (g.2 : Matrix (Fin 2) (Fin 2) K)ᵀ := by
    simp [hT, Matrix.mul_assoc]
  have hdetT : LinearMap.det (T : Matrix (Fin 2) (Fin 2) K →ₗ[K] _) = (d : K) ^ 2 := by
    have hR : ((GeneralLinearGroup.transposeMulEquiv (Fin 2) g.2).unop.mulRightLinearEquiv K :
        Matrix (Fin 2) (Fin 2) K →ₗ[K] _) =
        LinearMap.mulRight K (g.2 : Matrix (Fin 2) (Fin 2) K)ᵀ :=
      LinearMap.ext fun n ↦ by simp
    rw [hT, LinearEquiv.coe_trans, Units.toLinearMap_mulLeftLinearEquiv, hR,
      det_mulLeft_comp_mulRight, det_transpose, Fintype.card_fin, ← mul_pow]
    simp [hd]
  have hcov := Measure.integral_comp_linearEquiv_addHaar_of_isNonarchimedeanLocalField μ T f
  -- In the new variable the pairing becomes `det (g₁ g₃) B(g₁⁻¹ m g₃⁻ᵀ, n')`.
  have hfT : (fun n ↦ f (T n)) = fun n ↦
      ψ (-(((y * d : Kˣ) : K) * Matrix.detFinTwoBilin K A n)) •
        (Ψ : LocallyConstant _ ℂ) (n, y * d) := by
    funext n
    have hm : m = (g.1 : Matrix (Fin 2) (Fin 2) K) * A * (g.2 : Matrix (Fin 2) (Fin 2) K)ᵀ := by
      simp [hA, Matrix.mul_assoc, ← Matrix.transpose_mul]
    have hn : ((g.1⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
        ((g.1 : Matrix (Fin 2) (Fin 2) K) * n * (g.2 : Matrix (Fin 2) (Fin 2) K)ᵀ) *
        ((g.2⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)ᵀ = n := by
      simp [Matrix.mul_assoc, ← Matrix.transpose_mul]
    simp only [hf, hTapply]
    rw [hm, detFinTwoBilin_mul_mul, det_transpose, hn]
    simp only [hd, Units.val_mul, GeneralLinearGroup.val_det_apply, mul_assoc]
  -- The Jacobian `|det (g₁ g₃)|²` cancels the factor `|det (g₁ g₃)|²` in `|y det (g₁ g₃)|²`.
  have hd0 : ((normalizedAbsoluteValue K (d : K) : ℚ≥0) : ℂ) ≠ 0 := by
    exact_mod_cast (coe_normalizedAbsoluteValue_pos d).ne'
  rw [← hfT, hcov, hdetT, Complex.real_smul, Units.val_mul y d, map_mul, map_pow]
  push_cast
  field_simp

/-- **The outer actions commute with the middle Weyl operator**, for every additive Haar
measure `μ`. -/
theorem commute_outerRep_middleWeyl [μ.IsAddHaarMeasure] (g : GL (Fin 2) K × GL (Fin 2) K) :
    Commute (outerRep K g) (middleWeyl hψ h1 μ) :=
  LinearMap.ext fun Ψ ↦ (middleWeyl_outerRep_apply hψ h1 μ g Ψ).symm

/-- **The transpose commutes with the middle Weyl operator**, for every additive Haar measure `μ`:
transposition preserves `μ` and the determinant pairing. -/
theorem kernelTranspose_middleWeyl_apply [μ.IsAddHaarMeasure] (Ψ : KernelSpace K) :
    kernelTranspose K (middleWeyl hψ h1 μ Ψ) = middleWeyl hψ h1 μ (kernelTranspose K Ψ) := by
  refine compactlySupported.ext fun ⟨m, y⟩ ↦ ?_
  rw [kernelTranspose_apply_apply, middleWeyl_apply, middleWeyl_apply]
  simp only [kernelTranspose_apply_apply]
  set T := Matrix.transposeLinearEquiv (Fin 2) (Fin 2) K K
  -- Transposition is an involution, so its determinant has absolute value one.
  have hdetT :
      normalizedAbsoluteValue K (LinearMap.det (T : Matrix (Fin 2) (Fin 2) K →ₗ[K] _)) = 1 := by
    have h : LinearMap.det (T : Matrix (Fin 2) (Fin 2) K →ₗ[K] _) ^ 2 = 1 := by
      rw [sq, ← LinearMap.det_comp]
      convert LinearMap.det_id using 2
      exact LinearMap.ext fun n ↦ by simp [T]
    exact sq_eq_one.mp (by rw [← map_pow, h, map_one])
  set f : Matrix (Fin 2) (Fin 2) K → ℂ :=
    fun n ↦ ψ (-((y : K) * Matrix.detFinTwoBilin K mᵀ n)) • (Ψ : LocallyConstant _ ℂ) (n, y)
  have hfT : (fun n ↦ f (T n)) =
      fun n ↦ ψ (-((y : K) * Matrix.detFinTwoBilin K m n)) • (Ψ : LocallyConstant _ ℂ) (nᵀ, y) :=
    funext fun n ↦ by simp [f, T]
  rw [← hfT, Measure.integral_comp_linearEquiv_addHaar_of_isNonarchimedeanLocalField μ T f, hdetT]
  simp

end Commute

end TauCeti.GL2Triality
