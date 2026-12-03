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

## Main definitions

* `TauCeti.GL2Triality.middleWeyl`: the operator `w` as a `ℂ`-linear endomorphism of
  `S(M₂(K) × Kˣ)`.

## Main results

* `TauCeti.GL2Triality.middleWeyl_apply`: the explicit integral formula.
* `TauCeti.GL2Triality.middleWeyl_middleWeyl`: for the self-dual measure, `w² Ψ(m, y) = Ψ(-m, y)`.
* `TauCeti.GL2Triality.middleWeyl_bijective`: for the self-dual measure, `w` is a bijection.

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
valuation is. -/
private noncomputable def absSq : LocallyConstant (Matrix (Fin 2) (Fin 2) K × Kˣ) ℂ where
  toFun p := ((normalizedAbsoluteValue K (p.2 : K) : ℝ) : ℂ) ^ 2
  isLocallyConstant := by
    have hv : IsLocallyConstant (normalizedValuation K) :=
      (IsLocallyConstant.iff_continuous (normalizedValuation K : Kˣ → Multiplicative ℤ)).2
        (continuous_normalizedValuation K)
    have h : (fun p : Matrix (Fin 2) (Fin 2) K × Kˣ ↦
        ((normalizedAbsoluteValue K (p.2 : K) : ℝ) : ℂ) ^ 2) =
        (fun n : Multiplicative ℤ ↦ (((Nat.card 𝓀[K] : ℝ) ^ (-n.toAdd) : ℝ) : ℂ) ^ 2) ∘
          normalizedValuation K ∘ Prod.snd :=
      funext fun p ↦ by simp only [Function.comp_apply, coe_normalizedAbsoluteValue_eq_zpow]
    rw [h, ← Function.comp_assoc]
    exact (hv.comp _).comp_continuous continuous_snd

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
  set c : ℂ := ((normalizedAbsoluteValue K (y : K) : ℝ) : ℂ)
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
  -- Fourier inversion for the symmetric pairing `B`.
  have hinv := congrFun (fourierIntegral_fourierIntegral_of_isLocallyConstant hψ h1
    Matrix.instIsPerfPairDetFinTwoBilin.nondegenerate μ μ hvol (f := g)
    ((Ψ : LocallyConstant (Matrix (Fin 2) (Fin 2) K × Kˣ) ℂ).isLocallyConstant.comp_continuous
      (.prodMk_left y))
    ((mem_compactlySupported.1 Ψ.property).comp_prodMk_left y)) m
  rw [hflip] at hinv
  rw [middleWeyl_apply_eq, hinner, fourierIntegral_const_smul, Pi.smul_apply, hdil, inv_smul_smul,
    hinv, hdim, smul_eq_mul, ← mul_assoc, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_pow]
  calc c ^ 2 * c ^ 2 * ((c ^ 4)⁻¹ * g (-m)) = (c ^ 2 * c ^ 2 * (c ^ 4)⁻¹) * g (-m) := by ring
    _ = g (-m) := by rw [show c ^ 2 * c ^ 2 * (c ^ 4)⁻¹ = 1 by field_simp, one_mul]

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
  ⟨Function.LeftInverse.injective (g := fun Ψ ↦ middleWeyl hψ h1 μ (middleWeyl hψ h1 μ
      (middleWeyl hψ h1 μ Ψ))) (middleWeyl_four hψ h1 μ hvol),
    Function.RightInverse.surjective (g := fun Ψ ↦ middleWeyl hψ h1 μ (middleWeyl hψ h1 μ
      (middleWeyl hψ h1 μ Ψ))) (middleWeyl_four hψ h1 μ hvol)⟩

end TauCeti.GL2Triality
