/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Ring.Units
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Continuous
public import TauCeti.RepresentationTheory.FriedbergJacquet.ContractionTorsor
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import TauCeti.Analysis.Analytic.Inverse

/-!
# Local analytic sections of the contraction torsor

Let `F` be a complete nontrivially normed field, for instance a nonarchimedean local field, and
`K` a complete normed field, finite-dimensional over `F`, with an involution `σ` fixing `F`, for
instance a quadratic extension `E/F`. Let `(W₁, h₁)` and `(W₂, h₂)` be finite-dimensional signed
hermitian spaces over `K` carrying norms. On the invertible maps `X : W₂ ≃ W₁`, the signed
contraction `r₁(X) = -X X^τ` is a torsor under the right action of `U(W₂)`, with image the set
`Ω(W₁, W₂)` of invertible self-adjoint `y` for which `-h₁(·, y⁻¹ ·)` is isometric to `h₂`
(`TauCeti/RepresentationTheory/FriedbergJacquet/ContractionTorsor.lean`). This file shows that,
away from characteristic `2`, this torsor has local analytic sections over `F`, and that
`Ω(W₁, W₂)` is open and closed in the invertible self-adjoint endomorphisms. These are the inputs
for integrating functions over the fibres of `r₁` and for pushing test functions forward along it.

* **Analyticity.** On continuous linear maps, `r₁` is a quadratic polynomial map over `F`,
  `r₁(X) = -B(X, X)` for the continuous `F`-bilinear map `B(X, Y) = X Y^τ`, so it is analytic
  (`TauCeti.FriedbergJacquet.analyticAt_continuousLeftContraction`), with derivative
  `Y ↦ -(Y X^τ + X Y^τ)` (`TauCeti.FriedbergJacquet.fderiv_continuousLeftContraction_apply`).
* **Local sections.** Through every invertible `X₀` there is an analytic map `s`, defined on an
  open neighbourhood `U` of `r₁(X₀)`, with `s(r₁(X₀)) = X₀`, such that every self-adjoint `y ∈ U`
  is the contraction `r₁(s(y))` of the invertible map `s(y)`
  (`TauCeti.FriedbergJacquet.exists_analyticOnNhd_section_continuousLeftContraction`).
* **The image.** Hence `Ω(W₁, W₂)` is a neighbourhood, within the self-adjoint endomorphisms, of
  each of its points (`TauCeti.FriedbergJacquet.image_continuousLeftContraction_mem_nhdsWithin`).
  Applying this to the twists of `h₁` shows that the isometry class of `-h₁(·, y⁻¹ ·)` is locally
  constant in `y`, so `Ω(W₁, W₂)` is open and closed in the invertible self-adjoint
  endomorphisms (`TauCeti.FriedbergJacquet.isClopen_image_continuousLeftContraction`).

The derivative of `r₁` at an invertible `X₀` maps `-½ A (X₀⁻¹)^τ` to the self-adjoint part
`½ (A + A^τ)` of `A`. So the map `A ↦ r₁(X₀ - ½ A (X₀⁻¹)^τ) + ½ (A - A^τ)` of `End(W₁)` has
derivative the identity at `0`, and the analytic inverse function theorem inverts it near
`r₁(X₀)`; at a self-adjoint point the skew-adjoint part of the inverse vanishes, which gives the
section. Characteristic `2` must be excluded: for the symmetric form `(v, w) ↦ v w` on the
field `𝔽₂((t))` itself, `r₁(x) = x ^ 2`, whose image `𝔽₂((t²))` contains no neighbourhood of `1`.

Here `K` is a field, which covers a quadratic field extension `E/F`. The split quadratic algebra
`F × F`, whose Hom maps are pairs `(A, B)` with contraction `-(A * B)`, is not a field and is not
covered by this file.

For example, for the standard rank-one hermitian forms over an unramified quadratic extension of
nonarchimedean local fields, `r₁(z) = -N(z)` and `Ω` is the set of `y` with `-y` of even
valuation, which is open and closed in `F^×`.

## Main definitions

* `TauCeti.FriedbergJacquet.continuousLeftContraction`: the contraction `r₁` on continuous linear
  maps.

## References

* S. Leslie, *The endoscopic fundamental lemma for unitary Friedberg–Jacquet periods*,
  Ann. of Math. 201 (2025), 551–645, arXiv:1911.07907, §2.1 (the discussion before Lemma 2.5).
* S. Leslie, *Endoscopy for unitary symmetric spaces*, arXiv:1910.09685, Appendix A
  (Proposition A.3).
-/

public section

open Module Topology

namespace TauCeti.FriedbergJacquet

variable {F K V₁ V₂ : Type*} [NontriviallyNormedField F] [CompleteSpace F]
  [NontriviallyNormedField K] [CompleteSpace K] [NormedAlgebra F K] [FiniteDimensional F K]
  [NormedAddCommGroup V₁] [NormedSpace K V₁] [NormedSpace F V₁] [IsScalarTower F K V₁]
  [NormedAddCommGroup V₂] [NormedSpace K V₂] [NormedSpace F V₂] [IsScalarTower F K V₂]
  [FiniteDimensional K V₁] [FiniteDimensional K V₂]
  {σ : K →+* K} {ε : ℤˣ} (H₁ : SignedHermitianSpace K V₁ σ ε) (H₂ : SignedHermitianSpace K V₂ σ ε)

/-! ### The contraction as an analytic map -/

/-- The **signed contraction** `r₁(X) = -X X^τ` of a continuous linear map `X : W₂ → W₁` between
normed signed hermitian spaces, as a continuous linear endomorphism of `W₁`. -/
noncomputable def continuousLeftContraction (X : V₂ →L[K] V₁) : V₁ →L[K] V₁ :=
  LinearMap.toContinuousLinearMap (leftContraction H₁ H₂ X)

@[simp]
theorem coe_continuousLeftContraction (X : V₂ →L[K] V₁) :
    (continuousLeftContraction H₁ H₂ X : Module.End K V₁) = leftContraction H₁ H₂ X :=
  (rfl)

/-- The contraction is invariant under the right action of `U(W₂)`: `r₁(X u) = r₁(X)`. -/
@[simp]
theorem continuousLeftContraction_comp_isometryGroup (X : V₂ →L[K] V₁)
    (u : H₂.form.isometryGroup) :
    continuousLeftContraction H₁ H₂
        (X.comp ((u : V₂ ≃ₗ[K] V₂).toContinuousLinearEquiv : V₂ →L[K] V₂)) =
      continuousLeftContraction H₁ H₂ X :=
  ContinuousLinearMap.coe_injective <| by
    rw [coe_continuousLeftContraction, coe_continuousLeftContraction,
      ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
      LinearEquiv.toLinearEquiv_toContinuousLinearEquiv, leftContraction_comp_isometryGroup]

@[simp]
theorem continuousLeftContraction_apply (X : V₂ →L[K] V₁) (v : V₁) :
    continuousLeftContraction H₁ H₂ X v = -X (signedHermitianHomAdjoint H₂ H₁ X v) := by
  rw [← ContinuousLinearMap.coe_coe, coe_continuousLeftContraction, leftContraction_apply,
    ContinuousLinearMap.coe_coe]

/-- The contraction is `r₁(X) = -X X^τ` for the continuous adjoint `X^τ`. -/
theorem continuousLeftContraction_eq_neg_comp
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) (X : V₂ →L[K] V₁) :
    continuousLeftContraction H₁ H₂ X = -X.comp (signedHermitianHomAdjointL H₂ H₁ hσ X) := by
  ext v
  simp

/-- The continuous `F`-bilinear map `(X, Y) ↦ X Y^τ`, whose diagonal is `-r₁`. -/
private noncomputable def compAdjointBilin
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) :
    (V₂ →L[K] V₁) →L[F] (V₂ →L[K] V₁) →L[F] (V₁ →L[K] V₁) :=
  haveI : FiniteDimensional F (V₂ →L[K] V₁) := Module.Finite.trans K _
  (LinearMap.mk₂ F (fun X Y ↦ X.comp (signedHermitianHomAdjointL H₂ H₁ hσ Y))
    (fun _ _ _ ↦ ContinuousLinearMap.add_comp _ _ _)
    (fun (c : F) X Y ↦ ContinuousLinearMap.smul_comp c X _)
    (fun _ _ _ ↦ by rw [map_add, ContinuousLinearMap.comp_add])
    (fun _ _ _ ↦ by rw [map_smul, ContinuousLinearMap.comp_smul])).toContinuousBilinearMap

private theorem compAdjointBilin_apply
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) (X Y : V₂ →L[K] V₁) :
    compAdjointBilin H₁ H₂ hσ X Y = X.comp (signedHermitianHomAdjointL H₂ H₁ hσ Y) :=
  (rfl)

private theorem continuousLeftContraction_eq_neg_compAdjointBilin
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) (X : V₂ →L[K] V₁) :
    continuousLeftContraction H₁ H₂ X = -compAdjointBilin H₁ H₂ hσ X X := by
  rw [compAdjointBilin_apply, continuousLeftContraction_eq_neg_comp H₁ H₂ hσ]

/-- The contraction `r₁` is analytic over every subfield `F` of scalars fixed by the involution:
it is a quadratic polynomial map. -/
theorem analyticAt_continuousLeftContraction
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) (X : V₂ →L[K] V₁) :
    AnalyticAt F (continuousLeftContraction H₁ H₂) X := by
  have h : AnalyticAt F (fun Y ↦ compAdjointBilin H₁ H₂ hσ Y Y) X :=
    ((compAdjointBilin H₁ H₂ hσ).analyticAt_bilinear (X, X)).comp (f := fun Y ↦ (Y, Y))
      ((analyticAt_id (𝕜 := F)).prod analyticAt_id)
  exact h.neg.congr
    (.of_forall fun Y ↦ (continuousLeftContraction_eq_neg_compAdjointBilin H₁ H₂ hσ Y).symm)

omit [NormedSpace F V₁] [IsScalarTower F K V₁] [NormedSpace F V₂] [IsScalarTower F K V₂] in
/-- The contraction `r₁` is continuous. -/
theorem continuous_continuousLeftContraction
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) :
    Continuous (continuousLeftContraction H₁ H₂) := by
  -- the `F`-structures on `W₁` and `W₂` are only used to see `r₁` as analytic over `F`
  let _ : NormedSpace F V₁ := NormedSpace.restrictScalars F K V₁
  let _ : NormedSpace F V₂ := NormedSpace.restrictScalars F K V₂
  have : IsScalarTower F K V₁ := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower F K V₂ := .of_algebraMap_smul fun _ _ ↦ rfl
  exact continuous_iff_continuousAt.2 fun X ↦
    (analyticAt_continuousLeftContraction H₁ H₂ hσ X).continuousAt

/-- The derivative of the contraction: `d r₁(X) (Y) = -(Y X^τ + X Y^τ)`. -/
theorem fderiv_continuousLeftContraction_apply
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) (X Y : V₂ →L[K] V₁) :
    fderiv F (continuousLeftContraction H₁ H₂) X Y =
      -(Y.comp (signedHermitianHomAdjointL H₂ H₁ hσ X) +
        X.comp (signedHermitianHomAdjointL H₂ H₁ hσ Y)) := by
  have h := (compAdjointBilin H₁ H₂ hσ).hasFDerivAt_of_bilinear
    (hasFDerivAt_id X) (hasFDerivAt_id X)
  rw [(h.neg.congr_of_eventuallyEq (.of_forall fun Y ↦
    continuousLeftContraction_eq_neg_compAdjointBilin H₁ H₂ hσ Y)).fderiv]
  simp [compAdjointBilin_apply, add_comm]

/-- When `W₁` and `W₂` have the same dimension, the contraction `r₁(X)` is invertible exactly
when `X` is. -/
theorem isUnit_continuousLeftContraction_iff (h : finrank K V₁ = finrank K V₂)
    {X : V₂ →L[K] V₁} : IsUnit (continuousLeftContraction H₁ H₂ X) ↔ Function.Bijective X := by
  rw [← isUnit_map_iff (Module.End.toContinuousLinearMap V₁).symm, Module.End.isUnit_iff]
  refine ⟨fun hX ↦ bijective_of_surjective_leftContraction H₁ H₂ h hX.2, fun hX ↦ ?_⟩
  obtain ⟨e, he⟩ : ∃ e : V₂ ≃ₗ[K] V₁, (e : V₂ →ₗ[K] V₁) = X :=
    ⟨.ofBijective (X : V₂ →ₗ[K] V₁) hX, by ext; simp⟩
  have := bijective_leftContraction H₁ H₂ e
  rwa [he] at this

/-! ### Local sections -/

/-- At an invertible `X₀ = e`, the derivative of `r₁` maps `S A = -½ A (X₀⁻¹)^τ` to the
self-adjoint part `½ (A + A^τ)` of `A`, so `A ↦ r₁(X₀ + S A) + ½ (A - A^τ)` has derivative the
identity at `0`. -/
private theorem hasFDerivAt_slice
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) (h2 : (2 : F) ≠ 0)
    {X₀ : V₂ →L[K] V₁} {e : V₂ ≃ₗ[K] V₁} (he : (e : V₂ →ₗ[K] V₁) = X₀)
    (S : (V₁ →L[K] V₁) →L[F] (V₂ →L[K] V₁)) (hS : ∀ A, S A = (-(2⁻¹ : F)) •
      A.comp (LinearMap.toContinuousLinearMap (signedHermitianHomAdjoint H₁ H₂ e.symm))) :
    HasFDerivAt (fun A ↦ continuousLeftContraction H₁ H₂ (X₀ + S A) +
      (2⁻¹ : F) • (A - signedHermitianHomAdjointL H₁ H₁ hσ A)) (ContinuousLinearMap.id F _) 0 := by
  have h1 := ((analyticAt_continuousLeftContraction H₁ H₂ hσ (X₀ + S 0)).differentiableAt
    |>.hasFDerivAt).comp (0 : V₁ →L[K] V₁) (S.hasFDerivAt.const_add X₀)
  refine ((h1.add ((ContinuousLinearMap.id F (V₁ →L[K] V₁) -
    signedHermitianHomAdjointL H₁ H₁ hσ).hasFDerivAt.const_smul (2⁻¹ : F))).congr_fderiv ?_)
    |>.congr_of_eventuallyEq (.of_forall fun A ↦ by simp)
  have hhalf : (2⁻¹ : F) + 2⁻¹ = 1 := by rw [← two_mul, mul_inv_cancel₀ h2]
  have hXe : ∀ w, X₀ (e.symm w) = w := fun w ↦ by
    rw [← ContinuousLinearMap.coe_coe, ← he]
    simp
  -- the derivative of `r₁` at `X₀` maps `S A` to the self-adjoint part of `A`
  have hd (A : V₁ →L[K] V₁) : fderiv F (continuousLeftContraction H₁ H₂) X₀ (S A) =
      (2⁻¹ : F) • (signedHermitianHomAdjointL H₁ H₁ hσ A + A) := by
    ext v
    simp [fderiv_continuousLeftContraction_apply H₁ H₂ hσ, hS, ← he,
      signedHermitianHomAdjoint_comp H₂ H₁ H₁, hXe]
  refine ContinuousLinearMap.ext fun A ↦ ?_
  simp only [map_zero, add_zero, add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, sub_apply, ContinuousLinearMap.id_apply, hd]
  linear_combination (norm := module) hhalf • A

/-- If `R` and `y` are self-adjoint and `R + ½ (A - A^τ) = y`, then `R = y`: the skew-adjoint part
`½ (A - A^τ)` vanishes. -/
private theorem eq_of_add_smul_sub_signedHermitianHomAdjointL_eq
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) (h2 : (2 : F) ≠ 0)
    {R y A : V₁ →L[K] V₁} (hR : signedHermitianHomAdjointL H₁ H₁ hσ R = R)
    (hy : signedHermitianHomAdjointL H₁ H₁ hσ y = y)
    (h₁ : R + (2⁻¹ : F) • (A - signedHermitianHomAdjointL H₁ H₁ hσ A) = y) : R = y := by
  have h₂ : R - (2⁻¹ : F) • (A - signedHermitianHomAdjointL H₁ H₁ hσ A) = y := by
    have h := congrArg (signedHermitianHomAdjointL H₁ H₁ hσ) h₁
    rw [map_add, map_smul, map_sub, signedHermitianHomAdjointL_signedHermitianHomAdjointL, hR,
      hy] at h
    rw [← h]
    module
  have hhalf : (2⁻¹ : F) + 2⁻¹ = 1 := by rw [← two_mul, mul_inv_cancel₀ h2]
  linear_combination (norm := module) (2⁻¹ : F) • h₁ + (2⁻¹ : F) • h₂ - hhalf • (R - y)

/-- **Local analytic sections of the contraction torsor.** Away from characteristic `2`, through
every invertible `X₀ : W₂ → W₁` there is a map `s` from `End(W₁)` to `Hom(W₂, W₁)`, analytic over
`F` on an open neighbourhood `U` of `r₁(X₀)`, with `s(r₁(X₀)) = X₀`, such that every self-adjoint
`y ∈ U` is the contraction `r₁(s(y))` of the invertible map `s(y)`. -/
theorem exists_analyticOnNhd_section_continuousLeftContraction
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) (h2 : (2 : K) ≠ 0)
    (X₀ : V₂ →L[K] V₁) (hX₀ : Function.Bijective X₀) :
    ∃ U : Set (V₁ →L[K] V₁), IsOpen U ∧ continuousLeftContraction H₁ H₂ X₀ ∈ U ∧
      ∃ s : (V₁ →L[K] V₁) → (V₂ →L[K] V₁), AnalyticOnNhd F s U ∧
        s (continuousLeftContraction H₁ H₂ X₀) = X₀ ∧
        ∀ y ∈ U, signedHermitianAdjoint H₁ (y : Module.End K V₁) = y →
          Function.Bijective (s y) ∧ continuousLeftContraction H₁ H₂ (s y) = y := by
  have h2F : (2 : F) ≠ 0 := fun h ↦ h2 (by rw [← map_ofNat (algebraMap F K) 2, h, map_zero])
  have := FiniteDimensional.completeSpace K V₁
  obtain ⟨e, he⟩ : ∃ e : V₂ ≃ₗ[K] V₁, (e : V₂ →ₗ[K] V₁) = X₀ :=
    ⟨.ofBijective (X₀ : V₂ →ₗ[K] V₁) hX₀, by ext; simp⟩
  set τ₁ := signedHermitianHomAdjointL H₁ H₁ hσ
  -- the affine slice `A ↦ X₀ + S A`, with `S A = -½ A (X₀⁻¹)^τ`
  set S : (V₁ →L[K] V₁) →L[F] (V₂ →L[K] V₁) := (-(2⁻¹ : F)) •
    ((ContinuousLinearMap.compL K V₂ V₁ V₁).flip (LinearMap.toContinuousLinearMap
      (signedHermitianHomAdjoint H₁ H₂ e.symm))).restrictScalars F
  -- `Φ A = r₁(X₀ + S A) + ½ (A - A^τ)` has derivative the identity at `0`
  set Φ : (V₁ →L[K] V₁) → (V₁ →L[K] V₁) :=
    fun A ↦ continuousLeftContraction H₁ H₂ (X₀ + S A) + (2⁻¹ : F) • (A - τ₁ A)
  have hΦa : AnalyticAt F Φ 0 :=
    ((analyticAt_continuousLeftContraction H₁ H₂ hσ _).comp (f := fun A ↦ X₀ + S A)
      (analyticAt_const.add (S.analyticAt 0))).add
      ((analyticAt_id.sub (τ₁.analyticAt 0)).const_smul (c := (2⁻¹ : F)))
  obtain ⟨Θ, hΘ, h0, -, -, hΘa⟩ := hΦa.exists_openPartialHomeomorph
    (L := ContinuousLinearEquiv.refl F _)
    (hasFDerivAt_slice H₁ H₂ hσ h2F he S fun A ↦ by ext; simp [S]).fderiv Filter.univ_mem
  have hΦ0 : Θ 0 = continuousLeftContraction H₁ H₂ X₀ := by simp [hΘ, Φ]
  have heq : finrank K V₁ = finrank K V₂ := e.finrank_eq.symm
  refine ⟨Θ.target ∩ {y | IsUnit y}, Θ.open_target.inter Units.isOpen,
    ⟨hΦ0 ▸ Θ.map_source h0, (isUnit_continuousLeftContraction_iff H₁ H₂ heq).2 hX₀⟩,
    fun y ↦ X₀ + S (Θ.symm y),
    fun y hy ↦ analyticAt_const.add ((S.analyticAt _).comp (hΘa y hy.1)), ?_,
    fun y ⟨hyt, hyu⟩ hys ↦ ?_⟩
  · dsimp only
    rw [← hΦ0, Θ.left_inv h0, map_zero, add_zero]
  -- at a self-adjoint `y`, the skew-adjoint part of `Θ⁻¹ y` vanishes
  have h₁ : continuousLeftContraction H₁ H₂ (X₀ + S (Θ.symm y)) +
      (2⁻¹ : F) • (Θ.symm y - τ₁ (Θ.symm y)) = y := by
    have h := Θ.right_inv hyt
    rwa [hΘ] at h
  have hR : continuousLeftContraction H₁ H₂ (X₀ + S (Θ.symm y)) = y :=
    eq_of_add_smul_sub_signedHermitianHomAdjointL_eq H₁ hσ h2F
      (ContinuousLinearMap.coe_injective (by simp [signedHermitianHomAdjoint_self]))
      (ContinuousLinearMap.coe_injective (by simpa [signedHermitianHomAdjoint_self] using hys)) h₁
  refine ⟨(isUnit_continuousLeftContraction_iff H₁ H₂ heq).1 ?_, hR⟩
  rw [hR]
  exact hyu

/-! ### The image of the contraction -/

/-- The image `Ω(W₁, W₂)` of the invertible maps under the contraction `r₁` is a neighbourhood,
within the self-adjoint endomorphisms of `W₁`, of each of its points. -/
theorem image_continuousLeftContraction_mem_nhdsWithin
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) (h2 : (2 : K) ≠ 0)
    {y₀ : V₁ →L[K] V₁}
    (hy₀ : y₀ ∈ continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X}) :
    continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X} ∈
      𝓝[{y | signedHermitianAdjoint H₁ (y : Module.End K V₁) = y}] y₀ := by
  obtain ⟨X₀, hX₀, rfl⟩ := hy₀
  obtain ⟨U, hU, hX₀U, s, -, -, hs⟩ :=
    exists_analyticOnNhd_section_continuousLeftContraction H₁ H₂ hσ h2 X₀ hX₀
  exact mem_nhdsWithin.2 ⟨U, hU, hX₀U, fun y ⟨hyU, hy⟩ ↦ ⟨s y, (hs y hyU hy).1, (hs y hyU hy).2⟩⟩

/-- **Membership in the image of the contraction.** For `y = -b⁻¹` with `b` a self-adjoint
automorphism of `W₁`, `y` lies in the image `Ω(W₁, W₂)` of the invertible maps under `r₁` exactly
when `h₂` is isometric to the twist `h₁(·, b ·)` of `h₁` by `b`. Every invertible self-adjoint `y`
has this form (`TauCeti.exists_signedHermitianAdjoint_eq_and_neg_symm_eq`). -/
theorem mem_image_continuousLeftContraction_iff_equivalent {y : V₁ →L[K] V₁}
    {b : V₁ ≃ₗ[K] V₁} (hb : signedHermitianAdjoint H₁ b = b)
    (hby : -(b.symm : Module.End K V₁) = y) :
    y ∈ continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X} ↔
      H₂.Equivalent (H₁.twist b hb) := by
  rw [← exists_leftContraction_eq_neg_symm_iff_equivalent, hby]
  refine ⟨fun ⟨X, hX, hXy⟩ ↦ ⟨.ofBijective (X : V₂ →ₗ[K] V₁) hX, by
      rw [← hXy, coe_continuousLeftContraction]
      exact congrArg (leftContraction H₁ H₂) (by ext; simp)⟩,
    fun ⟨X, hX⟩ ↦ ⟨LinearMap.toContinuousLinearMap (X : V₂ →ₗ[K] V₁), X.bijective,
      ContinuousLinearMap.coe_injective (by simpa using hX)⟩⟩

/-- **The image of the contraction is open and closed.** Away from characteristic `2`, the image
`Ω(W₁, W₂)` of the invertible maps under the contraction `r₁` is open and closed in the space of
invertible self-adjoint endomorphisms of `W₁`. -/
theorem isClopen_image_continuousLeftContraction
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) (h2 : (2 : K) ≠ 0) :
    IsClopen ((↑) ⁻¹' (continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X}) :
      Set {y : V₁ →L[K] V₁ | signedHermitianAdjoint H₁ (y : Module.End K V₁) = y ∧ IsUnit y}) := by
  set T := {y : V₁ →L[K] V₁ | signedHermitianAdjoint H₁ (y : Module.End K V₁) = y ∧ IsUnit y}
  have hT : T ⊆ {y | signedHermitianAdjoint H₁ (y : Module.End K V₁) = y} := fun _ hy ↦ hy.1
  refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y₁ hy₁ ↦ ?_),
    isOpen_iff_mem_nhds.2 fun y₀ hy₀ ↦ ?_⟩
  · -- near `y₁ = -b⁻¹ ∉ Ω(W₁, W₂)`, the self-adjoint `y` lie in `Ω(W₁, W₁')` for the twist `W₁'`
    -- of `W₁` by `b`, which is disjoint from `Ω(W₁, W₂)`
    obtain ⟨b, hb, hby⟩ := exists_signedHermitianAdjoint_eq_and_neg_symm_eq H₁ y₁.property.1
      (y₁.property.2.map ContinuousLinearMap.toLinearMapRingHom)
    have h₁ : (y₁ : V₁ →L[K] V₁) ∈
        continuousLeftContraction H₁ (H₁.twist b hb) '' {X | Function.Bijective X} :=
      (mem_image_continuousLeftContraction_iff_equivalent H₁ _ hb hby).2 (.refl _)
    rw [mem_nhds_subtype_iff_nhdsWithin, ← Set.preimage_compl, Subtype.image_preimage_coe]
    refine Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_mono _ hT
        (image_continuousLeftContraction_mem_nhdsWithin H₁ _ hσ h2 h₁))) ?_
    rintro y ⟨hyT, hy'⟩
    refine ⟨hyT, fun hy ↦ hy₁ ?_⟩
    obtain ⟨b', hb', hby'⟩ := exists_signedHermitianAdjoint_eq_and_neg_symm_eq H₁ hyT.1
      (hyT.2.map ContinuousLinearMap.toLinearMapRingHom)
    exact (mem_image_continuousLeftContraction_iff_equivalent H₁ H₂ hb hby).2
      (((mem_image_continuousLeftContraction_iff_equivalent H₁ H₂ hb' hby').1 hy).trans
        ((mem_image_continuousLeftContraction_iff_equivalent H₁ _ hb' hby').1 hy').symm)
  · rw [mem_nhds_subtype_iff_nhdsWithin, Subtype.image_preimage_coe]
    exact Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_mono _ hT (image_continuousLeftContraction_mem_nhdsWithin H₁ H₂ hσ h2 hy₀))

end TauCeti.FriedbergJacquet
