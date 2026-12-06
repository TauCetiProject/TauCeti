/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Node.MatrixFactorization
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# The cokernel presentation of the section ideal of a pointed node

Let `A` be a commutative ring, `γ δ s t : A`, `q = x ^ 2 + γ * x * y + δ * y ^ 2` and
`R = A[Y][X] ⧸ (q(X, Y) - q(s, t))` the pointed node ring `TauCeti.PointedNodeRing γ δ s t`, with
coordinates `u`, `v` and section ideal `J = (c, d)`, where `c = u - s` and `d = v - t`. Write `Φ`
for the node-section matrix and `Ψ` for its adjugate. Knudsen presents `J` as the cokernel of
`Ψ`: the ordered surjection

  `P : R² → J`, `z ↦ c * z₀ - d * z₁`

has kernel exactly the image of `Ψ`, so `R² ⧸ im Ψ ≃ J`. Since `P` is surjective, right exactness
of the tensor product then gives `(R² ⊗[A] N) ⧸ im (Ψ ⊗ N) ≃ J ⊗[A] N` for every `A`-module `N`,
with no flatness of `N`. This is the form in which the presentation enters the comparison of
`Hom_R(J, -)` with changes of coefficients.

The kernel computation rests on two facts. First, `d` is a nonzerodivisor of `R`: it is the monic
polynomial `Y - t` of `A[Y]`, and `R` is free over `A[Y]`. Second, `det Φ = a * d + b * c`
vanishes on `R`, where `(a, b)` is the first row of `Φ`. So if `c * z₀ = d * z₁`, multiplying the
first coordinate `a * z₀ + b * z₁` of `Φ z` by `d` gives `(a * d + b * c) * z₀ = 0`, and `Φ z = 0`.
Hence the kernel of `P` is the kernel of `Φ`, which is the image of `Ψ` by the exactness of the
node-section complex (`TauCeti.PointedNodeRing.exact_rTensor_adjugate_sectionMatrix` with
coefficients `A`).

No Noetherian, nontriviality or discriminant hypothesis is made: `A` may be the zero ring, and
`q` may be degenerate.

## Main declarations

* `TauCeti.PointedNodeRing.isRegular_coordY_sub`: `d = v - t` is a nonzerodivisor of `R`.
* `TauCeti.PointedNodeRing.exact_adjugate_sectionMatrix`,
  `TauCeti.PointedNodeRing.exact_sectionMatrix_adjugate`: `ker Φ = im Ψ` and `ker Ψ = im Φ` on
  `R²`.
* `TauCeti.PointedNodeRing.sectionIdealPresentation`: the ordered surjection `P : R² → J`.
* `TauCeti.PointedNodeRing.ker_sectionIdealPresentation`: `ker P = im Ψ`.
* `TauCeti.PointedNodeRing.sectionIdealCokernelEquiv`: `R² ⧸ im Ψ ≃ₗ[R] J`.
* `TauCeti.PointedNodeRing.exact_rTensor_adjugate_sectionIdealPresentation`: `ker (P ⊗ N)` is
  `im (Ψ ⊗ N)` for every `A`-module `N`.
* `TauCeti.PointedNodeRing.sectionIdealCokernelRTensorEquiv`:
  `(R² ⊗[A] N) ⧸ im (Ψ ⊗ N) ≃ₗ[A] J ⊗[A] N`.

## References

* F. F. Knudsen, *A closer look at the stacks of stable pointed curves*, arXiv:1106.1588v2
  (2012), §3, Key Example and the proof of Proposition 3.1.
-/

public section

noncomputable section

namespace TauCeti

open Matrix Polynomial TensorProduct

variable {A : Type*} [CommRing A] (γ δ s t : A)

namespace PointedNodeRing

/-- The second section coordinate `d = v - t` is a nonzerodivisor of the pointed node ring: it is
the image of the monic polynomial `Y - t` of `A[Y]`, and `R` is free over `A[Y]`. -/
theorem isRegular_coordY_sub :
    IsRegular (coordY γ δ s t - algebraMap A (PointedNodeRing γ δ s t) t) := by
  have h := ((monic_X_sub_C t).isRegular.left.isSMulRegular).of_flat
    (S := PointedNodeRing γ δ s t)
  rw [map_sub, AdjoinRoot.algebraMap_eq, of_X_eq_coordY, of_C] at h
  exact isLeftRegular_iff_isRegular.mp h.isLeftRegular

/-- **Exactness of the node-section complex at `Φ`.** On `R²`, the kernel of the node-section
matrix `Φ` is the image of its adjugate `Ψ`. -/
theorem exact_adjugate_sectionMatrix :
    Function.Exact (sectionMatrix γ δ s t).adjugate.mulVecLin (sectionMatrix γ δ s t).mulVecLin :=
  (Module.FaithfullyFlat.rTensor_exact_iff_exact A A _ _).mp
    (exact_rTensor_adjugate_sectionMatrix γ δ s t A)

/-- **Exactness of the node-section complex at `Ψ`.** On `R²`, the kernel of the adjugate `Ψ` of
the node-section matrix is the image of `Φ`. -/
theorem exact_sectionMatrix_adjugate :
    Function.Exact (sectionMatrix γ δ s t).mulVecLin (sectionMatrix γ δ s t).adjugate.mulVecLin :=
  (Module.FaithfullyFlat.rTensor_exact_iff_exact A A _ _).mp
    (exact_rTensor_sectionMatrix_adjugate γ δ s t A)

private theorem sectionCoord_mem_sectionIdeal (z : Fin 2 → PointedNodeRing γ δ s t) :
    (coordX γ δ s t - algebraMap A _ s) * z 0 - (coordY γ δ s t - algebraMap A _ t) * z 1 ∈
      sectionIdeal γ δ s t :=
  sub_mem (Ideal.mul_mem_right _ _ (coordX_sub_mem_sectionIdeal γ δ s t))
    (Ideal.mul_mem_right _ _ (coordY_sub_mem_sectionIdeal γ δ s t))

/-- The ordered presentation `P : R² → J`, `z ↦ (u - s) * z₀ - (v - t) * z₁`, of the section
ideal. Its kernel is the image of the adjugate `Ψ` of the node-section matrix
(`TauCeti.PointedNodeRing.ker_sectionIdealPresentation`). -/
def sectionIdealPresentation :
    (Fin 2 → PointedNodeRing γ δ s t) →ₗ[PointedNodeRing γ δ s t] sectionIdeal γ δ s t where
  toFun z := ⟨_, sectionCoord_mem_sectionIdeal γ δ s t z⟩
  map_add' z w := by
    ext
    simp only [Pi.add_apply, Submodule.coe_add]
    ring
  map_smul' r z := by
    ext
    simp only [Pi.smul_apply, smul_eq_mul, SetLike.val_smul, RingHom.id_apply]
    ring

@[simp]
theorem coe_sectionIdealPresentation (z : Fin 2 → PointedNodeRing γ δ s t) :
    (sectionIdealPresentation γ δ s t z : PointedNodeRing γ δ s t) =
      (coordX γ δ s t - algebraMap A _ s) * z 0 - (coordY γ δ s t - algebraMap A _ t) * z 1 :=
  (rfl)

/-- The first basis vector of `R²` maps to the first section coordinate `u - s`. -/
theorem sectionIdealPresentation_single_zero :
    (sectionIdealPresentation γ δ s t (Pi.single 0 1) : PointedNodeRing γ δ s t) =
      coordX γ δ s t - algebraMap A _ s := by
  simp

/-- The second basis vector of `R²` maps to `-(v - t)`, the negated second section coordinate. -/
theorem sectionIdealPresentation_single_one :
    (sectionIdealPresentation γ δ s t (Pi.single 1 1) : PointedNodeRing γ δ s t) =
      -(coordY γ δ s t - algebraMap A _ t) := by
  simp

/-- The ordered presentation of the section ideal is surjective, since `J = (u - s, v - t)`. -/
theorem sectionIdealPresentation_surjective :
    Function.Surjective (sectionIdealPresentation γ δ s t) := by
  rintro ⟨j, hj⟩
  rw [sectionIdeal_def] at hj
  obtain ⟨x, y, rfl⟩ := Ideal.mem_span_pair.mp hj
  exact ⟨![x, -y], Subtype.ext (by simp; ring)⟩

/-- An element of `R²` lies in the kernel of the ordered presentation exactly when the
node-section matrix `Φ` kills it. The first coordinate of `Φ z` vanishes once its second one
does, because `d` times it is `det Φ * z₀ = 0` and `d` is a nonzerodivisor. -/
private theorem sectionIdealPresentation_eq_zero_iff (z : Fin 2 → PointedNodeRing γ δ s t) :
    sectionIdealPresentation γ δ s t z = 0 ↔ sectionMatrix γ δ s t *ᵥ z = 0 := by
  set Φ := sectionMatrix γ δ s t with hΦ
  have hdet : Φ 0 0 * Φ 1 1 - Φ 0 1 * Φ 1 0 = 0 := by
    rw [← Matrix.det_fin_two]
    exact det_sectionMatrix γ δ s t
  have h10 : Φ 1 0 = -(coordX γ δ s t - algebraMap A _ s) := by simp [hΦ, sectionMatrix_def]
  have h11 : Φ 1 1 = coordY γ δ s t - algebraMap A _ t := by simp [hΦ, sectionMatrix_def]
  have hmul (i : Fin 2) : (Φ *ᵥ z) i = Φ i 0 * z 0 + Φ i 1 * z 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [← Submodule.coe_eq_zero, coe_sectionIdealPresentation]
  have h1 : (Φ *ᵥ z) 1 = -((coordX γ δ s t - algebraMap A _ s) * z 0 -
      (coordY γ δ s t - algebraMap A _ t) * z 1) := by
    rw [hmul, h10, h11]
    ring
  refine ⟨fun h ↦ ?_, fun h ↦ neg_eq_zero.mp (h1 ▸ congrFun h 1)⟩
  -- The second coordinate of `Φ z` is `-P z`; `d` times the first is `det Φ * z₀ - b * P z`.
  have h0 : (Φ *ᵥ z) 0 = 0 := (isRegular_coordY_sub γ δ s t).left <| by
    simp only [hmul, mul_zero]
    rw [h10, h11] at hdet
    linear_combination z 0 * hdet - Φ 0 1 * h
  ext i
  fin_cases i
  · exact h0
  · exact h1.trans (neg_eq_zero.mpr h)

/-- **The relations of the section ideal presentation.** The kernel of the ordered presentation
`P : R² → J` is the image of the adjugate `Ψ` of the node-section matrix. -/
theorem exact_adjugate_sectionIdealPresentation :
    Function.Exact (sectionMatrix γ δ s t).adjugate.mulVecLin (sectionIdealPresentation γ δ s t) :=
  fun z ↦ (sectionIdealPresentation_eq_zero_iff γ δ s t z).trans
    (exact_adjugate_sectionMatrix γ δ s t z)

/-- The kernel of the ordered presentation `P : R² → J` of the section ideal is the image of the
adjugate `Ψ` of the node-section matrix. -/
theorem ker_sectionIdealPresentation :
    LinearMap.ker (sectionIdealPresentation γ δ s t) =
      LinearMap.range (sectionMatrix γ δ s t).adjugate.mulVecLin :=
  (exact_adjugate_sectionIdealPresentation γ δ s t).linearMap_ker_eq

/-- **The cokernel presentation of the section ideal.** The section ideal `J` is the cokernel of
the adjugate `Ψ` of the node-section matrix: `R² ⧸ im Ψ ≃ₗ[R] J`, sending the class of `z` to
`(u - s) * z₀ - (v - t) * z₁`. -/
def sectionIdealCokernelEquiv :
    ((Fin 2 → PointedNodeRing γ δ s t) ⧸
        LinearMap.range (sectionMatrix γ δ s t).adjugate.mulVecLin) ≃ₗ[PointedNodeRing γ δ s t]
      sectionIdeal γ δ s t :=
  (Submodule.quotEquivOfEq _ _ (ker_sectionIdealPresentation γ δ s t).symm).trans
    ((sectionIdealPresentation γ δ s t).quotKerEquivOfSurjective
      (sectionIdealPresentation_surjective γ δ s t))

@[simp]
theorem sectionIdealCokernelEquiv_mk (z : Fin 2 → PointedNodeRing γ δ s t) :
    sectionIdealCokernelEquiv γ δ s t (Submodule.Quotient.mk z) =
      sectionIdealPresentation γ δ s t z := by
  simp [sectionIdealCokernelEquiv]

@[simp]
theorem sectionIdealCokernelEquiv_symm_apply (z : Fin 2 → PointedNodeRing γ δ s t) :
    (sectionIdealCokernelEquiv γ δ s t).symm (sectionIdealPresentation γ δ s t z) =
      Submodule.Quotient.mk z := by
  rw [LinearEquiv.symm_apply_eq, sectionIdealCokernelEquiv_mk]

variable (N : Type*) [AddCommGroup N] [Module A N]

/-- **Tensor exactness of the section ideal presentation.** For every `A`-module `N`, the kernel
of `P ⊗ N : R² ⊗[A] N → J ⊗[A] N` is the image of `Ψ ⊗ N`; `N` need not be flat, since `P` is
surjective. -/
theorem exact_rTensor_adjugate_sectionIdealPresentation :
    Function.Exact (((sectionMatrix γ δ s t).adjugate.mulVecLin.restrictScalars A).rTensor N)
      (((sectionIdealPresentation γ δ s t).restrictScalars A).rTensor N) :=
  rTensor_exact N (exact_adjugate_sectionIdealPresentation γ δ s t)
    (sectionIdealPresentation_surjective γ δ s t)

/-- **The tensorized cokernel presentation of the section ideal.** For every `A`-module `N`,
`(R² ⊗[A] N) ⧸ im (Ψ ⊗ N) ≃ₗ[A] J ⊗[A] N`, sending the class of `z` to `(P ⊗ N) z`. No flatness
of `N` is needed. -/
def sectionIdealCokernelRTensorEquiv :
    ((Fin 2 → PointedNodeRing γ δ s t) ⊗[A] N ⧸
        LinearMap.range (((sectionMatrix γ δ s t).adjugate.mulVecLin.restrictScalars A).rTensor N))
      ≃ₗ[A] sectionIdeal γ δ s t ⊗[A] N :=
  rTensor.equiv (f := (sectionMatrix γ δ s t).adjugate.mulVecLin.restrictScalars A)
    (g := (sectionIdealPresentation γ δ s t).restrictScalars A) N
    (exact_adjugate_sectionIdealPresentation γ δ s t)
    (sectionIdealPresentation_surjective γ δ s t)

@[simp]
theorem sectionIdealCokernelRTensorEquiv_mk (z : (Fin 2 → PointedNodeRing γ δ s t) ⊗[A] N) :
    sectionIdealCokernelRTensorEquiv γ δ s t N (Submodule.Quotient.mk z) =
      ((sectionIdealPresentation γ δ s t).restrictScalars A).rTensor N z :=
  (rfl)

@[simp]
theorem sectionIdealCokernelRTensorEquiv_symm_apply
    (z : (Fin 2 → PointedNodeRing γ δ s t) ⊗[A] N) :
    (sectionIdealCokernelRTensorEquiv γ δ s t N).symm
        (((sectionIdealPresentation γ δ s t).restrictScalars A).rTensor N z) =
      Submodule.Quotient.mk z := by
  rw [LinearEquiv.symm_apply_eq, sectionIdealCokernelRTensorEquiv_mk]

end PointedNodeRing

end TauCeti
