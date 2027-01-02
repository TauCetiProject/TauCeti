/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Functions
public import TauCeti.RepresentationTheory.MatrixCoefficients
public import TauCeti.RepresentationTheory.ExteriorPower
import TauCeti.RepresentationTheory.Tensor.ExteriorPower

/-!
# Representations with matrix coefficients in a function algebra

Let `A` be an algebra of functions on a group or monoid `G`: the polynomial functions in the
entries of a matrix, say, or the coordinate functions of an algebraic group. A finitely generated
representation `ρ` of `G` **has coefficients in `A`** (`Representation.HasCoefficientsIn`) when each
matrix coefficient `g ↦ f (ρ g w)` lies in `A`.

Suppose that `G` is the group of points of an affine algebraic group, reduced and of finite type
over an algebraically closed field, so that points separate the coordinate functions. Then `ρ` has
coefficients in the coordinate functions exactly when it is a rational representation
(`Representation.hasCoefficientsIn_pointFunctions_iff`). For a matrix group whose coordinate
functions are all polynomials in the matrix entries, such as `SOₙ` or `Sp₂ᵣ`, the polynomial
functions therefore give the rational representations. For `GLₙ` they do not: the character
`z ↦ z⁻¹` of `GL₁(ℂ)` is rational, but `z⁻¹` is not a polynomial in `z`.

The condition mentions no basis. Against a finite basis it says that the entries of the matrix of
`ρ g` lie in `A` (`Representation.hasCoefficientsIn_iff_toMatrix_mem`), so it may be tested in one
basis and used in any other. It passes to quotients and direct sums; over a field to
subrepresentations; and for free modules to tensor products, tensor and exterior powers, and, if `A`
is stable under `g ↦ g⁻¹`, to duals.

## Main definitions

* `Representation.HasCoefficientsIn`: the matrix coefficients lie in a function algebra.

## Main results

* `Representation.hasCoefficientsIn_iff_toMatrix_mem`: the condition in a basis.
* `Representation.hasCoefficientsIn_iff_exists_toMatrix_mem`: over a field, the condition in some
  basis.
* `Representation.HasCoefficientsIn.of_injective` and
  `Representation.HasCoefficientsIn.of_surjective`: subrepresentations and quotients.
* `Representation.HasCoefficientsIn.tprod`, `Representation.HasCoefficientsIn.dual`,
  `Representation.HasCoefficientsIn.linHom` and
  `Representation.HasCoefficientsIn.exteriorPower`: tensor products, duals, spaces of linear maps
  and exterior powers.
* `Representation.hasCoefficientsIn_entryPolynomialFunctions_of_apply_eq_mulVecLin` and
  `Representation.hasCoefficientsIn_polynomialFunctions_of_apply_eq_mulVecLin`: matrices acting
  on column vectors have coefficients in the polynomials in the matrix entries.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, Part I, Chapter 2.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 4.
-/

public section

open scoped TensorProduct

namespace Representation

section CommSemiring

variable {k G W V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid W] [Module k W]
  [AddCommMonoid V] [Module k V]

/-- A representation `ρ` **has coefficients in** an algebra `A` of functions on the group when its
carrier is finitely generated and each matrix coefficient `g ↦ f (ρ g w)` lies in `A`. -/
structure HasCoefficientsIn (ρ : Representation k G W) (A : Subalgebra k (G → k)) : Prop where
  /-- The carrier is finitely generated. -/
  finite : Module.Finite k W
  /-- The matrix coefficients lie in the algebra. -/
  matrixCoefficient_mem (f : Module.Dual k W) (w : W) : ρ.matrixCoefficient f w ∈ A

variable {ρ : Representation k G W} {σ : Representation k G V} {A B : Subalgebra k (G → k)}

/-- **Coefficients in a basis.** A representation has coefficients in `A` exactly when the entries
of its matrices against a given finite basis lie in `A`. -/
theorem hasCoefficientsIn_iff_toMatrix_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k W) :
    ρ.HasCoefficientsIn A ↔ ∀ i j, (fun g ↦ LinearMap.toMatrix b b (ρ g) i j) ∈ A := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ⟨.of_basis b, fun f w ↦ ?_⟩⟩
  · simpa only [toMatrix_apply_eq_matrixCoefficient] using h.matrixCoefficient_mem (b.coord i) (b j)
  · exact ρ.matrixCoefficient_mem_of_toMatrix_mem A.toSubmodule b h f w

namespace HasCoefficientsIn

/-- Enlarging the function algebra preserves the condition. -/
theorem mono (h : ρ.HasCoefficientsIn A) (hAB : A ≤ B) : ρ.HasCoefficientsIn B :=
  ⟨h.finite, fun f w ↦ hAB (h.matrixCoefficient_mem f w)⟩

/-- A trivial representation on a finitely generated module has constant coefficients, so has
coefficients in every function algebra. -/
theorem trivial [Module.Finite k W] : (Representation.trivial k G W).HasCoefficientsIn A :=
  ⟨inferInstance, fun f w ↦ by
    have he : (Representation.trivial k G W).matrixCoefficient f w =
        algebraMap k (G → k) (f w) := by
      funext g
      simp [matrixCoefficient_apply]
    exact he ▸ A.algebraMap_mem (f w)⟩

/-- **Quotients** of a representation with coefficients in `A` have coefficients in `A`. -/
theorem of_surjective (h : ρ.HasCoefficientsIn A) (f : ρ.IntertwiningMap σ)
    (hf : Function.Surjective f) : σ.HasCoefficientsIn A where
  finite := have := h.finite; .of_surjective f.toLinearMap hf
  matrixCoefficient_mem φ v := by
    obtain ⟨w, rfl⟩ := hf v
    have he : σ.matrixCoefficient φ (f w) = ρ.matrixCoefficient (φ ∘ₗ f.toLinearMap) w := by
      funext g
      rw [matrixCoefficient_apply, matrixCoefficient_apply]
      exact congrArg φ (f.isIntertwining _ _ g w).symm
    exact he ▸ h.matrixCoefficient_mem _ w

/-- Equivalent representations have coefficients in the same function algebras. -/
theorem _root_.Representation.Equiv.hasCoefficientsIn_iff (e : ρ.Equiv σ) :
    ρ.HasCoefficientsIn A ↔ σ.HasCoefficientsIn A :=
  ⟨fun h ↦ h.of_surjective e.toIntertwiningMap e.toLinearEquiv.surjective,
    fun h ↦ h.of_surjective e.symm.toIntertwiningMap e.symm.toLinearEquiv.surjective⟩

/-- **Direct sums** of representations with coefficients in `A` have coefficients in `A`. -/
theorem prod (hρ : ρ.HasCoefficientsIn A) (hσ : σ.HasCoefficientsIn A) :
    (ρ.prod σ).HasCoefficientsIn A where
  finite := have := hρ.finite; have := hσ.finite; inferInstance
  matrixCoefficient_mem f x := by
    have he : (ρ.prod σ).matrixCoefficient f x =
        ρ.matrixCoefficient (f ∘ₗ LinearMap.inl k W V) x.1 +
          σ.matrixCoefficient (f ∘ₗ LinearMap.inr k W V) x.2 := by
      funext g
      simp only [Pi.add_apply, matrixCoefficient_apply, LinearMap.comp_apply, ← map_add]
      simp
    exact he ▸ add_mem (hρ.matrixCoefficient_mem _ _) (hσ.matrixCoefficient_mem _ _)

end HasCoefficientsIn

section Matrix

variable {m : Type*} [Fintype m]

/-- **Matrix multiplication on column vectors** has coefficients in the polynomial functions of the
matrix entries: if each `g` acts on `m → k` by a matrix `M g`, the matrix coefficients are
polynomials in the entries of `M g`. -/
theorem hasCoefficientsIn_entryPolynomialFunctions_of_apply_eq_mulVecLin {M : G → Matrix m m k}
    {ρ : Representation k G (m → k)} (h : ∀ g, ρ g = (M g).mulVecLin) :
    ρ.HasCoefficientsIn (TauCeti.Matrix.entryPolynomialFunctions M) := by
  classical
  exact (hasCoefficientsIn_iff_toMatrix_mem (Pi.basisFun k _)).mpr fun i j ↦ by simp [h]

/-- A monoid of matrices acting on column vectors by multiplication has coefficients in its
polynomial functions. -/
theorem hasCoefficientsIn_polynomialFunctions_of_apply_eq_mulVecLin [DecidableEq m]
    {S : Submonoid (Matrix m m k)}
    {ρ : Representation k S (m → k)} (h : ∀ g : S, ρ g = (g : Matrix m m k).mulVecLin) :
    ρ.HasCoefficientsIn S.polynomialFunctions :=
  (hasCoefficientsIn_entryPolynomialFunctions_of_apply_eq_mulVecLin h).mono fun _ ha ↦
    Submonoid.mem_polynomialFunctions.mpr (TauCeti.Matrix.mem_entryPolynomialFunctions.mp ha)

end Matrix

end CommSemiring

/-- **Coefficients in some basis.** Over a field, a representation has coefficients in `A` exactly
when it is finite-dimensional and the entries of its matrices against some basis lie in `A`. The
carrier is only assumed to be an additive monoid, as in definitions of polynomial and rational
representations which ask for such a basis. -/
theorem hasCoefficientsIn_iff_exists_toMatrix_mem {k G W : Type*} [Field k] [Monoid G]
    [AddCommMonoid W] [Module k W] {ρ : Representation k G W} {A : Subalgebra k (G → k)} :
    ρ.HasCoefficientsIn A ↔ ∃ b : Module.Basis (Fin (Module.finrank k W)) k W,
      ∀ i j, (fun g ↦ LinearMap.toMatrix b b (ρ g) i j) ∈ A := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hb⟩ ↦ (hasCoefficientsIn_iff_toMatrix_mem b).mpr hb⟩
  -- Freeness over a field needs an additive group, recovered here from the module structure.
  let _ : AddCommGroup W := Module.addCommMonoidToAddCommGroup k
  have := h.finite
  exact ⟨Module.finBasis k W, (hasCoefficientsIn_iff_toMatrix_mem _).mp h⟩

namespace HasCoefficientsIn

section Field

variable {k G W V : Type*} [Field k] [Monoid G] [AddCommGroup W] [Module k W]
  [AddCommGroup V] [Module k V] {ρ : Representation k G W} {σ : Representation k G V}
  {A : Subalgebra k (G → k)}

/-- **Subrepresentations** of a representation with coefficients in `A` have coefficients in
`A`. -/
theorem of_injective (h : σ.HasCoefficientsIn A) (f : ρ.IntertwiningMap σ)
    (hf : Function.Injective f) : ρ.HasCoefficientsIn A where
  finite := have := h.finite; .of_injective f.toLinearMap hf
  matrixCoefficient_mem φ w := by
    obtain ⟨ψ, rfl⟩ := LinearMap.dualMap_surjective_of_injective (f := f.toLinearMap) hf φ
    have he : ρ.matrixCoefficient (f.toLinearMap.dualMap ψ) w = σ.matrixCoefficient ψ (f w) := by
      funext g
      rw [matrixCoefficient_apply, matrixCoefficient_apply]
      exact congrArg ψ (f.isIntertwining _ _ g w)
    exact he ▸ h.matrixCoefficient_mem ψ (f w)

end Field

section CommRing

variable {k G W V : Type*} [CommRing k] [AddCommGroup W] [Module k W] [Module.Free k W]
  [AddCommGroup V] [Module k V]

section Monoid

variable [Monoid G] {ρ : Representation k G W} {σ : Representation k G V}
  {A : Subalgebra k (G → k)}

/-- **Tensor products** of representations with coefficients in `A` have coefficients in `A`. -/
theorem tprod [Module.Free k V] (hρ : ρ.HasCoefficientsIn A) (hσ : σ.HasCoefficientsIn A) :
    (ρ.tprod σ).HasCoefficientsIn A := by
  have := hρ.finite
  have := hσ.finite
  classical
  let b := Module.Free.chooseBasis k W
  let c := Module.Free.chooseBasis k V
  exact (hasCoefficientsIn_iff_toMatrix_mem (b.tensorProduct c)).mpr fun i j ↦
    toMatrix_tprod_mem A b c ((hasCoefficientsIn_iff_toMatrix_mem b).mp hρ)
      ((hasCoefficientsIn_iff_toMatrix_mem c).mp hσ) i j

/-- **Tensor powers** of a representation with coefficients in `A` have coefficients in `A`. -/
theorem tensorPower (h : ρ.HasCoefficientsIn A) (d : ℕ) :
    (ρ.tensorPower d).HasCoefficientsIn A := by
  have := h.finite
  classical
  let b := Module.Free.chooseBasis k W
  exact (hasCoefficientsIn_iff_toMatrix_mem (Basis.piTensorProduct fun _ : Fin d ↦ b)).mpr
    (toMatrix_tensorPower_mem A b ((hasCoefficientsIn_iff_toMatrix_mem b).mp h))

/-- **Exterior powers** of a representation with coefficients in `A` have coefficients in `A`. -/
theorem exteriorPower (h : ρ.HasCoefficientsIn A) (d : ℕ) :
    (ρ.exteriorPower d).HasCoefficientsIn A :=
  (h.tensorPower d).of_surjective
    (ρ.exteriorPowerFromTensorPower d) (ρ.exteriorPowerFromTensorPower_surjective d)

end Monoid

section Group

variable [Group G] {ρ : Representation k G W} {σ : Representation k G V}
  {A : Subalgebra k (G → k)}

/-- **Duals**: if `A` is stable under inversion on the group, the contragredient of a
representation with coefficients in `A` has coefficients in `A`. -/
theorem dual (h : ρ.HasCoefficientsIn A) (hA : ∀ a ∈ A, (fun g ↦ a g⁻¹) ∈ A) :
    ρ.dual.HasCoefficientsIn A where
  finite := have := h.finite; inferInstance
  matrixCoefficient_mem F φ := by
    have := h.finite
    obtain ⟨w, rfl⟩ := (Module.evalEquiv k W).surjective F
    have he : ρ.dual.matrixCoefficient (Module.evalEquiv k W w) φ =
        fun g ↦ ρ.matrixCoefficient φ w g⁻¹ := by
      funext g
      simp [matrixCoefficient_apply, dual_apply, Module.Dual.transpose_apply]
    exact he ▸ hA _ (h.matrixCoefficient_mem φ w)

/-- **Spaces of linear maps**: if `A` is stable under inversion on the group, the representation
`T ↦ σ g ∘ T ∘ ρ g⁻¹` on `W →ₗ V` has coefficients in `A` when `ρ` and `σ` do. -/
theorem linHom [Module.Free k V] (hρ : ρ.HasCoefficientsIn A) (hσ : σ.HasCoefficientsIn A)
    (hA : ∀ a ∈ A, (fun g ↦ a g⁻¹) ∈ A) : (ρ.linHom σ).HasCoefficientsIn A := by
  have := hρ.finite
  exact (Representation.Equiv.dualTensorHom ρ σ).hasCoefficientsIn_iff.mp ((hρ.dual hA).tprod hσ)

end Group

end CommRing

end HasCoefficientsIn

end Representation
