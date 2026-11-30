/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Scalar extension of symmetric polynomials

For a finite alphabet `σ` and any homomorphism of commutative rings `R → S`, the
canonical map `S ⊗[R] R[σ]ˢʸᵐ → S[σ]ˢʸᵐ` is an algebra equivalence. On pure tensors it
sends `s ⊗ p` to `s • map (algebraMap R S) p`. In particular symmetric-polynomial
decoration algebras over arbitrary coefficient rings are obtained from their integral versions.
There is no flatness assumption, and the coefficient rings may have positive characteristic.

The construction uses Mathlib's `MvPolynomial.esymmAlgEquiv` and
`MvPolynomial.algebraTensorAlgEquiv`: elementary-symmetric coordinates commute with scalar
extension. The comparison with the full polynomial algebra shows that this equivalence is
the usual coefficient extension, independently of those coordinates. We also give its
naturality under coefficient-algebra homomorphisms. The pure-tensor formula applies in
particular to elementary and complete symmetric decorations.
-/

public section

noncomputable section

namespace TauCeti

open MvPolynomial TensorProduct

variable (σ R S : Type*) [Fintype σ] [CommRing R] [CommRing S] [Algebra R S]

/-- Symmetric polynomials in a finite alphabet commute with arbitrary extension of scalars.
The forward map is characterized by `symmetricBaseChangeEquiv_tmul`. -/
def symmetricBaseChangeEquiv :
    S ⊗[R] symmetricSubalgebra σ R ≃ₐ[S] symmetricSubalgebra σ S :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S)
    (esymmAlgEquiv σ R rfl).symm).trans
      ((algebraTensorAlgEquiv R S).trans (esymmAlgEquiv σ S rfl))

/-- The scalar-extension equivalence sends a pure tensor to coefficientwise extension
followed by scalar multiplication. -/
@[simp] theorem symmetricBaseChangeEquiv_tmul (s : S) (p : symmetricSubalgebra σ R) :
    (symmetricBaseChangeEquiv σ R S (s ⊗ₜ[R] p) : MvPolynomial σ S) =
      s • map (algebraMap R S) (p : MvPolynomial σ R) := by
  have h := map_esymmAlgEquiv_symm (σ := σ) rfl (algebraMap R S) p
  simp only [symmetricBaseChangeEquiv, AlgEquiv.trans_apply,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    AlgEquiv.coe_toAlgHom, AlgEquiv.refl, algebraTensorAlgEquiv_tmul,
    map_smul, h, AlgEquiv.apply_symm_apply, Subalgebra.coe_smul]
  rfl

/-- A polynomial extended coefficientwise has the expected inverse image. -/
@[simp] theorem symmetricBaseChangeEquiv_symm_map (p : symmetricSubalgebra σ R) :
    (symmetricBaseChangeEquiv σ R S).symm
      ⟨map (algebraMap R S) p, p.property.map _⟩ = 1 ⊗ₜ[R] p := by
  apply (symmetricBaseChangeEquiv σ R S).injective
  apply Subtype.ext
  simp

/-- Scalar extension of the symmetric subalgebra agrees with scalar extension of the
ambient polynomial algebra. -/
theorem coe_symmetricBaseChangeEquiv (z : S ⊗[R] symmetricSubalgebra σ R) :
    (symmetricBaseChangeEquiv σ R S z : MvPolynomial σ S) =
      algebraTensorAlgEquiv R S
        (Algebra.TensorProduct.lTensor (S := S) S (symmetricSubalgebra σ R).val z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s p => simp
  | add x y hx hy => simp [hx, hy]

omit [Fintype σ] in
/-- Tensoring the inclusion of symmetric polynomials stays injective for every coefficient
algebra, even when that algebra is not flat. -/
theorem symmetricSubalgebra_lTensor_val_injective [Finite σ] :
    Function.Injective
      (Algebra.TensorProduct.lTensor (S := S) S (symmetricSubalgebra σ R).val) := by
  let _ := Fintype.ofFinite σ
  intro x y h
  apply (symmetricBaseChangeEquiv σ R S).injective
  apply Subtype.ext
  rw [coe_symmetricBaseChangeEquiv, coe_symmetricBaseChangeEquiv, h]

variable {T : Type*} [CommRing T] [Algebra R T]

/-- Changing the coefficient algebra before or after the symmetric-polynomial comparison
gives the same polynomial. -/
theorem map_symmetricBaseChangeEquiv (f : S →ₐ[R] T)
    (z : S ⊗[R] symmetricSubalgebra σ R) :
    MvPolynomial.map f (symmetricBaseChangeEquiv σ R S z : MvPolynomial σ S) =
      (symmetricBaseChangeEquiv σ R T
        (Algebra.TensorProduct.map f (AlgHom.id R _) z) : MvPolynomial σ T) := by
  induction z using TensorProduct.inductionOn with
  | tmul s p =>
    simp [Algebra.smul_def, MvPolynomial.algebraMap_eq,
      MvPolynomial.map_map, f.comp_algebraMap]
  | add x y hx hy => simp [hx, hy]

end TauCeti
