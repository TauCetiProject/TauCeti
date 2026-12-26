/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Basic
public import TauCeti.RepresentationTheory.KLR.Rescale.Basic

/-!
# Rescaling the generators of a cyclotomic quiver Hecke algebra

Let `P' = P.rescale μ κ` be the parameters obtained from `P` by dot scales `μ` and crossing
scales `κ`. The rescaling isomorphism `TauCeti.KLR.QuiverHeckeAlgebra.rescaleAlgEquiv` sends
`y₁ ^ Λ(i₁) * e(i)` to the unit multiple `μ(i₁) ^ Λ(i₁) • y₁ ^ Λ(i₁) * e(i)`, so it matches the
cyclotomic ideals of every weight `Λ`. It therefore induces the isomorphism of cyclotomic
quotients `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.rescaleAlgEquiv`,
`R^Λ(P') ≃ₐ[k] R^Λ(P)`, over every commutative ring and for all parameters.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4, for the cyclotomic quotients.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2, for the rescaling.
-/

public section

noncomputable section

namespace TauCeti.KLR

variable {I k : Type*} [CommRing k] [Fintype I] [DecidableEq I] {A : SymmetrizableDatum I}
  {P P' : Parameters A k} {n : ℕ} {Λ : I → ℕ} {μ : I → kˣ} {κ : ∀ i j : I, i ≠ j → kˣ}

namespace CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

/-- The rescaled first dot satisfies the cyclotomic relation. -/
private theorem rescale_cyclotomic (hP : P.rescale μ κ = P') (r : Fin n) (hr : (r : ℕ) = 0)
    (i : Fin n → I) :
    (mkAlgHom (Λ := Λ)).comp (rescaleAlgHom μ κ hP) (y r) ^ Λ (i r) *
      (mkAlgHom (Λ := Λ)).comp (rescaleAlgHom μ κ hP) (e i) = 0 := by
  rw [← map_pow, ← map_mul, AlgHom.comp_apply, rescaleAlgHom_y_pow_mul_e,
    map_smul, map_mul, map_pow, mkAlgHom_y_pow_mul_mkAlgHom_e r hr, smul_zero]

/-- The isomorphism of cyclotomic quotients `R^Λ(P') ≃ₐ[k] R^Λ(P)` induced by the rescaling
isomorphism `QuiverHeckeAlgebra.rescaleAlgEquiv` for `P' = P.rescale μ κ`. -/
def rescaleAlgEquiv (hP : P.rescale μ κ = P') :
    CyclotomicQuiverHeckeAlgebra P' n Λ ≃ₐ[k] CyclotomicQuiverHeckeAlgebra P n Λ :=
  AlgEquiv.ofAlgHom (lift (mkAlgHom.comp (rescaleAlgHom μ κ hP)) (rescale_cyclotomic hP))
    (lift (mkAlgHom.comp (rescaleAlgHom (fun i => (μ i)⁻¹) (fun i j h => (κ i j h)⁻¹)
        (Parameters.rescale_inv_of_rescale_eq hP)))
      (rescale_cyclotomic _))
    (hom_ext (AlgHom.ext fun a => by simp))
    (hom_ext (AlgHom.ext fun a => by simp))

variable (hP : P.rescale μ κ = P')

/-- The cyclotomic rescaling is computed on representatives by the quiver Hecke rescaling. -/
@[simp]
theorem rescaleAlgEquiv_mkAlgHom (a : QuiverHeckeAlgebra P' n) :
    rescaleAlgEquiv (Λ := Λ) hP (mkAlgHom a) = mkAlgHom (rescaleAlgHom μ κ hP a) := by
  simp [rescaleAlgEquiv]

/-- The inverse of the cyclotomic rescaling is the cyclotomic rescaling by the inverse units. -/
@[simp]
theorem rescaleAlgEquiv_symm :
    (rescaleAlgEquiv (n := n) (Λ := Λ) hP).symm =
      rescaleAlgEquiv (μ := fun i => (μ i)⁻¹) (κ := fun i j h => (κ i j h)⁻¹)
        (Parameters.rescale_inv_of_rescale_eq hP) := by
  refine AlgEquiv.coe_toAlgHom_injective (hom_ext (AlgHom.ext fun a => ?_))
  simp [AlgEquiv.symm_apply_eq]

/-- Cyclotomic rescaling undoes the rescaling by the inverse units. -/
@[simp]
theorem rescaleAlgEquiv_rescaleAlgEquiv_inv (x : CyclotomicQuiverHeckeAlgebra P n Λ) :
    rescaleAlgEquiv hP (rescaleAlgEquiv (Parameters.rescale_inv_of_rescale_eq hP) x) = x := by
  rw [← rescaleAlgEquiv_symm hP, AlgEquiv.apply_symm_apply]

/-- Cyclotomic rescaling by the inverse units undoes the rescaling. -/
theorem rescaleAlgEquiv_inv_rescaleAlgEquiv (x : CyclotomicQuiverHeckeAlgebra P' n Λ) :
    rescaleAlgEquiv (Parameters.rescale_inv_of_rescale_eq hP) (rescaleAlgEquiv hP x) = x := by
  rw [← rescaleAlgEquiv_symm hP, AlgEquiv.symm_apply_apply]

end CyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
