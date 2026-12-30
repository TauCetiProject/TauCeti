/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Faithful
public import TauCeti.Algebra.MonoidAlgebra.Antipode

/-!
# The right place action on tensor space

The right place action sends a word `I` to `I ∘ σ`. As an algebra map to endomorphisms it
therefore has source the opposite group algebra. It is the native left place action
precomposed with the antipode, the linear extension of permutation inversion. Consequently
the two actions have the same image, even when the place action is not faithful.

When the tensor degree is at most the dimension, the right action identifies the opposite
group algebra with this common image. The inverse reads coefficients from the image of any
distinct-letter basis word. This fixes the opposite-algebra convention in the reverse
commutant statement of Schur–Weyl duality over arbitrary commutative rings.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, §§2 and 6.
* D. Benson and S. Doty, *Schur–Weyl duality over finite fields*, §3.
-/

public section

open scoped TensorProduct
open MulOpposite

namespace TauCeti

variable (R : Type*) [CommSemiring R] (n d : ℕ)

/-- The right place action, as an algebra map from the opposite group algebra. A permutation
acts on tensor words by precomposition with itself, rather than its inverse. -/
noncomputable def rightPermTensorActionAlgHom :
    (MonoidAlgebra R (Equiv.Perm (Fin d)))ᵐᵒᵖ →ₐ[R]
      Module.End R (⨂[R] _ : Fin d, Fin n → R) :=
  (permTensorActionAlgHom R n d).comp
    (AlgHom.opComm (HopfAlgebra.antipodeAlgHomOp R (MonoidAlgebra R (Equiv.Perm (Fin d)))))

/-- Right multiplication by a group-algebra element is left action by its antipode. -/
theorem rightPermTensorActionAlgHom_op (a : MonoidAlgebra R (Equiv.Perm (Fin d))) :
    rightPermTensorActionAlgHom R n d (op a) =
      permTensorActionAlgHom R n d (HopfAlgebra.antipode R a) := (rfl)

-- Keep this as an explicit rewrite: `tensorPowerBasis_apply` simplifies the left side first.
/-- A permutation acts on the right by direct precomposition of the word. -/
theorem rightPermTensorActionAlgHom_single_tensorPowerBasis
    (σ : Equiv.Perm (Fin d)) (r : R) (I : Fin d → Fin n) :
    rightPermTensorActionAlgHom R n d (op (MonoidAlgebra.single σ r))
        (tensorPowerBasis R n d I) =
      r • tensorPowerBasis R n d (I ∘ σ) := by
  rw [rightPermTensorActionAlgHom_op]
  simp only [MonoidAlgebra.antipode_single,
    permTensorActionAlgHom_single_tensorPowerBasis]
  simp [Equiv.Perm.inv_def, Function.comp_def]

/-- Inversion identifies the images of the left and right place actions in every dimension. -/
@[simp]
theorem range_rightPermTensorActionAlgHom :
    (rightPermTensorActionAlgHom R n d).range = (permTensorActionAlgHom R n d).range := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨HopfAlgebra.antipode R a.unop, rfl⟩
  · rintro ⟨a, rfl⟩
    refine ⟨op (HopfAlgebra.antipode R a), ?_⟩
    simp [rightPermTensorActionAlgHom_op]

variable {R n d}

/-- The coordinates of the right orbit of a distinct-letter word recover every coefficient
of the acting group-algebra element. -/
theorem repr_rightPermTensorActionAlgHom_apply_tensorPowerBasis
    (a : MonoidAlgebra R (Equiv.Perm (Fin d))) {I : Fin d → Fin n}
    (hI : Function.Injective I) (σ : Equiv.Perm (Fin d)) :
    (tensorPowerBasis R n d).repr
        (rightPermTensorActionAlgHom R n d (op a) (tensorPowerBasis R n d I))
        (I ∘ σ) = a.coeff σ := by
  rw [rightPermTensorActionAlgHom_op]
  simpa only [Equiv.Perm.inv_def, Equiv.symm_symm, MonoidAlgebra.coeff_antipode,
    CommSemiring.antipode_eq_id, LinearMap.id_apply, inv_inv, Function.comp_def] using
    repr_permTensorActionAlgHom_tensorPowerBasis_of_injective
    (HopfAlgebra.antipode R a) hI σ⁻¹

/-- The right place action is faithful when the tensor degree does not exceed the dimension. -/
theorem rightPermTensorActionAlgHom_injective_of_le (h : d ≤ n) :
    Function.Injective (rightPermTensorActionAlgHom R n d) :=
  (permTensorActionAlgHom_injective_of_le h).comp
    (MonoidAlgebra.antipode_bijective.injective.comp unop_injective)

variable (R n d)

/-- In the faithful range, the common place-action image is the opposite group algebra.
The equivalence is induced by the right place action. -/
noncomputable def rightPermTensorActionEquivRange (h : d ≤ n) :
    (MonoidAlgebra R (Equiv.Perm (Fin d)))ᵐᵒᵖ ≃ₐ[R]
      (permTensorActionAlgHom R n d).range :=
  (AlgEquiv.ofInjective (rightPermTensorActionAlgHom R n d)
    (rightPermTensorActionAlgHom_injective_of_le h)).trans
      (Subalgebra.equivOfEq _ _ (range_rightPermTensorActionAlgHom R n d))

/-- The equivalence with the place image acts by right place permutations. -/
@[simp]
theorem rightPermTensorActionEquivRange_apply (h : d ≤ n)
    (a : (MonoidAlgebra R (Equiv.Perm (Fin d)))ᵐᵒᵖ) :
    (rightPermTensorActionEquivRange R n d h a :
      Module.End R (⨂[R] _ : Fin d, Fin n → R)) = rightPermTensorActionAlgHom R n d a := (rfl)

/-- The inverse equivalence reads its coefficients from the image of the standard
distinct-letter word. -/
theorem rightPermTensorActionEquivRange_symm_coeff (h : d ≤ n)
    (x : (permTensorActionAlgHom R n d).range) (σ : Equiv.Perm (Fin d)) :
    ((rightPermTensorActionEquivRange R n d h).symm x).unop.coeff σ =
      (tensorPowerBasis R n d).repr
        (x.val (tensorPowerBasis R n d (Fin.castLE h))) ((Fin.castLE h) ∘ σ) := by
  have hx := congrArg Subtype.val ((rightPermTensorActionEquivRange R n d h).apply_symm_apply x)
  rw [rightPermTensorActionEquivRange_apply] at hx
  rw [← hx]
  exact (repr_rightPermTensorActionAlgHom_apply_tensorPowerBasis _
    (Fin.castLE_injective h) σ).symm

end TauCeti
