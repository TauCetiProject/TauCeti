/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.RepresentationTheory.Symmetric.TensorAction.DoubleCentralizer
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Hecke
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Right

/-!
# The commutant of the Schur algebra on tensor space

Let `R` be a commutative ring and `T = (R^d)^{⊗n}`, on which the Schur algebra `S_R(d, n)` acts
through `TauCeti.SchurAlgebra.tensorAction` and the group algebra `R[𝔖_n]` acts by place
permutations. When `n ≤ d`, the operators on `T` commuting with the Schur algebra are exactly
the operators by which `R[𝔖_n]` acts, and the right place action identifies this commutant with
the opposite group algebra:

`End_{S_R(d,n)}(T) ≅ R[𝔖_n]ᵐᵒᵖ`.

No hypothesis on `R` is needed: not invertibility of `n!`, nor that `R` is a field or a domain.
The Schur action maps onto the centralizer of the place permutations, so its commutant is the
bicentralizer of the place image, which is the place image itself when `n ≤ d`.

## Main declarations

* `TauCeti.SchurAlgebra.centralizer_range_tensorAction_of_le`: for `n ≤ d`, the commutant of the
  Schur action is the image of the place action.
* `TauCeti.rightPermTensorActionEquivSchurCentralizer`: for `n ≤ d`, the right place action is an
  algebra isomorphism from `R[𝔖_n]ᵐᵒᵖ` onto the commutant of the Schur action.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, §2 and §6.
* D. Benson and S. Doty, *Schur–Weyl duality over finite fields*, Arch. Math. 93 (2009), §3.
-/

public section

open scoped TensorProduct
open MulOpposite

namespace TauCeti

variable {R : Type*} [CommRing R] {d n : ℕ}

namespace SchurAlgebra

/-- **The reverse commutant of the Schur algebra.** When the tensor degree `n` is at most the
dimension `d`, the operators on `(R^d)^{⊗n}` commuting with the action of `S_R(d, n)` are exactly
the images of the group algebra `R[𝔖_n]` under the place action, over every commutative
ring. -/
theorem centralizer_range_tensorAction_of_le (h : n ≤ d) :
    Subalgebra.centralizer R ((tensorAction R n (Pi.basisFun R (Fin d))).range :
        Set (Module.End R (⨂[R] _ : Fin n, Fin d → R))) =
      (permTensorActionAlgHom R d n).range := by
  rw [range_tensorAction, ← permTensorAction_def, ← permTensorActionAlgHom_def,
    ← AlgHom.coe_range]
  exact centralizer_centralizer_range_permTensorActionAlgHom_of_le h

end SchurAlgebra

variable (R d n) in
/-- **Schur–Weyl duality, the reverse commutant, for `n ≤ d`.** The right place action
`v_I · σ = v_{I ∘ σ}` is an isomorphism of `R`-algebras from the opposite group algebra
`R[𝔖_n]ᵐᵒᵖ` onto the commutant of the Schur algebra `S_R(d, n)` on `(R^d)^{⊗n}`, over every
commutative ring. -/
noncomputable def rightPermTensorActionEquivSchurCentralizer (h : n ≤ d) :
    (MonoidAlgebra R (Equiv.Perm (Fin n)))ᵐᵒᵖ ≃ₐ[R]
      Subalgebra.centralizer R ((SchurAlgebra.tensorAction R n (Pi.basisFun R (Fin d))).range :
        Set (Module.End R (⨂[R] _ : Fin n, Fin d → R))) :=
  (rightPermTensorActionEquivRange R d n h).trans
    (Subalgebra.equivOfEq _ _ (SchurAlgebra.centralizer_range_tensorAction_of_le h).symm)

/-- The isomorphism onto the commutant of the Schur algebra acts by right place
permutations. -/
@[simp]
theorem rightPermTensorActionEquivSchurCentralizer_apply (h : n ≤ d)
    (a : (MonoidAlgebra R (Equiv.Perm (Fin n)))ᵐᵒᵖ) :
    (rightPermTensorActionEquivSchurCentralizer R d n h a :
      Module.End R (⨂[R] _ : Fin n, Fin d → R)) = rightPermTensorActionAlgHom R d n a := by
  rw [rightPermTensorActionEquivSchurCentralizer, AlgEquiv.trans_apply, Subalgebra.equivOfEq_apply,
    rightPermTensorActionEquivRange_apply]

/-- The group-algebra element corresponding to an operator commuting with the Schur algebra
has, at `σ`, the coefficient of the word `w ∘ σ` in the image of the distinct-letter word
`w = (0, 1, …, n - 1)`. -/
theorem rightPermTensorActionEquivSchurCentralizer_symm_coeff (h : n ≤ d)
    (x : Subalgebra.centralizer R ((SchurAlgebra.tensorAction R n (Pi.basisFun R (Fin d))).range :
      Set (Module.End R (⨂[R] _ : Fin n, Fin d → R))))
    (σ : Equiv.Perm (Fin n)) :
    ((rightPermTensorActionEquivSchurCentralizer R d n h).symm x).unop.coeff σ =
      (tensorPowerBasis R d n).repr
        (x.val (tensorPowerBasis R d n (Fin.castLE h))) (Fin.castLE h ∘ σ) := by
  rw [rightPermTensorActionEquivSchurCentralizer, AlgEquiv.symm_trans_apply,
    Subalgebra.equivOfEq_symm, rightPermTensorActionEquivRange_symm_coeff,
    Subalgebra.equivOfEq_apply]

end TauCeti
