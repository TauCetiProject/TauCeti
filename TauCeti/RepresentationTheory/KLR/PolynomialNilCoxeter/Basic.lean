/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.NilCoxeter.Skew
public import TauCeti.GroupTheory.Perm.Coxeter
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.LinearAlgebra.StdBasis

/-!
# The polynomial–nilCoxeter algebra with colour idempotents

A permutation acts on a family of polynomials indexed by colour sequences by moving both
the variables and the sequence labels. The skew nilCoxeter algebra for this action has
terms `f e(i) T_w`, with product zero unless the intermediate colour sequences agree and
the Coxeter lengths add. In the remaining case its product is
`f w(g) e(i) T_(wv)`.

This is the model algebra for the associated graded of the crossing filtration of a
quiver Hecke algebra. The construction here is independent of the crossing parameters;
identifying it with that associated graded requires the PBW theorem.
For finitely many colours its coefficient algebra is the direct sum of the polynomial
summands on all length-`n` sequences. For infinite colour sets the same construction uses
the full product instead, so no finite-sum-of-idempotents assertion is made there.

The action, terms, product rule and basis are constructed for any label type with an
explicit permutation action. This includes all colour sequences and the sequences of a
fixed content, using their respective actions on labels.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2–3.2.3,
  for the polynomial–nilCoxeter product in the PBW theorem.
-/

public section

noncomputable section

namespace TauCeti.KLR

open MvPolynomial

variable (R X : Type*) [CommSemiring R] (n : ℕ)
    (σ : Equiv.Perm (Fin n) →* Equiv.Perm X)

/-- Permutations act on polynomial families by renaming variables and moving labels by `σ`. -/
def labelPolynomialAction : Equiv.Perm (Fin n) →*
    ((X → MvPolynomial (Fin n) R) ≃ₐ[R] (X → MvPolynomial (Fin n) R)) where
  toFun w :=
    (AlgEquiv.piCongrRight fun _ : X => MvPolynomial.renameEquiv R w).trans
      (AlgEquiv.piCongrLeft' R (fun _ : X => MvPolynomial (Fin n) R) (σ w))
  map_one' := by ext f i; simp [← Equiv.Perm.inv_def]
  map_mul' w v := by
    ext f i
    simp [rename_rename, ← Equiv.Perm.inv_def, Equiv.Perm.coe_mul]

/-- A polynomial family's value is taken at the inverse translate of its target label. -/
@[simp]
theorem labelPolynomialAction_apply (w : Equiv.Perm (Fin n))
    (f : X → MvPolynomial (Fin n) R) (i : X) :
    labelPolynomialAction R X n σ w f i = rename w (f ((σ w).symm i)) := (rfl)

/-- The action carries a single summand to the translated label. -/
@[simp]
theorem labelPolynomialAction_single [DecidableEq X] (w : Equiv.Perm (Fin n))
    (i : X) (p : MvPolynomial (Fin n) R) :
    labelPolynomialAction R X n σ w (Pi.single i p) =
      Pi.single (σ w i) (rename w p) := by
  classical
  ext j
  simp only [labelPolynomialAction_apply, Pi.single_apply, Equiv.symm_apply_eq]
  split_ifs <;> simp_all

/-- Permutations move all colour sequences by precomposition with the inverse permutation. -/
def sequenceLabelAction (I : Type*) : Equiv.Perm (Fin n) →* Equiv.Perm (Fin n → I) where
  toFun w := Equiv.arrowCongr w (Equiv.refl I)
  map_one' := by ext i r; rfl
  map_mul' w v := by ext i r; rfl

/-- The label action precomposes a sequence with the inverse strand permutation. -/
@[simp]
theorem sequenceLabelAction_apply (I : Type*) (w : Equiv.Perm (Fin n)) (i : Fin n → I) :
    sequenceLabelAction n I w i = i ∘ (w⁻¹ : Equiv.Perm (Fin n)) := (rfl)

/-- The inverse label action precomposes a sequence with the strand permutation. -/
@[simp]
theorem sequenceLabelAction_symm_apply (I : Type*) (w : Equiv.Perm (Fin n)) (i : Fin n → I) :
    (sequenceLabelAction n I w).symm i = i ∘ w := (rfl)

/-- Permutations act simultaneously on polynomial variables and colour-sequence labels.
The value on the target sequence `i` is obtained from the source sequence `i ∘ w`. -/
abbrev sequencePolynomialAction (R I : Type*) [CommSemiring R] (n : ℕ) :=
  labelPolynomialAction R (Fin n → I) n (sequenceLabelAction n I)

/-- The simultaneous action on an all-sequence polynomial family, as precomposition. -/
theorem sequencePolynomialAction_apply (R I : Type*) [CommSemiring R] (n : ℕ)
    (w : Equiv.Perm (Fin n))
    (p : (Fin n → I) → MvPolynomial (Fin n) R) (i : Fin n → I) :
    sequencePolynomialAction R I n w p i = rename w (p (i ∘ w)) := (rfl)

/-- The polynomial–nilCoxeter model on all colour sequences of length `n`.
For finite colours, its coefficients are exactly the finite sum of polynomial summands. -/
abbrev polynomialNilCoxeterAlgebra (R I : Type*) [CommSemiring R] (n : ℕ) : Subalgebra R
    (Module.End R (Equiv.Perm (Fin n) →₀ ((Fin n → I) → MvPolynomial (Fin n) R))) :=
  (permCoxeterSystem n).skewNilCoxeterAlgebra (sequencePolynomialAction R I n)

/-- A polynomial supported on a single label, followed by a nilCoxeter element. -/
def polynomialNilCoxeterTerm (i : X) (w : Equiv.Perm (Fin n)) :
    MvPolynomial (Fin n) R →ₗ[R]
      (permCoxeterSystem n).skewNilCoxeterAlgebra (labelPolynomialAction R X n σ) := by
  classical
  exact (LinearMap.single R (fun _ : X => MvPolynomial (Fin n) R) i).smulRight
    ((permCoxeterSystem n).skewNilCoxeterT (labelPolynomialAction R X n σ) w)

/-- A term is its coefficient family times the standard nilCoxeter element. -/
theorem polynomialNilCoxeterTerm_apply [DecidableEq X] (i : X) (w : Equiv.Perm (Fin n))
    (p : MvPolynomial (Fin n) R) :
    polynomialNilCoxeterTerm R X n σ i w p =
      (Pi.single i p : X → MvPolynomial (Fin n) R) •
        (permCoxeterSystem n).skewNilCoxeterT (labelPolynomialAction R X n σ) w := by
  -- The definition chooses classical equality; Pi.single is independent of that choice.
  classical
  simp only [polynomialNilCoxeterTerm, LinearMap.smulRight_apply, LinearMap.single_apply]
  congr 1
  congr
  exact Subsingleton.elim _ _

/-- The full product rule: intermediate labels must match and lengths must add. -/
theorem polynomialNilCoxeterTerm_mul [DecidableEq X] (i j : X) (u v : Equiv.Perm (Fin n))
    (p q : MvPolynomial (Fin n) R) :
    polynomialNilCoxeterTerm R X n σ i u p * polynomialNilCoxeterTerm R X n σ j v q =
      if (permCoxeterSystem n).length (u * v) =
          (permCoxeterSystem n).length u + (permCoxeterSystem n).length v ∧
          i = σ u j then
        polynomialNilCoxeterTerm R X n σ i (u * v) (p * rename u q) else 0 := by
  classical
  rw [polynomialNilCoxeterTerm_apply, polynomialNilCoxeterTerm_apply,
    CoxeterSystem.smul_skewNilCoxeterT_mul_smul_skewNilCoxeterT]
  rw [labelPolynomialAction_single]
  rw [← Pi.single_mul_left]
  split_ifs <;> simp_all [polynomialNilCoxeterTerm_apply]

/-- Moving a monomial and its label through a permutation gives the indices of the
corresponding polynomial–nilCoxeter basis vector. -/
def polynomialNilCoxeterBasisIndexEquiv {X : Type*} (n : ℕ)
    (σ : Equiv.Perm (Fin n) →* Equiv.Perm X) :
    Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × X ≃
      (Σ _ : X, Fin n →₀ ℕ) × Equiv.Perm (Fin n) where
  toFun x := (⟨σ x.1 x.2.2, Finsupp.domCongr x.1 x.2.1⟩, x.1)
  invFun y := (y.2, (Finsupp.domCongr y.2).symm y.1.2, (σ y.2).symm y.1.1)
  left_inv x := by simp only [Equiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  right_inv y := by simp only [Equiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- The basis reindexing moves the label and monomial by the given permutation. -/
@[simp]
theorem polynomialNilCoxeterBasisIndexEquiv_apply {X : Type*} (n : ℕ)
    (σ : Equiv.Perm (Fin n) →* Equiv.Perm X)
    (x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × X) :
    polynomialNilCoxeterBasisIndexEquiv n σ x =
      (⟨σ x.1 x.2.2, Finsupp.domCongr x.1 x.2.1⟩, x.1) := by rfl

/-- For finitely many labels, label idempotents, monomials and permutations give a basis
of the polynomial–nilCoxeter algebra over the coefficient semiring. -/
def polynomialNilCoxeterBasis [Finite X] :
    Module.Basis ((Σ _ : X, Fin n →₀ ℕ) × Equiv.Perm (Fin n)) R
      ((permCoxeterSystem n).skewNilCoxeterAlgebra (labelPolynomialAction R X n σ)) :=
  letI := Fintype.ofFinite X
  (Pi.basis fun _ : X => MvPolynomial.basisMonomials (Fin n) R).smulTower
    ((permCoxeterSystem n).skewNilCoxeterBasis (labelPolynomialAction R X n σ))

/-- The basis vectors are precisely monomials on single label summands times `T_w`. -/
@[simp]
theorem polynomialNilCoxeterBasis_apply [Finite X] (i : X)
    (d : Fin n →₀ ℕ) (w : Equiv.Perm (Fin n)) :
    polynomialNilCoxeterBasis R X n σ (⟨i, d⟩, w) =
      polynomialNilCoxeterTerm R X n σ i w (monomial d 1) := by
  classical
  simp [polynomialNilCoxeterBasis, polynomialNilCoxeterTerm_apply]

end TauCeti.KLR
