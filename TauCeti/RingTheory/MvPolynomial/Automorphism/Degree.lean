/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Automorphism.Affine
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.RingTheory.MvPolynomial.Automorphism.Basic

/-!
# The degree of a polynomial automorphism

The *degree* of an automorphism `α` of the polynomial ring `R[X_σ]` in finitely many variables is
the largest total degree of the polynomials `α (X i)`. It is submultiplicative, the affine
automorphisms are those of degree one, and composing with an affine automorphism on either side
does not change the degree.

The degree of an automorphism and that of its inverse differ in general: in three variables
`(x + y², y + z², z)` has degree `2` and its inverse `(x - (y - z²)², y - z², z)` has degree `4`.
For tame automorphisms of the plane they agree, see
`TauCeti.RingTheory.MvPolynomial.Automorphism.Amalgam`.

## Main definitions

* `AlgEquiv.totalDegree`: the degree of an automorphism of `R[X_σ]`.

## Main results

* `AlgEquiv.totalDegree_mul_le`: the degree is submultiplicative.
* `AlgEquiv.totalDegree_eq_one_iff`: over a nontrivial ring, the automorphisms of degree one are the
  affine ones.
* `AlgEquiv.totalDegree_mul_of_mem_affineSubgroup_left` and
  `AlgEquiv.totalDegree_mul_of_mem_affineSubgroup_right`: composing with an affine automorphism
  preserves the degree.

## References

* A. van den Essen, *Polynomial Automorphisms and the Jacobian Conjecture*, Progress in
  Mathematics 190, Birkhäuser, 2000, Chapter 5.
-/

public section

open MvPolynomial

namespace AlgEquiv

variable {σ R : Type*}

section CommSemiring

variable [CommSemiring R]

/-- The value of an automorphism of `R[X_σ]` on a variable is not constant. -/
theorem totalDegree_apply_X_pos [Nontrivial R] (α : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R)
    (i : σ) : 0 < (α (X i)).totalDegree := by
  refine Nat.pos_of_ne_zero fun h ↦ ?_
  have hX : X i = C ((α (X i)).coeff 0) := α.injective <| by
    rw [algEquiv_C]
    exact totalDegree_eq_zero_iff_eq_C.1 h
  simpa using congrArg MvPolynomial.totalDegree hX

/-- If the images of the variables under an automorphism have total degree at most `D`, then the
automorphism multiplies the total degree of a polynomial by at most `D`. -/
private theorem totalDegree_apply_le_of_forall {α : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R} {D : ℕ}
    (h : ∀ i, (α (X i)).totalDegree ≤ D) (p : MvPolynomial σ R) :
    (α p).totalDegree ≤ p.totalDegree * D := by
  have hp : α p = aeval (fun i ↦ α (X i)) p :=
    DFunLike.congr_fun (aeval_unique (α : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)) p
  rw [hp]
  exact totalDegree_aeval_le p fun i _ ↦ h i

variable [Fintype σ]

/-- The degree of an automorphism `α` of `R[X_σ]`, for finitely many variables: the largest total
degree of the polynomials `α (X i)`. -/
noncomputable def totalDegree (α : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) : ℕ :=
  Finset.univ.sup fun i ↦ (α (X i)).totalDegree

theorem totalDegree_le_iff {α : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R} {d : ℕ} :
    α.totalDegree ≤ d ↔ ∀ i, (α (X i)).totalDegree ≤ d := by
  simp [totalDegree]

variable (α β : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R)

theorem totalDegree_apply_X_le (i : σ) : (α (X i)).totalDegree ≤ α.totalDegree :=
  totalDegree_le_iff.1 le_rfl i

/-- An automorphism of degree `d` multiplies the total degree of a polynomial by at most `d`. -/
theorem totalDegree_apply_le (p : MvPolynomial σ R) :
    (α p).totalDegree ≤ p.totalDegree * α.totalDegree :=
  totalDegree_apply_le_of_forall α.totalDegree_apply_X_le p

/-- The degree of polynomial automorphisms is submultiplicative. -/
theorem totalDegree_mul_le : (α * β).totalDegree ≤ α.totalDegree * β.totalDegree :=
  totalDegree_le_iff.2 fun i ↦ (α.totalDegree_apply_le (β (X i))).trans <| by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (β.totalDegree_apply_X_le i)

theorem totalDegree_pos [Nontrivial R] [Nonempty σ] : 0 < α.totalDegree :=
  (α.totalDegree_apply_X_pos (Classical.arbitrary σ)).trans_le (α.totalDegree_apply_X_le _)

@[simp]
theorem totalDegree_one [Nontrivial R] [Nonempty σ] :
    (1 : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R).totalDegree = 1 :=
  (totalDegree_le_iff.2 fun i ↦ TauCeti.totalDegree_X_le i).antisymm (totalDegree_pos _)

/-- The degree of an automorphism of `R[x, y]` is the larger of the degrees of the images of `x`
and `y`. -/
theorem totalDegree_fin_two (α : MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R) :
    α.totalDegree = max (α (X 0)).totalDegree (α (X 1)).totalDegree := by
  simp [totalDegree, Fin.univ_succ]

end CommSemiring

variable [CommRing R] {α β : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R}

/-- An affine automorphism preserves the total degree of every polynomial. -/
theorem totalDegree_apply_of_mem_affineSubgroup (hα : α ∈ affineSubgroup σ R)
    (p : MvPolynomial σ R) : (α p).totalDegree = p.totalDegree := by
  have h {γ : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R} (hγ : γ ∈ affineSubgroup σ R)
      (q : MvPolynomial σ R) : (γ q).totalDegree ≤ q.totalDegree := by
    simpa using totalDegree_apply_le_of_forall (mem_affineSubgroup.1 hγ) q
  refine (h hα p).antisymm ?_
  simpa [AlgEquiv.aut_inv] using h (inv_mem hα) (α p)

variable [Fintype σ]

theorem totalDegree_le_one_iff : α.totalDegree ≤ 1 ↔ α ∈ affineSubgroup σ R :=
  totalDegree_le_iff.trans mem_affineSubgroup.symm

/-- Over a nontrivial ring, the automorphisms of degree one are the affine automorphisms. -/
theorem totalDegree_eq_one_iff [Nontrivial R] [Nonempty σ] :
    α.totalDegree = 1 ↔ α ∈ affineSubgroup σ R := by
  rw [← totalDegree_le_one_iff]
  have := α.totalDegree_pos
  omega

/-- Composing on the left with an affine automorphism does not change the degree of an
automorphism. -/
theorem totalDegree_mul_of_mem_affineSubgroup_left (hα : α ∈ affineSubgroup σ R) :
    (α * β).totalDegree = β.totalDegree := by
  simp only [totalDegree, AlgEquiv.mul_apply, totalDegree_apply_of_mem_affineSubgroup hα]

/-- Composing on the right with an affine automorphism does not change the degree of an
automorphism. -/
theorem totalDegree_mul_of_mem_affineSubgroup_right (hβ : β ∈ affineSubgroup σ R) :
    (α * β).totalDegree = α.totalDegree := by
  have h {γ δ : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R} (hδ : δ ∈ affineSubgroup σ R) :
      (γ * δ).totalDegree ≤ γ.totalDegree := (totalDegree_mul_le γ δ).trans <| by
    simpa using Nat.mul_le_mul_left γ.totalDegree (totalDegree_le_one_iff.2 hδ)
  refine (h hβ).antisymm ?_
  simpa using h (γ := α * β) (inv_mem hβ)

end AlgEquiv
