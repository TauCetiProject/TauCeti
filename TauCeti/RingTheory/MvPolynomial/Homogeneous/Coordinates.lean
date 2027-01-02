/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous polynomial functions in basis coordinates

For a basis `b`, `b.homogeneousFunctions n` is the submodule of functions represented by
homogeneous polynomials of degree `n` in the coordinates of `b`. Multiplication adds degrees.
For instance, a linear functional applied to the `n`th power in a finite free algebra gives a
function in this submodule, even when the multiplication is nonassociative.
-/

public section

noncomputable section

namespace Module.Basis

section Functions

variable {R A κ : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- The functions on `A` that are homogeneous polynomials of degree `n` in the coordinates of the
basis `b`. -/
def homogeneousFunctions (b : Module.Basis κ R A) (n : ℕ) : Submodule R (A → R) :=
  (MvPolynomial.homogeneousSubmodule κ R n).map
    (LinearMap.pi fun x ↦ (MvPolynomial.aeval (b.repr x)).toLinearMap)

/-- Membership is witnessed by one homogeneous polynomial valid at every point. -/
theorem mem_homogeneousFunctions {b : Module.Basis κ R A} {f : A → R} {n : ℕ} :
    f ∈ homogeneousFunctions b n ↔
      ∃ P : MvPolynomial κ R, P.IsHomogeneous n ∧ ∀ x, MvPolynomial.eval (b.repr x) P = f x := by
  simp [homogeneousFunctions, funext_iff, MvPolynomial.aeval_eq_eval]

/-- Pointwise multiplication adds the degrees of homogeneous polynomial functions. -/
theorem mul_mem_homogeneousFunctions {b : Module.Basis κ R A} {f g : A → R} {m n : ℕ}
    (hf : f ∈ homogeneousFunctions b m) (hg : g ∈ homogeneousFunctions b n) :
    f * g ∈ homogeneousFunctions b (m + n) := by
  obtain ⟨P, hP, hf⟩ := mem_homogeneousFunctions.1 hf
  obtain ⟨Q, hQ, hg⟩ := mem_homogeneousFunctions.1 hg
  exact mem_homogeneousFunctions.2 ⟨P * Q, hP.mul hQ, fun x ↦ by
    rw [map_mul, hf, hg, Pi.mul_apply]⟩

end Functions

variable {R A κ : Type*} [CommSemiring R] [NonAssocSemiring A] [Module R A]

/-- A linear functional of `x ^ n` is a homogeneous polynomial of degree `n`. -/
theorem apply_npowRec_mem_homogeneousFunctions [SMulCommClass R A A] [IsScalarTower R A A]
    [Finite κ] (b : Module.Basis κ R A) (f : A →ₗ[R] R) (n : ℕ) :
    (fun x ↦ f (npowRec n x)) ∈ homogeneousFunctions b n := by
  have := Fintype.ofFinite κ
  induction n generalizing f with
  | zero =>
    exact mem_homogeneousFunctions.2 ⟨MvPolynomial.C (f 1), MvPolynomial.isHomogeneous_C _ _,
      fun x ↦ by rw [MvPolynomial.eval_C, npowRec]⟩
  | succ n ih =>
    -- Expand the last factor of `x ^ (n + 1) = x ^ n * x` in the basis.
    have h : (fun x ↦ f (npowRec (n + 1) x)) =
        ∑ j, (fun x ↦ (f ∘ₗ LinearMap.mulRight R (b j)) (npowRec n x)) * fun x ↦ b.repr x j := by
      ext x
      conv_lhs => rw [npowRec]; enter [2, 2]; rw [← b.sum_repr x]
      simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul, Finset.sum_apply,
        Pi.mul_apply, LinearMap.comp_apply, LinearMap.mulRight_apply, mul_comm (b.repr x _)]
    rw [h]
    exact Submodule.sum_mem _ fun j _ ↦ mul_mem_homogeneousFunctions (ih _)
      (mem_homogeneousFunctions.2 ⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X _ _,
        fun x ↦ MvPolynomial.eval_X j⟩)

end Module.Basis
