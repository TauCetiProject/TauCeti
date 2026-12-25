/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Supported
public import TauCeti.RingTheory.MvPolynomial.Triangular

/-!
# The triangular subgroup of the automorphism group of a polynomial ring

Let the variables `σ` carry a well-founded order. An automorphism `α` of `R[X_σ]` is *triangular*
when each `α (X i)` is `u X i + g` with `u` a unit of `R` and `g` a polynomial in the variables
`X j`, `j < i`, that is, when the family `(α (X i))ᵢ` is triangular for `<` in the sense of
`MvPolynomial.IsTriangular`. The triangular automorphisms form a subgroup
`MvPolynomial.triangularSubgroup σ R`, also called the de Jonquières group: a triangular
automorphism maps each subring `R[X j : j < i]` into itself, and back-substitution shows by
induction on `i` that so does its inverse.

For the plane `R[x, y]`, see `TauCeti.RingTheory.MvPolynomial.Automorphism.Plane`.

## Main definitions

* `MvPolynomial.triangularSubgroup`: the group of triangular automorphisms.

## References

* A. van den Essen, *Polynomial Automorphisms and the Jacobian Conjecture*, Progress in
  Mathematics 190, Birkhäuser, 2000, Chapter 5.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] [Preorder σ]

/-- An automorphism maps `R[X j : j < i]` into itself if its values on the variables `X j`,
`j < i`, are of triangular form. -/
private theorem apply_mem_supported_Iio {φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R} {i : σ}
    (hφ : ∀ j < i, ∃ (u : Rˣ) (g : MvPolynomial σ R),
      g ∈ supported R (Set.Iio j) ∧ φ (X j) = C (u : R) * X j + g)
    {p : MvPolynomial σ R} (hp : p ∈ supported R (Set.Iio i)) : φ p ∈ supported R (Set.Iio i) := by
  suffices h : supported R (Set.Iio i) ≤ (supported R (Set.Iio i)).comap φ from h hp
  conv_lhs => rw [supported_eq_adjoin_X]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨j, hj, rfl⟩
  obtain ⟨u, g, hg, h⟩ := hφ j hj
  have hX : (X j : MvPolynomial σ R) ∈ supported R (Set.Iio i) :=
    Algebra.subset_adjoin ⟨j, hj, rfl⟩
  exact (Subalgebra.mem_comap _ _ _).2 <| h ▸ add_mem (mul_mem (Subalgebra.algebraMap_mem _ _) hX)
    (supported_mono (Set.Iio_subset_Iio hj.le) hg)

private theorem isTriangular_iff_supported {f : σ → MvPolynomial σ R} :
    IsTriangular (· < ·) f ↔ ∀ i, ∃ (u : Rˣ) (g : MvPolynomial σ R),
      g ∈ supported R (Set.Iio i) ∧ f i = C (u : R) * X i + g :=
  isTriangular_def.trans <| forall_congr' fun _ ↦ exists₂_congr fun _ _ ↦
    and_congr_left' (mem_supported (s := Set.Iio _)).symm

variable (σ R) in
/-- **The triangular subgroup** of the automorphism group of `R[X_σ]`, for a well-founded order on
the variables: the automorphisms `α` for which every `α (X i)` is a unit multiple of `X i` plus a
polynomial in the variables `X j` with `j < i`. -/
def triangularSubgroup [WellFoundedLT σ] :
    Subgroup (MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) where
  carrier := {α | IsTriangular (· < ·) fun i ↦ α (X i)}
  one_mem' := isTriangular_X _
  mul_mem' {α β} hα hβ := by
    simp only [Set.mem_ofPred_eq, isTriangular_iff_supported] at hα hβ ⊢
    intro i
    obtain ⟨u, g, hg, h⟩ := hβ i
    obtain ⟨u', g', hg', h'⟩ := hα i
    refine ⟨u * u', C (u : R) * g' + α g, add_mem (mul_mem (Subalgebra.algebraMap_mem _ _) hg')
      (apply_mem_supported_Iio (φ := α) (fun j _ ↦ hα j) hg), ?_⟩
    have hC : α (C (u : R)) = C (u : R) := α.commutes _
    rw [AlgEquiv.mul_apply, h, map_add, map_mul, h', hC, Units.val_mul, C_mul]
    ring
  inv_mem' {α} hα := by
    simp only [Set.mem_ofPred_eq, isTriangular_iff_supported] at hα ⊢
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      obtain ⟨u, g, hg, h⟩ := hα i
      refine ⟨u⁻¹, -(C ((u⁻¹ : Rˣ) : R) * α⁻¹ g), neg_mem (mul_mem (Subalgebra.algebraMap_mem _ _)
        (apply_mem_supported_Iio (φ := (α⁻¹ : _ ≃ₐ[R] _)) ih hg)), ?_⟩
      have hC : α⁻¹ (C (u : R)) = C (u : R) := (α⁻¹).commutes _
      have h' : X i = C (u : R) * α⁻¹ (X i) + α⁻¹ g := by
        rw [← hC, ← map_mul, ← map_add, ← h, AlgEquiv.aut_inv, α.symm_apply_apply]
      have hu : (C ((u⁻¹ : Rˣ) : R) * C (u : R) : MvPolynomial σ R) = 1 := by
        rw [← C_mul, Units.inv_mul, C_1]
      linear_combination (-C ((u⁻¹ : Rˣ) : R)) * h' - α⁻¹ (X i) * hu

/-- An automorphism `α` is in the triangular subgroup when the family of the `α (X i)` is
triangular for the order of the variables. -/
@[simp]
theorem mem_triangularSubgroup [WellFoundedLT σ] {α : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R} :
    α ∈ triangularSubgroup σ R ↔ IsTriangular (· < ·) fun i ↦ α (X i) :=
  Iff.rfl

end MvPolynomial
