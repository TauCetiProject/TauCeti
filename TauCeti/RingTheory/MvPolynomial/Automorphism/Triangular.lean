/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Triangular
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.Algebra.MvPolynomial.Variables
import TauCeti.RingTheory.MvPolynomial.Automorphism.Basic

/-!
# The triangular subgroup of the automorphism group of a polynomial ring

Let the variables `σ` carry a preorder. An automorphism `α` of `R[X_σ]` is *triangular*
when each `α (X i)` is `u X i + g` with `u` a unit of `R` and `g` a polynomial in the variables
`X j`, `j < i`, that is, when the family `(α (X i))ᵢ` is triangular for `<` in the sense of
`MvPolynomial.IsTriangular`. The triangular automorphisms form a subgroup
`MvPolynomial.triangularSubgroup σ R`, also called the de Jonquières group: a triangular
automorphism `α` maps each subring `R[X j : j < i]` into itself, and so does its inverse: if `p`
involves a variable outside `{j | j < i}`, then `α p` involves a maximal one of these variables.
The order need not be well-founded. For a well-founded order, every triangular family comes from an
automorphism, see `MvPolynomial.IsTriangular.algEquiv`.

For the plane `R[x, y]`, see `TauCeti.RingTheory.MvPolynomial.Automorphism.Plane`.

## Main definitions

* `MvPolynomial.triangularSubgroup`: the group of triangular automorphisms.

## Main results

* `MvPolynomial.mem_triangularSubgroup`: an automorphism is in the triangular subgroup if and only
  if its values on the variables form a triangular family.

## References

* A. van den Essen, *Polynomial Automorphisms and the Jacobian Conjecture*, Progress in
  Mathematics 190, Birkhäuser, 2000, Chapter 5.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] [Preorder σ]

/-- An endomorphism maps `R[X j : j < i]` into itself if its values on the variables `X j`,
`j < i`, are of triangular form. -/
private theorem apply_mem_supported_Iio {φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R} {i : σ}
    (hφ : ∀ j < i, ∃ (u : Rˣ) (g : MvPolynomial σ R),
      g ∈ supported R (Set.Iio j) ∧ φ (X j) = C (u : R) * X j + g)
    {p : MvPolynomial σ R} (hp : p ∈ supported R (Set.Iio i)) : φ p ∈ supported R (Set.Iio i) := by
  refine algHom_apply_mem_of_mem_supported (fun j hj ↦ ?_) hp
  obtain ⟨u, g, hg, h⟩ := hφ j hj
  have hX : (X j : MvPolynomial σ R) ∈ supported R (Set.Iio i) :=
    Algebra.subset_adjoin ⟨j, hj, rfl⟩
  rw [h]
  exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ _) hX)
    (supported_mono (Set.Iio_subset_Iio (le_of_lt hj)) hg)

/-- If an automorphism `α` has values of triangular form on the variables and `α p` is in
`R[X j : j < i]`, then so is `p`. -/
private theorem mem_supported_Iio_of_apply_mem {α : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R}
    (hα : ∀ j, ∃ (u : Rˣ) (g : MvPolynomial σ R),
      g ∈ supported R (Set.Iio j) ∧ α (X j) = C (u : R) * X j + g)
    {i : σ} {p : MvPolynomial σ R} (hp : α p ∈ supported R (Set.Iio i)) :
    p ∈ supported R (Set.Iio i) := by
  classical
  rw [mem_supported]
  by_contra hne
  obtain ⟨l, hl, hli⟩ := Set.not_subset.1 hne
  -- Take a maximal variable `X k` of `p` that is not among the `X j`, `j < i`.
  obtain ⟨k, hk, hmax⟩ := (p.vars.filter fun j ↦ ¬ j < i).exists_maximal
    ⟨l, Finset.mem_filter.2 ⟨hl, hli⟩⟩
  obtain ⟨hkp, hki⟩ := Finset.mem_filter.1 hk
  have hle {s : Set σ} (hs : k ∉ s) : supported R s ≤ supported R {k}ᶜ :=
    supported_mono (Set.subset_compl_singleton_iff.2 hs)
  have hX {j : σ} (hj : j ≠ k) : (X j : MvPolynomial σ R) ∈ supported R {k}ᶜ :=
    Algebra.subset_adjoin ⟨j, hj, rfl⟩
  obtain ⟨u, g, hg, hαk⟩ := hα k
  -- Substituting `-u⁻¹ g` for `X k` sends `α (X k) = u X k + g` to `0` and fixes `α p`.
  set r : MvPolynomial σ R := -(C ((u⁻¹ : Rˣ) : R) * g) with hr
  have hαk' : aeval (Function.update X k r) (α (X k)) = 0 := by
    rw [hαk, map_add, map_mul, aeval_C, algebraMap_eq, aeval_X, Function.update_self,
      aeval_update_of_mem_supported k r (hle (s := Set.Iio k) (lt_irrefl k) hg), hr]
    linear_combination (-g) * C_mul_C_inv (σ := σ) u
  have h : α (aeval (Function.update X k 0) p) = α p := by
    rw [← aeval_update_of_mem_supported k r (hle (s := Set.Iio i) hki hp)]
    refine hom_congr_vars (f₁ := (α.toAlgHom.comp (aeval (Function.update X k 0))).toRingHom)
      (f₂ := ((aeval (Function.update X k r)).comp α.toAlgHom).toRingHom)
      (by ext; simp) (fun j hj _ ↦ ?_) rfl
    by_cases hjk : j = k
    · simpa [hjk] using hαk'.symm
    · have hkj : ¬ k < j := fun hlt ↦ hlt.not_ge <|
        hmax (Finset.mem_filter.2 ⟨hj, fun hji ↦ hki (hlt.trans hji)⟩) hlt.le
      have hαj : α (X j) ∈ supported R {k}ᶜ := by
        obtain ⟨v, g', hg', hv⟩ := hα j
        rw [hv]
        exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ _) (hX hjk))
          (hle (s := Set.Iio j) hkj hg')
      simp [hjk, aeval_update_of_mem_supported k r hαj]
  -- So `p` does not involve `X k`.
  have hmem : aeval (Function.update X k 0) p ∈ supported R {k}ᶜ := by
    refine algHom_apply_mem_of_mem_supported (fun j _ ↦ ?_) (mem_supported_vars p)
    by_cases hjk : j = k
    · simp [hjk]
    · simpa [hjk] using hX hjk
  rw [α.injective h] at hmem
  exact Set.mem_compl_singleton_iff.1 (mem_supported.1 hmem hkp) rfl

variable (σ R) in
/-- **The triangular subgroup** of the automorphism group of `R[X_σ]`, for a preorder on
the variables: the automorphisms `α` for which every `α (X i)` is a unit multiple of `X i` plus a
polynomial in the variables `X j` with `j < i`. -/
def triangularSubgroup : Subgroup (MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) where
  carrier := {α | IsTriangular (· < ·) fun i ↦ α (X i)}
  one_mem' := isTriangular_X _
  mul_mem' {α β} hα hβ := by
    simp only [Set.mem_ofPred_eq, isTriangular_iff_supported, Set.Iio_def] at hα hβ ⊢
    intro i
    obtain ⟨u, g, hg, h⟩ := hβ i
    obtain ⟨u', g', hg', h'⟩ := hα i
    refine ⟨u * u', C (u : R) * g' + α g, add_mem (mul_mem (Subalgebra.algebraMap_mem _ _) hg')
      (apply_mem_supported_Iio (φ := α) (fun j _ ↦ hα j) hg), ?_⟩
    rw [AlgEquiv.mul_apply, h, map_add, map_mul, h', algEquiv_C, Units.val_mul, C_mul]
    ring
  inv_mem' {α} hα := by
    simp only [Set.mem_ofPred_eq, isTriangular_iff_supported, Set.Iio_def] at hα ⊢
    intro i
    obtain ⟨u, g, hg, h⟩ := hα i
    refine ⟨u⁻¹, -(C ((u⁻¹ : Rˣ) : R) * α⁻¹ g), neg_mem (mul_mem (Subalgebra.algebraMap_mem _ _)
      (mem_supported_Iio_of_apply_mem hα ?_)), ?_⟩
    · rwa [AlgEquiv.aut_inv, α.apply_symm_apply]
    · have h' : X i = C (u : R) * α⁻¹ (X i) + α⁻¹ g := by
        rw [← algEquiv_C α⁻¹ (u : R), ← map_mul, ← map_add, ← h, AlgEquiv.aut_inv,
          α.symm_apply_apply]
      linear_combination (-C ((u⁻¹ : Rˣ) : R)) * h' - α⁻¹ (X i) * C_inv_mul_C (σ := σ) u

/-- An automorphism `α` is in the triangular subgroup when the family of the `α (X i)` is
triangular for the order of the variables. -/
@[simp]
theorem mem_triangularSubgroup {α : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R} :
    α ∈ triangularSubgroup σ R ↔ IsTriangular (· < ·) fun i ↦ α (X i) :=
  Iff.rfl

end MvPolynomial
