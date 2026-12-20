/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Matrix.Translations
import TauCeti.LinearAlgebra.Dual.Interpolation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# A polynomial that separates a point from an algebraic subgroup

Choose interpolation points for a space of functions that vanish on the
subgroup. Include the inverse of the point to separate. The interpolation
matrix has determinant one at the identity and a zero row at the point.
Right translation by the subgroup multiplies this determinant by a scalar.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §5, pp. 359–362.
-/

public section

open TauCeti
open Set MvPolynomial

namespace TauCeti

variable {G ι K : Type*} [Field K] [Group G] [Fintype ι] [DecidableEq ι]
  {ρ : G →* Matrix.GeneralLinearGroup ι K}

/-- Separate any point outside an algebraic subgroup by a polynomial
whose right translates by the subgroup are scalar multiples of itself. -/
theorem exists_separating_semiInvariant {U : Subgroup G} {g : G}
    (hU : IsAlgebraicSet (matrixCoordinates ρ) (U : Set G)) (hg : g ∉ U) :
    ∃ p : MvPolynomial (ι × ι) K,
      eval (matrixCoordinates ρ 1) p = 1 ∧ eval (matrixCoordinates ρ g) p = 0 ∧
      ∀ x : G, ∀ u ∈ U, eval (matrixCoordinates ρ (x * u)) p =
        eval (matrixCoordinates ρ x) p * eval (matrixCoordinates ρ u) p := by
  obtain ⟨q, hq, hne⟩ : ∃ q : MvPolynomial (ι × ι) K,
      (∀ u ∈ U, eval (matrixCoordinates ρ u) q = 0) ∧
      eval (matrixCoordinates ρ g⁻¹) q ≠ 0 := by
    by_contra! he
    exact hg (U.inv_mem_iff.mp (isAlgebraicSet_iff.mp hU g⁻¹ he))
  obtain ⟨V, hv, hy, hz, hr, hp⟩ := exists_vanishing_translation_space hq hne
  obtain ⟨d, x, b, ⟨i₀, hi₀⟩, hb, hi⟩ := V.exists_interpolation_at hy
  let M (a : G) : Matrix (Fin d) (Fin d) K := Matrix.of fun i j ↦ (b j).val (x i * a)
  have hM : ∀ i j, ∃ p : MvPolynomial (ι × ι) K, ∀ a,
      eval (matrixCoordinates ρ a) p = M a i j := fun i j ↦ hp (b j) (x i)
  choose P hP using hM
  let p := (Matrix.of P).det
  have he (a : G) : eval (matrixCoordinates ρ a) p = (M a).det := by
    unfold p
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact hP i j a
  refine ⟨p, ?_, ?_, ?_⟩
  · have h1 : M 1 = 1 := by
      ext i j
      rw [Matrix.one_apply]
      simp only [M, Matrix.of_apply]
      rw [mul_one, hb]
    rw [he, h1, Matrix.det_one]
  · rw [he]
    apply Matrix.det_eq_zero_of_row_eq_zero i₀
    intro j
    simp only [M, Matrix.of_apply]
    rw [hi₀, inv_mul_cancel]
    exact hz _ _ U.one_mem
  · intro a u hu
    have hm : M (a * u) = M a * M u := by
      ext i j
      rw [Matrix.mul_apply]
      let f : V := ⟨_, hr (b j) u hu⟩
      simp only [M, Matrix.of_apply]
      rw [← mul_assoc]
      exact hi f (x i * a)
    rw [he, he, he, hm, Matrix.det_mul]

end TauCeti
