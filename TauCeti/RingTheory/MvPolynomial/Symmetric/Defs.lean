/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Data.Fintype.Perm

/-!
# Values and coefficients of symmetric polynomials

A polynomial `f` is symmetric when it is fixed by every permutation of its variables
(`MvPolynomial.IsSymmetric`). Its values are then invariant under permuting the coordinates of
the point of evaluation, in any commutative semiring receiving the coefficients. Exchanging two
variables `X` and `Y` fixes `f`, which this file records coefficientwise.

## Main results

* `MvPolynomial.symmetricSubalgebra_map_renameEquiv`: renaming variables by an equivalence
  carries the symmetric subalgebra onto the symmetric subalgebra in the new variables.
* `MvPolynomial.IsSymmetric.eval₂_comp_perm`: a symmetric polynomial takes the same value at `x`
  and at `x ∘ e` for every permutation `e` of the variables, along any ring homomorphism.
* `MvPolynomial.IsSymmetric.coeff_single_add_single`: the coefficient of `XⁱYʲ` in a symmetric
  polynomial equals that of `XʲYⁱ`, for any two variables `X` and `Y`.
* `MvPolynomial.IsSymmetric.expand`: the substitution `x_i ↦ x_iⁿ` of `MvPolynomial.expand n`
  preserves symmetry.
* `MvPolynomial.exists_symmetricSubalgebra_eval_eq`: when the factorial of the number of variables
  is invertible, for every polynomial there is a symmetric one with the same value at each point
  where permuting the coordinates does not change the value of the given polynomial.

## References

* `MvPolynomial.exists_symmetricSubalgebra_eval_eq` is the averaging step in the proof of
  `exists_isCharacterSL` in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/GLRepresentation/SpecialLinear/CharacterSL.lean`, by Colin Defant
  (Apache-2.0).
-/

public section

namespace MvPolynomial

variable {R : Type*} [CommSemiring R]

/-- Renaming variables by an equivalence carries the symmetric subalgebra onto the
symmetric subalgebra in the new variables. -/
theorem symmetricSubalgebra_map_renameEquiv (R : Type*) [CommSemiring R]
    {σ τ : Type*} (e : σ ≃ τ) :
    (symmetricSubalgebra σ R).map (renameEquiv R e).toAlgHom =
      symmetricSubalgebra τ R := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hq.rename e
  · intro hp
    exact ⟨rename e.symm p, hp.rename _, by simp⟩

/-- A symmetric polynomial is invariant under permutations of the coordinates of the point of
evaluation, along any ring homomorphism `g`: `f(x ∘ e) = f(x)`. -/
theorem IsSymmetric.eval₂_comp_perm {ι S : Type*} [CommSemiring S] {f : MvPolynomial ι R}
    (hf : f.IsSymmetric) (g : R →+* S) (e : Equiv.Perm ι) (x : ι → S) :
    eval₂ g (x ∘ e) f = eval₂ g x f := by
  rw [← eval₂_rename, hf e]

/-- The coefficients of a symmetric polynomial are symmetric in any two variables `X = X a` and
`Y = X b`: the coefficient of `XⁱYʲ` equals that of `XʲYⁱ`. -/
theorem IsSymmetric.coeff_single_add_single {ι : Type*} {f : MvPolynomial ι R}
    (hs : f.IsSymmetric) (a b : ι) (i j : ℕ) :
    f.coeff (Finsupp.single a i + Finsupp.single b j) =
      f.coeff (Finsupp.single a j + Finsupp.single b i) := by
  classical
  have h := coeff_rename_mapDomain (Equiv.swap a b) (Equiv.injective _) f
    (Finsupp.single a j + Finsupp.single b i)
  rwa [hs (Equiv.swap a b), Finsupp.mapDomain_add, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single, Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm] at h

/-- The substitution `x_i ↦ x_iⁿ` of `MvPolynomial.expand n` sends a symmetric polynomial to a
symmetric polynomial, since it commutes with permuting the variables. -/
theorem IsSymmetric.expand {σ : Type*} {f : MvPolynomial σ R} (hf : f.IsSymmetric) (n : ℕ) :
    (expand n f).IsSymmetric :=
  fun e => by rw [rename_expand, hf e]

/-- **Symmetrizing without changing invariant values.** Suppose that the factorial of the number of
variables is invertible. Then for every polynomial `p` there is a symmetric polynomial that takes
the same value as `p` at every point where the value of `p` is unchanged by permuting the
coordinates. The proof takes the average of the permutations of `p`. -/
theorem exists_symmetricSubalgebra_eval_eq {σ : Type*} [Fintype σ] (p : MvPolynomial σ R)
    (hσ : IsUnit ((Fintype.card σ).factorial : R)) :
    ∃ f : symmetricSubalgebra σ R, ∀ t : σ → R,
      (∀ w : Equiv.Perm σ, eval (t ∘ w) p = eval t p) →
        eval t (f : MvPolynomial σ R) = eval t p := by
  classical
  obtain ⟨u, hu⟩ := hσ
  refine ⟨⟨C (↑u⁻¹ : R) * ∑ w : Equiv.Perm σ, rename w p, (mem_symmetricSubalgebra _).mpr
    fun e => ?_⟩, fun t ht => ?_⟩
  · simp only [map_mul, rename_C, map_sum, rename_rename, ← Equiv.Perm.coe_mul]
    congr 1
    exact (Equiv.sum_comp (Equiv.mulLeft e) fun w : Equiv.Perm σ => rename w p)
  · simp only [map_mul, eval_C, map_sum, eval_rename, ht, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, nsmul_eq_mul, ← hu, Units.inv_mul_cancel_left]

end MvPolynomial
