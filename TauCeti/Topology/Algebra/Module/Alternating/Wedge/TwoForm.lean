/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Wedge products with a two-form

For real two-forms `ω` and `β`, the four-form `ω ∧ β` (the real wedge
`ContinuousAlternatingMap.pairedWedge` along multiplication) takes on `(a, b, c, d)` the value

`ω(a, b) β(c, d) - ω(a, c) β(b, d) + ω(a, d) β(b, c)`
`  + ω(b, c) β(a, d) - ω(b, d) β(a, c) + ω(c, d) β(a, b)`,

one term for each of the six ways to choose two of the four vectors for `ω`, leaving the other
two for `β`, with both pairs kept in their original order
(`ContinuousAlternatingMap.pairedWedge_mul_apply_two_two`). The determinant normalization of the
wedge divides the sum over the `24` permutations by `2! 2! = 4`, which is the number of
permutations producing each such choice. The same formula holds for vector-valued two-forms wedged
along a bilinear map (`ContinuousAlternatingMap.pairedWedge_apply_two_two`), and the wedge of a
two-form `ω` with a one-form `α` has the three-term formula
`ω(a, b) α(c) - ω(a, c) α(b) + ω(b, c) α(a)`
(`ContinuousAlternatingMap.pairedWedge_apply_two_one`).

Taking `β = ω` shows that the square `ω²` is twice the Pfaffian expression
`ω(a, b) ω(c, d) - ω(a, c) ω(b, d) + ω(a, d) ω(b, c)`
(`ContinuousAlternatingMap.wedgePow_two_apply`). Since two-forms commute under the wedge, the
square of a sum of two-forms expands by the binomial formula `(ω + β)² = ω² + 2 ω ∧ β + β²`
(`ContinuousAlternatingMap.wedgePow_two_add`). With `ContinuousAlternatingMap.wedgePow_smul` these
identities decide whether a linear combination of two-forms on a four-dimensional space is
nondegenerate, through the volume criterion `ContinuousAlternatingMap.wedgePow_ne_zero_iff`.

## Main results

* `ContinuousAlternatingMap.pairedWedge_apply_two_two`: the six-term formula for the wedge of two
  vector-valued two-forms along a bilinear map.
* `ContinuousAlternatingMap.pairedWedge_apply_two_one`: the three-term formula for the wedge of a
  vector-valued two-form and one-form along a bilinear map.
* `ContinuousAlternatingMap.pairedWedge_mul_apply_two_two`: the six-term formula for `ω ∧ β`.
* `ContinuousAlternatingMap.wedgePow_two_eq`: the square of a two-form is its wedge with itself.
* `ContinuousAlternatingMap.wedgePow_two_apply`: the Pfaffian formula for `ω²`.
* `ContinuousAlternatingMap.wedgePow_two_add`: `(ω + β)² = ω² + 2 ω ∧ β + β²`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 14 (the wedge product in the determinant normalization).
-/

public section

namespace ContinuousAlternatingMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

section VectorValued

variable {F₁ F₂ F₃ : Type*} [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂]
  [AddCommGroup F₃] [Module ℝ F₃] [TopologicalSpace F₃]
  [IsTopologicalAddGroup F₃] [ContinuousConstSMul ℝ F₃]

/-- Evaluating a two-form on the first two entries of a permuted four-tuple. -/
private theorem apply_comp_castAdd (ω : E [⋀^Fin 2]→L[ℝ] F₁) (g : Fin 4 → E)
    (σ : Equiv.Perm (Fin 4)) :
    ω (fun i ↦ g (σ (Fin.castAdd 2 i))) = ω ![g (σ 0), g (σ 1)] := by
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Evaluating a two-form on the last two entries of a permuted four-tuple. -/
private theorem apply_comp_natAdd (ω : E [⋀^Fin 2]→L[ℝ] F₁) (g : Fin 4 → E)
    (σ : Equiv.Perm (Fin 4)) :
    ω (fun i ↦ g (σ (Fin.natAdd 2 i))) = ω ![g (σ 2), g (σ 3)] := by
  congr 1
  ext i
  fin_cases i <;> rfl

/-- **The wedge of two vector-valued two-forms on four vectors**: the wedge of `ω` and `β` along a
bilinear map `μ` takes on `(a, b, c, d)` the sum, over the six ways to choose two of the four
vectors for `ω` and leave the other two for `β`, both pairs kept in their original order, of the
signed values of `μ`. -/
theorem pairedWedge_apply_two_two (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y)) (ω : E [⋀^Fin 2]→L[ℝ] F₁)
    (β : E [⋀^Fin 2]→L[ℝ] F₂) (a b c d : E) :
    pairedWedge μ hμ ω β ![a, b, c, d] =
      μ (ω ![a, b]) (β ![c, d]) - μ (ω ![a, c]) (β ![b, d]) + μ (ω ![a, d]) (β ![b, c]) +
        μ (ω ![b, c]) (β ![a, d]) - μ (ω ![b, d]) (β ![a, c]) + μ (ω ![c, d]) (β ![a, b]) := by
  -- Values of the permutations of `Fin 4` produced by `Finset.univ_perm_fin_succ` at `2` and `3`.
  have h₂ {n : ℕ} (e : Equiv.Perm (Fin (n + 2))) (p : Fin (n + 3)) :
      Equiv.Perm.decomposeFin.symm (p, e) 2 = Equiv.swap 0 p (e 1).succ := by
    rw [← Fin.succ_one_eq_two, Equiv.Perm.decomposeFin_symm_apply_succ]
  have h₃ {n : ℕ} (e : Equiv.Perm (Fin (n + 3))) (p : Fin (n + 4)) :
      Equiv.Perm.decomposeFin.symm (p, e) 3 = Equiv.swap 0 p (e 2).succ :=
    Equiv.Perm.decomposeFin_symm_apply_succ e p 2
  -- Expand the sum over the `24` permutations of `Fin 4` and evaluate each of them.
  rw [pairedWedge_apply]
  simp only [apply_comp_castAdd, apply_comp_natAdd]
  simp only [Finset.univ_perm_fin_succ, Finset.sum_map, ← Finset.univ_product_univ,
    Finset.sum_product, Fin.sum_univ_succ, Equiv.toEmbedding_apply,
    Equiv.Perm.decomposeFin.symm_sign, Fintype.sum_unique]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_one, h₂,
    h₃, Equiv.swap_apply_def, Fin.isValue]
  simp only [Nat.factorial_two, Nat.cast_ofNat, mul_inv_rev, ↓reduceIte, Nat.reduceAdd,
    Nat.succ_eq_add_one, Fin.default_eq_zero, Fin.isValue, Equiv.Perm.default_eq,
    Equiv.Perm.sign_one, mul_one, Matrix.cons_val_zero, Fin.succ_zero_eq_one, one_ne_zero,
    Matrix.cons_val_one, Fin.succ_one_eq_two, Fin.reduceEq, Matrix.cons_val, Fin.reduceSucc,
    one_smul, mul_neg, Units.neg_smul, neg_neg]
  -- Each of the six terms appears four times, with the two arguments of `ω` or `β` reversed.
  simp only [apply_vecCons_swap ω b a, apply_vecCons_swap ω c a, apply_vecCons_swap ω d a,
    apply_vecCons_swap ω c b, apply_vecCons_swap ω d b, apply_vecCons_swap ω d c,
    apply_vecCons_swap β b a, apply_vecCons_swap β c a, apply_vecCons_swap β d a,
    apply_vecCons_swap β c b, apply_vecCons_swap β d b, apply_vecCons_swap β d c,
    map_neg, _root_.neg_apply]
  module

/-- **The wedge of a two-form and a one-form, evaluated.** For a bilinear map `μ`,
`(ω ∧ α)(a, b, c) = μ(ω(a, b), α(c)) - μ(ω(a, c), α(b)) + μ(ω(b, c), α(a))`. -/
theorem pairedWedge_apply_two_one (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y)) (ω : E [⋀^Fin 2]→L[ℝ] F₁)
    (α : E [⋀^Fin 1]→L[ℝ] F₂) (a b c : E) :
    pairedWedge μ hμ ω α ![a, b, c] =
      μ (ω ![a, b]) (α ![c]) - μ (ω ![a, c]) (α ![b]) + μ (ω ![b, c]) (α ![a]) := by
  have hω (σ : Equiv.Perm (Fin 3)) : ω (fun i ↦ ![a, b, c] (σ (Fin.castAdd 1 i))) =
      ω ![![a, b, c] (σ 0), ![a, b, c] (σ 1)] := by
    congr 1
    ext i
    fin_cases i <;> rfl
  have hα (σ : Equiv.Perm (Fin 3)) : α (fun i ↦ ![a, b, c] (σ (Fin.natAdd 2 i))) =
      α ![![a, b, c] (σ 2)] := by
    congr 1
    ext i
    fin_cases i
    rfl
  -- The value at `2` of the permutations of `Fin 3` produced by `Finset.univ_perm_fin_succ`.
  have h₂ (e : Equiv.Perm (Fin 2)) (p : Fin 3) :
      Equiv.Perm.decomposeFin.symm (p, e) 2 = Equiv.swap 0 p (e 1).succ := by
    rw [← Fin.succ_one_eq_two, Equiv.Perm.decomposeFin_symm_apply_succ]
  rw [pairedWedge_apply]
  simp only [hω, hα]
  simp only [Finset.univ_perm_fin_succ, Finset.sum_map, ← Finset.univ_product_univ,
    Finset.sum_product, Fin.sum_univ_succ, Equiv.toEmbedding_apply,
    Equiv.Perm.decomposeFin.symm_sign, Fintype.sum_unique]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_one, h₂,
    Equiv.swap_apply_def, Fin.isValue]
  simp only [Nat.factorial_two, Nat.factorial_one, Nat.cast_one, Nat.cast_ofNat, ↓reduceIte,
    Nat.reduceAdd, Nat.succ_eq_add_one, Fin.default_eq_zero, Fin.isValue,
    Equiv.Perm.default_eq, Equiv.Perm.sign_one, mul_one, Matrix.cons_val_zero,
    Fin.succ_zero_eq_one, one_ne_zero, Matrix.cons_val_one, Fin.succ_one_eq_two, Fin.reduceEq,
    Matrix.cons_val, one_smul, mul_neg, Units.neg_smul, neg_neg]
  -- Each of the three terms appears twice, with the two arguments of `ω` reversed.
  simp only [apply_vecCons_swap ω b a, apply_vecCons_swap ω c a, apply_vecCons_swap ω c b,
    map_neg, _root_.neg_apply]
  module

end VectorValued

/-- **The wedge of two two-forms on four vectors**: `ω ∧ β` takes on `(a, b, c, d)` the sum,
over the six ways to choose two of the four vectors for `ω` and leave the other two for `β`, both
pairs kept in their original order, of the signed products of the two values. -/
theorem pairedWedge_mul_apply_two_two (ω β : E [⋀^Fin 2]→L[ℝ] ℝ) (a b c d : E) :
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ω β
        ![a, b, c, d] =
      ω ![a, b] * β ![c, d] - ω ![a, c] * β ![b, d] + ω ![a, d] * β ![b, c] +
        ω ![b, c] * β ![a, d] - ω ![b, d] * β ![a, c] + ω ![c, d] * β ![a, b] :=
  pairedWedge_apply_two_two _ _ ω β a b c d

/-- The square of a two-form is its wedge with itself. -/
theorem wedgePow_two_eq (ω : E [⋀^Fin 2]→L[ℝ] ℝ) :
    wedgePow ω 2 =
      pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ω ω := by
  rw [wedgePow_succ]
  congr 1
  ext v
  simp only [wedgePow_one_apply, Fin.cast_refl, Function.comp_id]

/-- **The Pfaffian formula**: the square of a two-form `ω` takes on `(a, b, c, d)` twice the
value `ω(a, b) ω(c, d) - ω(a, c) ω(b, d) + ω(a, d) ω(b, c)`. -/
theorem wedgePow_two_apply (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (a b c d : E) :
    wedgePow ω 2 ![a, b, c, d] =
      2 * (ω ![a, b] * ω ![c, d] - ω ![a, c] * ω ![b, d] + ω ![a, d] * ω ![b, c]) := by
  rw [wedgePow_two_eq, pairedWedge_mul_apply_two_two]
  ring

/-- **The binomial formula for two-forms**: `(ω + β)² = ω² + 2 ω ∧ β + β²`. The cross terms
`ω ∧ β` and `β ∧ ω` agree because two-forms have even degree. -/
theorem wedgePow_two_add (ω β : E [⋀^Fin 2]→L[ℝ] ℝ) :
    wedgePow (ω + β) 2 = wedgePow ω 2 +
      (2 : ℝ) • pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        ω β + wedgePow β 2 := by
  ext v
  rw [show v = ![v 0, v 1, v 2, v 3] from (FinVec.etaExpand_eq v).symm]
  simp only [add_apply, smul_apply, smul_eq_mul, wedgePow_two_apply,
    pairedWedge_mul_apply_two_two]
  ring

end ContinuousAlternatingMap
