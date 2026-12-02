/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.RingTheory.MvPolynomial.Block.TensorDual

/-!
# Independent products of polynomials in separate variable blocks

Taking products of independent families in disjoint blocks preserves linear independence.
Tensoring coordinate functionals on the individual families separates the products.
-/

public section

namespace MvPolynomial

open Classical in
/-- Products obtained by choosing one polynomial from each linearly independent family
are linearly independent when the factors use disjoint blocks of variables. -/
theorem linearIndependent_prod_rename {K S σ : Type*} [Field K] [Fintype S]
    {ι : S → Type*} (P : ∀ s, ι s → MvPolynomial σ K)
    (hP : ∀ s, LinearIndependent K (P s)) :
    LinearIndependent K (fun j : ∀ s, ι s ↦ ∏ s, rename (fun a ↦ (s, a)) (P s (j s))) := by
  rw [linearIndependent_iff']
  intro t c hc i hi
  let l (s : S) : Module.Dual K (MvPolynomial σ K) := (Finsupp.lapply (i s)).comp
    (Finsupp.linearCombination K (P s)).leftInverse
  have hl (s : S) (j : ι s) : l s (P s j) = if j = i s then 1 else 0 := by
    have hker := linearIndependent_iff_ker.mp (hP s)
    simpa only [Finsupp.linearCombination_single, one_smul, l, LinearMap.comp_apply,
      Finsupp.lapply_apply, Finsupp.single_apply] using
        congrArg (fun f : ι s →₀ K ↦ f (i s))
          (LinearMap.leftInverse_apply_of_inj hker (Finsupp.single j 1))
  have heval (j : ∀ s, ι s) :
      blockTensorDual l (∏ s, rename (fun a ↦ (s, a)) (P s (j s))) =
        if j = i then 1 else 0 := by
    rw [blockTensorDual_prod_rename]
    simp only [hl, Finset.prod_boole, Finset.mem_univ, true_implies, funext_iff]
  have h := congrArg (blockTensorDual l) hc
  simpa only [map_sum, map_smul, map_zero, heval, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', hi, ite_true] using h

end MvPolynomial
