/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
public import TauCeti.RingTheory.PowerSeries.Lagrange.Solution
import TauCeti.Combinatorics.Tree.Plane.Enumeration
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The solution of `f = X φ(f)` as a sum over plane trees and forests

Let `φ` be a power series over a commutative ring and `f = PowerSeries.lagrangeSolution φ` the
solution of `f = X φ(f)`. Give a plane tree or plane forest the weight `∏ v, [X^(deg v)] φ`, where
`v` runs over its vertices and `deg v` is the number of children of `v`. Then `f` is the
generating function of plane trees by their number of vertices, and `fᵏ` that of plane forests of
`k` trees. In terms of the words of numbers of children in depth-first order, the coefficient of
`Xⁿ` in `fᵏ` is a sum over the forest codes for `k` of length `n`. These expansions express
identities between coefficients of `f` and `φ`, such as Lagrange inversion, as weighted counts of
trees and words.

The equation `fᵏ⁺¹ = X φ(f) fᵏ` corresponds to removing the first letter `d` of a forest code
for `k + 1`, which leaves a forest code for `k + d`. Trees and forests are unlabelled, that is,
labelled by `Unit`.

## Main results

* `PowerSeries.coeff_pow_lagrangeSolution_eq_finsum_isForestCode`: the expansion of `[Xⁿ] fᵏ` over
  forest codes.
* `PowerSeries.coeff_pow_lagrangeSolution_eq_finsum`: the expansion of `[Xⁿ] fᵏ` over plane
  forests.
* `PowerSeries.coeff_lagrangeSolution_eq_finsum`: the expansion of `[Xⁿ] f` over plane trees.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999, §5.4,
  (5.58)–(5.62).
* I. M. Gessel, *Lagrange inversion*, J. Combin. Theory Ser. A 144 (2016), 212–249, §4.5,
  pp. 243–244, for the expansion over words.
* B. Braams, *lean-COMB* (<https://github.com/bjbraams/lean-COMB>, Apache 2.0), commit
  `8341dccc7961c058876b8a833a1184b43e45faef`, file `COMB/Catalan/PlaneTree.lean`, theorem
  `coeff_eq_sum_weight`: an earlier Lean formalization of the expansion over plane trees, the case
  `k = 1`. It shows that the generating function of weighted plane trees satisfies `f = X φ(f)`,
  through a generating function of weighted forests; the proof here is not adapted from it.
* C. Defant, *EnumerativeCombinatorics*
  (<https://github.com/AxiomMath/EnumerativeCombinatorics>, Apache 2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/Tree/PlaneSTreeGF.lean`, theorem `coeff_treeBivariateGF_pow_eq`: an
  earlier Lean formalization of the analogous expansion for the numbers of plane `S`-trees by
  vertices and leaves. It splits off the first tree of a forest; the proof here, which removes the
  first vertex, is not adapted from it.
-/

public section

open TauCeti

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- **The word expansion** (Gessel, §4.5): for `f = X φ(f)` and all `k` and `n`, the coefficient of
`Xⁿ` in `fᵏ` is the sum of `∏ i, [X^(wᵢ)] φ` over the forest codes `w` for `k` of length `n`. -/
theorem coeff_pow_lagrangeSolution_eq_finsum_isForestCode (φ : R⟦X⟧) (k n : ℕ) :
    coeff n (lagrangeSolution φ ^ k) =
      ∑ᶠ w ∈ {w : List ℕ | w.length = n ∧ w.IsForestCode k}, (w.map fun d ↦ coeff d φ).prod := by
  induction n generalizing k with
  | zero =>
    -- only the empty word has length `0`, and it codes the empty forest
    have hset : {w : List ℕ | w.length = 0 ∧ w.IsForestCode k} = {w | w = [] ∧ k = 0} := by
      ext w
      simp +contextual [List.length_eq_zero_iff]
    rw [hset]
    rcases eq_or_ne k 0 with rfl | hk <;> simp [*]
  | succ n ih =>
    cases k with
    | zero =>
      have hset : {w : List ℕ | w.length = n + 1 ∧ w.IsForestCode 0} = ∅ := by
        ext w
        cases w <;> simp
      rw [hset, finsum_mem_empty, pow_zero, coeff_one, ite_eq_right n.succ_ne_zero]
    | succ k =>
      have hf : lagrangeSolution φ ^ (k + 1) =
          X * (lagrangeSolution φ ^ k * φ.subst (lagrangeSolution φ)) := by
        rw [pow_succ, mul_left_comm, ← lagrangeSolution_eq]
      rw [hf, coeff_succ_X_mul,
        coeff_mul_subst_eq_sum_range _ _ (constantCoeff_lagrangeSolution φ),
        List.finsum_mem_isForestCode_succ]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [List.map_cons, List.prod_cons]
      rw [← pow_add, ih, smul_eq_mul,
        mul_finsum_mem' _ _ (List.finite_setOf_length_eq_and_isForestCode _ _)]

/-- **The plane-forest expansion** (Stanley, (5.62)): for `f = X φ(f)` and all `k` and `n`, the
coefficient of `Xⁿ` in `fᵏ` is the sum, over the plane forests of `k` trees with `n` vertices, of
the product over the vertices `v` of the coefficient of `X^(deg v)` in `φ`, where `deg v` is the
number of children of `v`. -/
theorem coeff_pow_lagrangeSolution_eq_finsum (φ : R⟦X⟧) (k n : ℕ) :
    coeff n (lagrangeSolution φ ^ k) =
      ∑ᶠ f ∈ {f : PlaneForest Unit | f.length = k ∧ f.size = n},
        (f.degrees.map fun d ↦ coeff d φ).prod := by
  rw [coeff_pow_lagrangeSolution_eq_finsum_isForestCode]
  exact (finsum_mem_eq_of_bijOn _ (PlaneForest.bijOn_degrees k n) fun _ _ ↦ rfl).symm

/-- **The plane-tree expansion** (Stanley, (5.58)–(5.61)): for `f = X φ(f)` and every `n`, the
coefficient of `Xⁿ` in `f` is the sum, over the plane trees with `n` vertices, of the product over
the vertices `v` of the coefficient of `X^(deg v)` in `φ`, where `deg v` is the number of children
of `v`. -/
theorem coeff_lagrangeSolution_eq_finsum (φ : R⟦X⟧) (n : ℕ) :
    coeff n (lagrangeSolution φ) =
      ∑ᶠ t ∈ {t : PlaneTree Unit | t.size = n}, (t.degrees.map fun d ↦ coeff d φ).prod := by
  rw [← pow_one (lagrangeSolution φ), coeff_pow_lagrangeSolution_eq_finsum]
  exact (finsum_mem_eq_of_bijOn _ (PlaneForest.bijOn_singleton n) fun t _ ↦ by
    rw [PlaneForest.degrees_singleton]).symm

end PowerSeries
