/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.ReverseTableau
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Schur polynomials as generating functions of reverse semistandard tableaux

The Schur polynomial `s_μ` in the variables `x₀, …, x_(N-1)` is defined as the generating function
of the semistandard tableaux of shape `μ` in the alphabet `{0, …, N - 1}`. It is also the
generating function of the reverse semistandard tableaux of shape `μ` in that alphabet, those whose
entries decrease weakly along the rows and strictly down the columns: the complementation
`e ↦ N - 1 - e` of the entries exchanges the two kinds of tableaux and reverses the variables, and
a Schur polynomial is symmetric. At `xᵢ = qⁱ` this counts reverse semistandard tableaux by the sum
of their entries.

## Main results

* `TauCeti.diagramSchurPoly_eq_sum_boundedReverseSSYT`: `s_μ` is the sum over the reverse
  semistandard tableaux `T` of shape `μ` of the monomials `∏_(c ∈ μ) x_(T c)`.
* `TauCeti.aeval_pow_diagramSchurPoly_eq_sum_boundedReverseSSYT`: its principal specialization
  `s_μ(1, q, …, q^(N-1))` is `∑_T q ^ |T|`, where `|T|` is the sum of the entries of `T`
  (`TauCeti.ReverseSSYT.size`).

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Proposition 7.10.4 and the note after
  Theorem 7.21.2, p. 375.
* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5.
* C. Defant (AxiomProver), AxiomMath/EnumerativeCombinatorics, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache 2.0). The proof here, complementation together
  with the symmetry of the Schur polynomial, is the route of `reverseKostka_eq_skewKostka` of
  `EnumerativeCombinatorics/SymmetricFunction/Schur/Kostka.lean`, which compares the numbers of
  tableaux of a fixed type through `reverseEquiv` and `skewKostka_revComp` of `ReverseKostka.lean`
  in the same directory; `coeff_principalSpecializationFin_schurFun` of
  `EnumerativeCombinatorics/PlanePartition/HookContent.lean` is the principal specialization,
  stated coefficientwise for the Schur function in infinitely many variables.
-/

public section

open MvPolynomial

namespace TauCeti

variable (N : ℕ) (R : Type*) [CommSemiring R] (μ : YoungDiagram)

/-- **A Schur polynomial is the generating function of the reverse semistandard tableaux of its
shape**: `s_μ` in the variables `x₀, …, x_(N-1)` is the sum, over the reverse semistandard tableaux
`T` of shape `μ` in the alphabet `{0, …, N - 1}`, of the product over the cells `c` of `μ` of the
variables `x_(T c)`. -/
theorem diagramSchurPoly_eq_sum_boundedReverseSSYT :
    diagramSchurPoly N R μ = ∑ T : BoundedReverseSSYT N μ, ∏ c : μ.cells,
      X ⟨T.val c.val.1 c.val.2, T.entry_lt ((YoungDiagram.mem_cells _).mp c.property)⟩ := by
  rw [← rename_diagramSchurPoly μ Fin.revPerm, diagramSchurPoly_eq_sum, map_sum,
    ← (BoundedReverseSSYT.complEquiv N μ).sum_comp]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [BoundedSSYT.monomial_weight_eq_prod_X, map_prod]
  refine Finset.prod_congr rfl fun ⟨⟨i, j⟩, hc⟩ _ => ?_
  have hc := (YoungDiagram.mem_cells _).mp hc
  have := T.entry_lt hc
  rw [rename_X]
  refine congrArg X (Fin.ext ?_)
  simp only [Fin.revPerm_apply, Fin.val_rev, BoundedReverseSSYT.complEquiv_apply_entry T hc]
  omega

variable {N R μ}

/-- **The principal specialization of a Schur polynomial** is the generating function of reverse
semistandard tableaux by size: at `xᵢ = qⁱ`, the Schur polynomial `s_μ` in `N` variables is the
sum of `q ^ |T|` over the reverse semistandard tableaux `T` of shape `μ` in the alphabet
`{0, …, N - 1}`. `TauCeti.aeval_pow_diagramSchurPoly` is the same statement for semistandard
tableaux. -/
theorem aeval_pow_diagramSchurPoly_eq_sum_boundedReverseSSYT {A : Type*} [CommSemiring A]
    [Algebra R A] (q : A) :
    aeval (fun i : Fin N => q ^ (i : ℕ)) (diagramSchurPoly N R μ) =
      ∑ T : BoundedReverseSSYT N μ, q ^ T.val.size := by
  simp only [diagramSchurPoly_eq_sum_boundedReverseSSYT, map_sum, map_prod, aeval_X,
    ReverseSSYT.size_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.sum_congr rfl fun T _ =>
    Finset.prod_coe_sort μ.cells fun c => q ^ T.val c.1 c.2

end TauCeti
