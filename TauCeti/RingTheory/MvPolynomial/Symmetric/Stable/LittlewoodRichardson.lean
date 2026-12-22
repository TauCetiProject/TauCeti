/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Algebra
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.LittlewoodRichardson

/-!
# The Littlewood–Richardson rule in the symmetric functions

In the ring `Λ_R` of symmetric functions over a commutative semiring, the product of the Schur
functions of two Young diagrams `λ` and `μ` is

`s_λ s_μ = ∑_ν c^ν_(λμ) s_ν`,

the sum running over the partitions `ν` of `|λ| + |μ|`, with the Littlewood–Richardson coefficient
`c^ν_(λμ) = Nat.card (TauCeti.LRTableau λ ν μ)`, the number of Littlewood–Richardson tableaux of
shape `ν/λ` and content `μ`. The identity descends from the rule in finitely many variables
(`TauCeti.diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau`), whose sum already runs
over all partitions of `|λ| + |μ|`, since a symmetric function is determined by its specializations
to the alphabets `Fin d`.

## Main results

* `TauCeti.SymmetricFunction.of_stableSchur_mul_of_stableSchur_eq_sum_natCard_lrTableau`: **the
  Littlewood–Richardson rule** `s_λ s_μ = ∑_ν c^ν_(λμ) s_ν` in `Λ_R`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 9, (9.2).
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Theorem A1.3.3.
-/

public section

namespace TauCeti.SymmetricFunction

open MvPolynomial DirectSum YoungDiagram

variable {R : Type*} [CommSemiring R]

/-- **The Littlewood–Richardson rule** in the symmetric functions: for Young diagrams `λ` and `μ`,
`s_λ s_μ = ∑_ν c^ν_(λμ) s_ν`, the sum running over the partitions `ν` of `|λ| + |μ|`, with the
Littlewood–Richardson coefficient `c^ν_(λμ) = Nat.card (LRTableau λ ν μ)`. -/
theorem of_stableSchur_mul_of_stableSchur_eq_sum_natCard_lrTableau (lam μ : YoungDiagram) :
    (of _ lam.card (stableSchur R (shapePartition lam)) *
        of _ μ.card (stableSchur R (shapePartition μ)) : SymmetricFunction R) =
      ∑ ν : (lam.card + μ.card).Partition,
        Nat.card (LRTableau lam (ofPartition ν) μ) •
          of _ (lam.card + μ.card) (stableSchur R ν) := by
  refine ext_specialization fun d => ?_
  simp only [map_mul, map_sum, map_nsmul, specialization_of, coe_stableSymmetricProj_stableSchur,
    schurPoly_eq_rename, ofPartition_shapePartition]
  rw [← map_mul, diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau, map_sum]
  simp only [map_nsmul]

end TauCeti.SymmetricFunction
