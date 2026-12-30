/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Algebra
import TauCeti.LinearAlgebra.Basis.NonnegRepr.Map
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.LittlewoodRichardson
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.HallInner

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
* `TauCeti.SymmetricFunction.schurBasis_repr_of_stableSchur_mul_of_stableSchur`: the rule in
  coordinates, the coefficient of `s_ν` in `s_λ s_μ` being `c^ν_(λμ)` for every Young diagram `ν`.
* `TauCeti.SymmetricFunction.schurBasis_repr_mul_nonneg`: over an ordered commutative ring, the
  product of two symmetric functions with nonnegative Schur coordinates has nonnegative Schur
  coordinates.
* `TauCeti.natCard_lrTableau_comm`: the symmetry `c^ν_(λμ) = c^ν_(μλ)` of the
  Littlewood–Richardson coefficients.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 9, (9.2).
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Theorem A1.3.3.
* `schurBasis_repr_mul_nonneg` corresponds to `mul_mem_schurNatSpan` in
  `EnumerativeCombinatorics/SymmetricFunction/SchurPositive.lean` of the Lean formalization
  AxiomMath/EnumerativeCombinatorics by Colin Defant, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0).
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

/-- **Products of Schur-positive symmetric functions are Schur-positive**: if `x` and `y` have
nonnegative coordinates in the Schur basis of `Λ_R`, for `R` an ordered commutative ring, then so
has `x * y`, the Littlewood–Richardson coefficients being natural numbers. -/
theorem schurBasis_repr_mul_nonneg {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {x y : SymmetricFunction R} (hx : ∀ μ, 0 ≤ (schurBasis R).repr x μ)
    (hy : ∀ μ, 0 ≤ (schurBasis R).repr y μ) (μ : Σ n : ℕ, n.Partition) :
    0 ≤ (schurBasis R).repr (x * y) μ := by
  refine (schurBasis R).repr_mul_nonneg (fun α β κ => ?_) hx hy μ
  rw [schurBasis_apply, schurBasis_apply, ← of_stableSchur_shapePartition_ofPartition α.2,
    ← of_stableSchur_shapePartition_ofPartition β.2,
    of_stableSchur_mul_of_stableSchur_eq_sum_natCard_lrTableau, map_sum, _root_.sum_apply]
  refine Finset.sum_nonneg fun ν _ => ?_
  rw [map_nsmul, _root_.smul_apply, ← schurBasis_apply ⟨_, ν⟩]
  exact nsmul_nonneg ((schurBasis R).repr_self_nonneg _ κ) _

/-- **The Littlewood–Richardson rule in coordinates**: over a commutative ring, the coordinate of
`s_λ s_μ` at `s_ν` in the Schur basis of `Λ_R` is the Littlewood–Richardson coefficient
`c^ν_(λμ) = Nat.card (LRTableau λ ν μ)`, for all Young diagrams `λ`, `μ` and `ν`. If
`|ν| ≠ |λ| + |μ|`, both sides vanish. -/
theorem schurBasis_repr_of_stableSchur_mul_of_stableSchur {R : Type*} [CommRing R]
    (lam μ ν : YoungDiagram) :
    (schurBasis R).repr (of _ lam.card (stableSchur R (shapePartition lam)) *
        of _ μ.card (stableSchur R (shapePartition μ))) ⟨ν.card, shapePartition ν⟩ =
      Nat.card (LRTableau lam ν μ) := by
  rw [schurBasis_repr_apply, ← hallInner_of_stableSchur_right, hallInner_comm,
    of_stableSchur_mul_of_stableSchur_eq_sum_natCard_lrTableau]
  by_cases hcard : ν.card = lam.card + μ.card
  · simp only [← Nat.cast_smul_eq_nsmul R]
    rw [← of_stableSchur_toPartition ν hcard, hallInner_of_stableSchur_sum_smul,
      ite_eq_left (Finset.mem_univ _), ofPartition_toPartition]
  · have := isEmpty_lrTableau_of_card_ne hcard
    simp only [map_sum, map_nsmul, hallInner_of_of_of_ne hcard, smul_zero, Finset.sum_const_zero,
      Nat.card_of_isEmpty, Nat.cast_zero]

end TauCeti.SymmetricFunction

namespace TauCeti

/-- **Symmetry of the Littlewood–Richardson coefficients**: `c^ν_(λμ) = c^ν_(μλ)`, that is, there
are as many Littlewood–Richardson tableaux of shape `ν/λ` and content `μ` as of shape `ν/μ` and
content `λ`. -/
theorem natCard_lrTableau_comm (lam μ ν : YoungDiagram) :
    Nat.card (LRTableau lam ν μ) = Nat.card (LRTableau μ ν lam) := by
  rw [← Nat.cast_inj (R := ℤ),
    ← SymmetricFunction.schurBasis_repr_of_stableSchur_mul_of_stableSchur, mul_comm,
    SymmetricFunction.schurBasis_repr_of_stableSchur_mul_of_stableSchur]

end TauCeti
