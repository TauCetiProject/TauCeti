/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import TauCeti.Algebra.Ring.QInteger
public import TauCeti.Combinatorics.Enumerative.PPartition.GeneratingFunction
public import TauCeti.Combinatorics.Young.StandardTableau.Descent
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.PrincipalSpecialization
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import TauCeti.Combinatorics.Young.CellPoset
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.PPartition
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# The major index of standard Young tableaux

For a Young diagram `μ` with `n` cells, this file computes the generating functions of the major and
comajor indices of the standard Young tableaux of shape `μ`: at every element `q` of every
commutative semiring,

`(∑_T q^(maj T)) · ∏_(u ∈ μ) [h(u)]_q = q^(n(μ)) · [n]_q!`,

and the same with `comaj T` in place of `maj T`. Here `h(u)` is the hook length of the cell `u` and
`n(μ) = ∑_((i, j) ∈ μ) i`. At `q = 1` this is the hook length formula.

The stable principal specialization `s_μ(1, q, q², …)` is the generating function, by the sum of the
entries, of the semistandard tableaux of shape `μ`, which are the P-partitions of the poset of cells
of `μ` for a suitable labelling
(`TauCeti.SymmetricFunction.stablePrincipalSpecialization_of_stableSchur_eq_pPartitionGenFun`). The
linear extensions of this poset are the standard tableaux, so Stanley's theorem on P-partitions
expresses `s_μ(1, q, q², …)` through the comajor indices of the standard tableaux, and the value of
`s_μ(1, q, q², …)` gives the formula for `comaj`. Since `s_μ` is symmetric, reversing the variables
shows that the dual poset has the same generating function of P-partitions, and Stanley's theorem
for the dual poset involves the major indices instead. So `maj` and `comaj` have the same
distribution on the standard tableaux of shape `μ`
(`YoungDiagram.sum_pow_majorIndex_eq_sum_pow_comajorIndex`).

## Main results

* `TauCeti.SymmetricFunction.stablePrincipalSpecialization_of_stableSchur_eq_pPartitionGenFun`:
  `s_μ(1, q, q², …)` is the generating function of the P-partitions of the cells of `μ`.
* `YoungDiagram.sum_pow_majorIndex_eq_sum_pow_comajorIndex`: the major and comajor indices are
  equidistributed on the standard Young tableaux of a given shape.
* `YoungDiagram.sum_pow_majorIndex_mul_prod_hookLength`,
  `YoungDiagram.sum_pow_comajorIndex_mul_prod_hookLength`: the major-index formula and its form for
  the comajor index.
* `YoungDiagram.sum_X_pow_majorIndex_eq_divByMonic`: the major-index formula as an exact quotient of
  polynomials.
* `TauCeti.SymmetricFunction.stablePrincipalSpecialization_of_stableSchur_mul_qPochhammer`:
  `s_μ(1, q, q², …) · (q; q)_n = ∑_T q^(maj T)`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §§7.19 and 7.21, Corollary 7.21.5.
* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, §5.2.
-/

public section

namespace TauCeti.SymmetricFunction

/-- **The stable principal specialization of a Schur function is a generating function of
P-partitions**: for a labelling `γ` of the cells of `μ` that increases from left to right along each
row and decreases from top to bottom down each column, `s_μ(1, q, q², …)` is the generating function
`∑_f q^|f|` of the `(P, γ)`-partitions `f : P → ℕ` of the poset `P` of cells of `μ`. -/
theorem stablePrincipalSpecialization_of_stableSchur_eq_pPartitionGenFun {R : Type*}
    [CommSemiring R] {μ : YoungDiagram} {L : Type*} [Preorder L] {γ : ↥μ.cells → L}
    (hrow : ∀ c d : ↥μ.cells, c.val.1 = d.val.1 → c.val.2 < d.val.2 → γ c < γ d)
    (hcol : ∀ c d : ↥μ.cells, c.val.2 = d.val.2 → c.val.1 < d.val.1 → γ d < γ c) :
    stablePrincipalSpecialization R (DirectSum.of _ μ.card (stableSchur R (shapePartition μ))) =
      pPartitionGenFun R γ := by
  ext k
  rw [coeff_stablePrincipalSpecialization _ k.lt_succ_self, specialization_of,
    coe_stableSymmetricProj_stableSchur, schurPoly_fin_shapePartition,
    diagramSchurPoly_eq_pPartitionEnumerator _ R hrow hcol,
    coeff_aeval_pow_pPartitionEnumerator _ k.lt_succ_self]

end TauCeti.SymmetricFunction

namespace YoungDiagram

open Finset TauCeti TauCeti.QCrys TauCeti.SymmetricFunction

variable (μ : YoungDiagram)

section PowerSeries

open PowerSeries

/- The `Fintype` instance is an implicit argument, so that rewriting takes it from the goal.
Stanley's theorem supplies the one built from a classical `DecidableEq` on an arbitrary poset `P`;
instance search at the cells of `μ` would instead use their own `DecidableEq`, and the rewrite
would fail. -/
/-- A sum over the linear extensions of the poset of cells of `μ` that only involves the descent
sets of their words of labels is a sum over the standard Young tableaux. -/
private theorem sum_descentSet_bottomUpLabel_comp {M : Type*} [AddCommMonoid M]
    {_ : Fintype {w : Fin μ.card ≃ ↥μ.cells // StrictMono w.symm}} (G : Finset ℕ → M) :
    ∑ w : {w : Fin μ.card ≃ ↥μ.cells // StrictMono w.symm},
        G (descentSet (bottomUpLabel ∘ w.val)) =
      ∑ T : StandardYoungTableau μ, G T.descents :=
  (Finset.sum_equiv StandardYoungTableau.linearExtensionEquiv (by simp) fun T _ => by simp).symm

/-- Stanley's theorem for the poset of cells of `μ`, with its linear extensions written as standard
Young tableaux. -/
private theorem sum_X_pow_comajorIndex :
    ∑ T : StandardYoungTableau μ, (X : ℤ⟦X⟧) ^ T.comajorIndex =
      pPartitionGenFun ℤ (bottomUpLabel (μ := μ)) * ∏ i ∈ range μ.card, (1 - X ^ (i + 1)) := by
  simp only [StandardYoungTableau.comajorIndex_eq_comaj]
  rw [pPartitionGenFun_mul_prod_one_sub_X_pow bottomUpLabel_injective (n := μ.card)
      (Fintype.card_coe μ.cells),
    sum_descentSet_bottomUpLabel_comp μ fun D => (X : ℤ⟦X⟧) ^ comaj D μ.card]

/-- Stanley's theorem for the dual of the poset of cells of `μ`, with the linear extensions of the
poset of cells written as standard Young tableaux. -/
private theorem sum_X_pow_majorIndex :
    ∑ T : StandardYoungTableau μ, (X : ℤ⟦X⟧) ^ T.majorIndex =
      pPartitionGenFun ℤ
          (OrderDual.toDual ∘ bottomUpLabel (μ := μ) ∘ OrderDual.ofDual : (↥μ.cells)ᵒᵈ → _) *
        ∏ i ∈ range μ.card, (1 - X ^ (i + 1)) := by
  simp only [StandardYoungTableau.majorIndex_eq_maj]
  rw [pPartitionGenFun_orderDual_mul_prod_one_sub_X_pow bottomUpLabel_injective (n := μ.card)
      (Fintype.card_coe μ.cells),
    sum_descentSet_bottomUpLabel_comp μ fun D => (X : ℤ⟦X⟧) ^ maj D]

/-- The comajor-index formula in `ℤ⟦q⟧`. -/
private theorem sum_X_pow_comajorIndex_mul_prod_hookLength :
    (∑ T : StandardYoungTableau μ, (X : ℤ⟦X⟧) ^ T.comajorIndex) *
        ∏ c ∈ μ.cells, qInteger X (μ.hookLength c) =
      X ^ (∑ c ∈ μ.cells, c.1) * qFactorial X μ.card := by
  have hq (k : ℕ) : 1 - (X : ℤ⟦X⟧) ^ k = qInteger X k * (1 - X) := by
    linear_combination qInteger_mul_sub_one (X : ℤ⟦X⟧) k
  have hps := stablePrincipalSpecialization_of_stableSchur_mul_prod (R := ℤ) μ
  rw [stablePrincipalSpecialization_of_stableSchur_eq_pPartitionGenFun
    (fun _ _ => bottomUpLabel_lt_of_row) fun _ _ _ => bottomUpLabel_lt_of_lt] at hps
  simp only [hq, prod_mul_distrib, prod_const] at hps
  have hX : (1 - X : ℤ⟦X⟧) ^ #μ.cells ≠ 0 := pow_ne_zero _ fun h => by
    simpa using congrArg constantCoeff h
  refine mul_right_cancel₀ hX ?_
  rw [sum_X_pow_comajorIndex, qFactorial_eq_prod_range_qInteger]
  simp only [hq, prod_mul_distrib, prod_const, card_range]
  linear_combination (∏ i ∈ range μ.card, qInteger X (i + 1)) * (1 - X) ^ μ.card * hps

end PowerSeries

/-- The inclusion of `ℕ[q]` in `ℤ⟦q⟧`. -/
private noncomputable def toIntPowerSeries : Polynomial ℕ →+* PowerSeries ℤ :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom (Nat.castRingHom ℤ))

private theorem toIntPowerSeries_X : toIntPowerSeries Polynomial.X = PowerSeries.X := by
  simp [toIntPowerSeries]

private theorem toIntPowerSeries_injective : Function.Injective toIntPowerSeries :=
  (Polynomial.coe_injective ℤ).comp (Polynomial.map_injective _ Nat.cast_injective)

variable {A : Type*} [CommSemiring A] (q : A)

/-- **The major and comajor indices are equidistributed** on the standard Young tableaux of shape
`μ`: `∑_T q^(maj T) = ∑_T q^(comaj T)` at every element `q` of every commutative semiring. -/
theorem sum_pow_majorIndex_eq_sum_pow_comajorIndex :
    ∑ T : StandardYoungTableau μ, q ^ T.majorIndex =
      ∑ T : StandardYoungTableau μ, q ^ T.comajorIndex := by
  -- the identity holds in `ℤ⟦q⟧`, hence in `ℕ[q]`, hence at every `q`
  have h : ∑ T : StandardYoungTableau μ, (Polynomial.X : Polynomial ℕ) ^ T.majorIndex =
      ∑ T : StandardYoungTableau μ, Polynomial.X ^ T.comajorIndex := by
    refine toIntPowerSeries_injective ?_
    simp only [map_sum, map_pow, toIntPowerSeries_X]
    rw [sum_X_pow_majorIndex, sum_X_pow_comajorIndex,
      pPartitionGenFun_orderDual_of_isSymmetric fun d => ?_]
    rw [← diagramSchurPoly_eq_pPartitionEnumerator d ℤ (fun _ _ => bottomUpLabel_lt_of_row)
      fun _ _ _ => bottomUpLabel_lt_of_lt]
    exact isSymmetric_diagramSchurPoly d ℤ μ
  simpa only [map_sum, map_pow, Polynomial.aeval_X] using congrArg (Polynomial.aeval q) h

/-- **The comajor-index formula** for the standard Young tableaux of shape `μ`, with `n` cells:
`(∑_T q^(comaj T)) · ∏_(u ∈ μ) [h(u)]_q = q^(n(μ)) · [n]_q!`, where `h(u)` is the hook length of the
cell `u` and `n(μ) = ∑_((i, j) ∈ μ) i`. It holds at every element `q` of every commutative
semiring. -/
theorem sum_pow_comajorIndex_mul_prod_hookLength :
    (∑ T : StandardYoungTableau μ, q ^ T.comajorIndex) *
        ∏ c ∈ μ.cells, qInteger q (μ.hookLength c) =
      q ^ (∑ c ∈ μ.cells, c.1) * qFactorial q μ.card := by
  -- the identity holds in `ℤ⟦q⟧`, hence in `ℕ[q]`, hence at every `q`
  have h : (∑ T : StandardYoungTableau μ, (Polynomial.X : Polynomial ℕ) ^ T.comajorIndex) *
        ∏ c ∈ μ.cells, qInteger Polynomial.X (μ.hookLength c) =
      Polynomial.X ^ (∑ c ∈ μ.cells, c.1) * qFactorial Polynomial.X μ.card := by
    refine toIntPowerSeries_injective ?_
    simpa only [map_mul, map_sum, map_prod, map_pow, map_qInteger, map_qFactorial,
      toIntPowerSeries_X] using sum_X_pow_comajorIndex_mul_prod_hookLength μ
  simpa only [map_mul, map_sum, map_prod, map_pow, map_qInteger, map_qFactorial,
    Polynomial.aeval_X] using congrArg (Polynomial.aeval q) h

/-- **The major-index formula** for the standard Young tableaux of shape `μ`, with `n` cells:
`(∑_T q^(maj T)) · ∏_(u ∈ μ) [h(u)]_q = q^(n(μ)) · [n]_q!`, where `h(u)` is the hook length of the
cell `u` and `n(μ) = ∑_((i, j) ∈ μ) i`. It holds at every element `q` of every commutative
semiring; at `q = 1` it is the hook length formula. -/
theorem sum_pow_majorIndex_mul_prod_hookLength :
    (∑ T : StandardYoungTableau μ, q ^ T.majorIndex) *
        ∏ c ∈ μ.cells, qInteger q (μ.hookLength c) =
      q ^ (∑ c ∈ μ.cells, c.1) * qFactorial q μ.card := by
  rw [sum_pow_majorIndex_eq_sum_pow_comajorIndex, sum_pow_comajorIndex_mul_prod_hookLength]

/-- **The major-index formula as a quotient of polynomials**: over every commutative ring, the
generating polynomial `∑_T X^(maj T)` of the major index over the standard Young tableaux of shape
`μ`, with `n` cells, is the quotient of `X^(n(μ)) [n]_X!` by the monic polynomial
`∏_(u ∈ μ) [h(u)]_X`. The division is exact, by
`YoungDiagram.sum_pow_majorIndex_mul_prod_hookLength`. -/
theorem sum_X_pow_majorIndex_eq_divByMonic {R : Type*} [CommRing R] :
    ∑ T : StandardYoungTableau μ, (Polynomial.X : Polynomial R) ^ T.majorIndex =
      (Polynomial.X ^ (∑ c ∈ μ.cells, c.1) * qFactorial Polynomial.X μ.card) /ₘ
        ∏ c ∈ μ.cells, qInteger Polynomial.X (μ.hookLength c) := by
  have hmonic : (∏ c ∈ μ.cells, qInteger (Polynomial.X : Polynomial R) (μ.hookLength c)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun c _ => by
      rw [qInteger_eq_sum]
      exact Polynomial.monic_geom_sum_X (μ.hookLength_pos c).ne'
  rw [← sum_pow_majorIndex_mul_prod_hookLength, mul_comm,
    Polynomial.mul_divByMonic_cancel_left _ hmonic]

end YoungDiagram

namespace TauCeti.SymmetricFunction

open Finset TauCeti.QCrys

/-- **The stable principal specialization of a Schur function through the major index**:
`s_μ(1, q, q², …) · (1 - q)(1 - q²) ⋯ (1 - qⁿ) = ∑_T q^(maj T)`, the sum over the standard Young
tableaux of shape `μ`, with `n` cells, over every commutative ring. -/
theorem stablePrincipalSpecialization_of_stableSchur_mul_qPochhammer {R : Type*} [CommRing R]
    (μ : YoungDiagram) :
    stablePrincipalSpecialization R (DirectSum.of _ μ.card (stableSchur R (shapePartition μ))) *
        qPochhammer PowerSeries.X PowerSeries.X μ.card =
      ∑ T : StandardYoungTableau μ, PowerSeries.X ^ T.majorIndex := by
  have hhook (k : ℕ) : 1 - (PowerSeries.X : PowerSeries R) ^ k =
      qInteger PowerSeries.X k * (1 - PowerSeries.X) := by
    linear_combination qInteger_mul_sub_one (PowerSeries.X : PowerSeries R) k
  -- the product of the `1 - q^(h(u))` is a unit, as the hook lengths are positive
  have hunit : IsUnit (∏ c ∈ μ.cells, (1 - (PowerSeries.X : PowerSeries R) ^ μ.hookLength c)) := by
    refine IsUnit.prod_iff.mpr fun c _ => PowerSeries.isUnit_iff_constantCoeff.mpr ?_
    simp [(μ.hookLength_pos c).ne']
  refine hunit.mul_right_cancel ?_
  have hps := stablePrincipalSpecialization_of_stableSchur_mul_prod (R := R) μ
  have hmaj := μ.sum_pow_majorIndex_mul_prod_hookLength (PowerSeries.X : PowerSeries R)
  rw [mul_right_comm, hps, ← one_sub_pow_mul_qFactorial]
  simp only [hhook, prod_mul_distrib, prod_const]
  linear_combination (-(1 - PowerSeries.X) ^ μ.card : PowerSeries R) * hmaj

end TauCeti.SymmetricFunction
