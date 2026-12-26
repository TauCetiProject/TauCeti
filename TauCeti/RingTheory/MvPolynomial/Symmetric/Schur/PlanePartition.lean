/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QInteger
public import TauCeti.Combinatorics.Young.PlanePartition.Box
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HookContent

/-!
# The generating function of plane partitions in a box and MacMahon's formula

The plane partitions in the `a × b × c` box correspond to the semistandard tableaux of the
rectangular shape `YoungDiagram.rect a b` in the alphabet `{0, …, a + c - 1}`
(`TauCeti.BoundedSSYT.boxPlanePartitionEquiv`), and the entries of the tableau of `π` add up to
`|π| + ∑_((i, j) ∈ rect a b) i`. The Schur polynomial of the rectangle evaluated at
`xᵢ = qⁱ` is the generating function of these tableaux by the sum of their entries
(`TauCeti.aeval_pow_diagramSchurPoly`), so it is `q ^ (∑_((i, j)) i)` times the generating function
`∑_π q ^ |π|` of the plane partitions by size.

The hook-content formula (`TauCeti.aeval_pow_diagramSchurPoly_mul_prod_qInteger_hookLength`)
computes the same principal specialization in terms of the hook lengths and contents of the
rectangle. The cell `(i, j)` of `rect a b` has hook length `(a - 1 - i) + (b - 1 - j) + 1` and
contributes `[a + c + j - i]_q` on the content side. The half turn `i ↦ a - 1 - i`,
`j ↦ b - 1 - j` turns the hook-length side into a product of `[i + j + 1]_q`
(`YoungDiagram.prod_hookLength_rect`), and the row reflection `i ↦ a - 1 - i` alone turns the
content side into a product of `[i + j + c + 1]_q` (`YoungDiagram.prod_cells_rect_apply_add_sub`).
Cancelling the power of `q` common to both descriptions, which is possible in the polynomial
semiring `ℕ[q]` where `qᵏ` is a regular element, gives **MacMahon's box formula**

`(∑_π q ^ |π|) · ∏_(i < a) ∏_(j < b) [i + j + 1]_q = ∏_(i < a) ∏_(j < b) [i + j + c + 1]_q`,

and evaluating at `q` transports it to every commutative semiring. At `q = 1` it counts the plane
partitions in the box: for `a = b = c = 2` there are `(3 · 4 · 4 · 5) / (1 · 2 · 2 · 3) = 20`.

## Main results

* `TauCeti.aeval_pow_diagramSchurPoly_rect`: for every element `q` of a commutative `R`-algebra,
  `s_(rect a b)(1, q, …, q^(a+c-1)) = q ^ (∑_((i, j) ∈ rect a b) i) · ∑_π q ^ |π|`, the sum over
  the plane partitions in the `a × b × c` box.
* `TauCeti.sum_boxPlanePartition_mul_prod`: MacMahon's box formula, with the denominators cleared,
  at every element `q` of every commutative semiring.
* `TauCeti.card_boxPlanePartition_mul_prod`: its value at `q = 1`, the number of plane partitions in
  the box times `∏_(i < a) ∏_(j < b) (i + j + 1)` is `∏_(i < a) ∏_(j < b) (i + j + c + 1)`.
* `TauCeti.PlanePartition.boxPoly_mul_prod`, `TauCeti.PlanePartition.card_isInBox_mul_prod`: the
  same two formulas for the `TauCeti.PlanePartition`s with at most `a` rows, at most `b` columns and
  no part larger than `c`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5, Examples.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Sections 7.20 and 7.21.
-/

public section

open Finset MvPolynomial

namespace TauCeti

open QCrys

/-- **The principal specialization of the Schur polynomial of a rectangle is, up to a power of
`q`, the generating function of plane partitions in a box.** At `xᵢ = qⁱ`, the Schur polynomial
of the rectangle `YoungDiagram.rect a b` in `a + c` variables is
`q ^ (∑_((i, j) ∈ rect a b) i)` times `∑_π q ^ |π|`, the sum over the plane partitions `π` in the
`a × b × c` box of `q` to the power of their size. -/
theorem aeval_pow_diagramSchurPoly_rect {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (a b c : ℕ) (q : A) :
    aeval (fun i : Fin (a + c) => q ^ (i : ℕ)) (diagramSchurPoly (a + c) R (YoungDiagram.rect a b))
      = q ^ (∑ x ∈ (YoungDiagram.rect a b).cells, x.1) *
          ∑ π : BoxPlanePartition a b c, q ^ ∑ p, (π.val p : ℕ) := by
  rw [aeval_pow_diagramSchurPoly, ← (BoundedSSYT.boxPlanePartitionEquiv a b c).sum_comp, mul_sum]
  exact sum_congr rfl fun π _ => by
    rw [BoundedSSYT.sum_boxPlanePartitionEquiv_entry, pow_add, mul_comm]

/-- **MacMahon's box formula in `ℕ[q]`**, at the variable `q = X`; the general statement
`TauCeti.sum_boxPlanePartition_mul_prod` is its image under evaluation. -/
private theorem sum_X_pow_boxPlanePartition_mul_prod (a b c : ℕ) :
    (∑ π : BoxPlanePartition a b c, (Polynomial.X : Polynomial ℕ) ^ ∑ p, (π.val p : ℕ)) *
        ∏ i ∈ range a, ∏ j ∈ range b, qInteger Polynomial.X (i + j + 1) =
      ∏ i ∈ range a, ∏ j ∈ range b, qInteger (Polynomial.X : Polynomial ℕ) (i + j + c + 1) := by
  have h := aeval_pow_diagramSchurPoly_mul_prod_qInteger_hookLength (R := ℕ) (a + c)
    (YoungDiagram.rect a b) (Polynomial.X : Polynomial ℕ)
  rw [aeval_pow_diagramSchurPoly_rect, YoungDiagram.prod_hookLength_rect,
    YoungDiagram.prod_cells_rect_apply_add_sub, mul_assoc] at h
  -- both sides carry the factor `X ^ (∑_((i, j) ∈ rect a b) i)`, a regular element of `ℕ[X]`
  exact (Polynomial.isRegular_X_pow _).left h

/-- **MacMahon's box formula.** The generating function `∑_π q ^ |π|` of the plane partitions `π`
in the `a × b × c` box by their size `|π| = ∑_p π p` satisfies
`(∑_π q ^ |π|) · ∏_(i < a) ∏_(j < b) [i + j + 1]_q = ∏_(i < a) ∏_(j < b) [i + j + c + 1]_q`,
where `[m]_q = 1 + q + ⋯ + q ^ (m - 1)` is the `q`-integer. This is MacMahon's product
`∏_(i < a) ∏_(j < b) [i + j + c + 1]_q / [i + j + 1]_q` with the denominators cleared, and it
holds at every element `q` of every commutative semiring. -/
theorem sum_boxPlanePartition_mul_prod {A : Type*} [CommSemiring A] (a b c : ℕ) (q : A) :
    (∑ π : BoxPlanePartition a b c, q ^ ∑ p, (π.val p : ℕ)) *
        ∏ i ∈ range a, ∏ j ∈ range b, qInteger q (i + j + 1) =
      ∏ i ∈ range a, ∏ j ∈ range b, qInteger q (i + j + c + 1) := by
  simpa only [map_mul, map_sum, map_prod, map_pow, map_qInteger, Polynomial.aeval_X] using
    congrArg (Polynomial.aeval q) (sum_X_pow_boxPlanePartition_mul_prod a b c)

/-- **The number of plane partitions in a box**, MacMahon's box formula at `q = 1`: the number of
plane partitions in the `a × b × c` box, times `∏_(i < a) ∏_(j < b) (i + j + 1)`, is
`∏_(i < a) ∏_(j < b) (i + j + c + 1)`. -/
theorem card_boxPlanePartition_mul_prod (a b c : ℕ) :
    Fintype.card (BoxPlanePartition a b c) * ∏ i ∈ range a, ∏ j ∈ range b, (i + j + 1) =
      ∏ i ∈ range a, ∏ j ∈ range b, (i + j + c + 1) := by
  simpa using sum_boxPlanePartition_mul_prod a b c (1 : ℕ)

namespace PlanePartition

/-- **MacMahon's box formula for plane partitions.** The generating polynomial by size of the plane
partitions with at most `a` rows, at most `b` columns and no part larger than `c` satisfies
`(∑_π X ^ |π|) · ∏_(i < a) ∏_(j < b) [i + j + 1]_X = ∏_(i < a) ∏_(j < b) [i + j + c + 1]_X`,
where `[m]_X = 1 + X + ⋯ + X ^ (m - 1)` is the `q`-integer at `q = X`. -/
theorem boxPoly_mul_prod (R : Type*) [CommSemiring R] (a b c : ℕ) :
    boxPoly R a b c * ∏ i ∈ range a, ∏ j ∈ range b, qInteger Polynomial.X (i + j + 1) =
      ∏ i ∈ range a, ∏ j ∈ range b, qInteger Polynomial.X (i + j + c + 1) := by
  rw [boxPoly_eq_sum_boxPlanePartition, sum_boxPlanePartition_mul_prod]

/-- **The number of plane partitions in a box**: the number of plane partitions with at most `a`
rows, at most `b` columns and no part larger than `c`, times `∏_(i < a) ∏_(j < b) (i + j + 1)`, is
`∏_(i < a) ∏_(j < b) (i + j + c + 1)`. -/
theorem card_isInBox_mul_prod (a b c : ℕ) :
    Nat.card {π : PlanePartition // π.IsInBox a b c} *
        ∏ i ∈ range a, ∏ j ∈ range b, (i + j + 1) =
      ∏ i ∈ range a, ∏ j ∈ range b, (i + j + c + 1) := by
  rw [Nat.card_congr (boxEquiv a b c), Nat.card_eq_fintype_card, card_boxPlanePartition_mul_prod]

/-! The `2 × 2 × 2` box contains twenty plane partitions. -/

example : Nat.card {π : PlanePartition // π.IsInBox 2 2 2} = 20 := by
  have h := card_isInBox_mul_prod 2 2 2
  simp only [prod_range_succ, prod_range_zero] at h
  omega

end PlanePartition

end TauCeti
