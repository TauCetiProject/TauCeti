/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Rect.PlanePartition
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

/-!
# The generating function of plane partitions in a box

The plane partitions in the `a × b × c` box correspond to the semistandard tableaux of the
rectangular shape `YoungDiagram.rect a b` in the alphabet `{0, …, a + c - 1}`
(`TauCeti.BoundedSSYT.planePartitionEquiv`), and the entries of the tableau of `π` add up to
`|π| + ∑_((i, j) ∈ rect a b) i`. The Schur polynomial of the rectangle evaluated at
`xᵢ = qⁱ` is the generating function of these tableaux by the sum of their entries
(`TauCeti.aeval_pow_diagramSchurPoly`), so it is `q ^ (∑_((i, j)) i)` times the generating function
`∑_π q ^ |π|` of the plane partitions by size. Together with the hook-content formula for the
principal specialization of `s_(rect a b)` this gives MacMahon's box formula.

## Main results

* `TauCeti.aeval_pow_diagramSchurPoly_rect`: for every element `q` of a commutative `R`-algebra,
  `s_(rect a b)(1, q, …, q^(a+c-1)) = q ^ (∑_((i, j) ∈ rect a b) i) · ∑_π q ^ |π|`, the sum over
  the plane partitions in the `a × b × c` box.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5, Examples.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Sections 7.20 and 7.21.
-/

public section

open Finset MvPolynomial

namespace TauCeti

/-- **The principal specialization of the Schur polynomial of a rectangle is, up to a power of
`q`, the generating function of plane partitions in a box.** At `xᵢ = qⁱ`, the Schur polynomial
of the rectangle `YoungDiagram.rect a b` in `a + c` variables is
`q ^ (∑_((i, j) ∈ rect a b) i)` times `∑_π q ^ |π|`, the sum over the plane partitions `π` in the
`a × b × c` box of `q` to the power of their size. -/
theorem aeval_pow_diagramSchurPoly_rect {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (a b c : ℕ) (q : A) :
    aeval (fun i : Fin (a + c) => q ^ (i : ℕ)) (diagramSchurPoly (a + c) R (YoungDiagram.rect a b))
      = q ^ (∑ x ∈ (YoungDiagram.rect a b).cells, x.1) *
          ∑ π : PlanePartition a b c, q ^ ∑ p, (π.val p : ℕ) := by
  rw [aeval_pow_diagramSchurPoly, ← (BoundedSSYT.planePartitionEquiv a b c).sum_comp, mul_sum]
  exact sum_congr rfl fun π _ => by
    rw [BoundedSSYT.sum_planePartitionEquiv_entry, pow_add, mul_comm]

end TauCeti
