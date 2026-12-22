/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.Content.Basic
public import TauCeti.RepresentationTheory.KLR.Polynomial.Centralizer.Basic

/-!
# The commutant on fixed-content polynomial families

On the polynomial module indexed by `TauCeti.KLR.Seq ν`, the commutant of sequence
projections, dots and coloured crossing components consists exactly of multiplication by
`TauCeti.KLR.contentPolynomialInvariants ν k`. This is the operator calculation for the
centre of the fixed-content quiver Hecke algebra, without assuming faithfulness of its
polynomial representation. The colour set may be infinite and the coefficient ring may
have zero divisors.

The projection and dot calculation reuses
`LinearMap.commute_mulLeft_single_one_and_const_X_iff`. The crossing calculation reuses
`TauCeti.KLR.Parameters.polynomialCrossing_mul_family_iff`, so cancellation of crossing
factors and the equal-colour Demazure case need not be reproved.
The commutant theorems specialize the shared indexed calculation in
`TauCeti/RepresentationTheory/KLR/Polynomial/Centralizer/Basic.lean` using the subtype
inclusion of fixed-content sequences. Both index types use the same crossing components.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
-/

public section

noncomputable section

namespace TauCeti.KLR

open _root_.MvPolynomial BraidGroup

variable {I k : Type*} {ν : I →₀ ℕ}

variable [CommRing k]

variable [LinearOrder I] {A : SymmetrizableDatum I} (P : Parameters A k)

namespace Parameters

/-- The endomorphisms commuting with the projections, dots and adjacent crossing components
on fixed-content polynomial families are multiplication by invariant families. The multiplying
family is uniquely the value at one. -/
theorem commute_mulLeft_single_one_and_const_X_and_polynomialCrossingComponent_content_iff
    (T : Module.End k (Seq ν → MvPolynomial (Fin ν.degree) k)) :
    ((∀ i, Commute T (LinearMap.mulLeft k
        (Pi.single i (1 : MvPolynomial (Fin ν.degree) k)))) ∧
      (∀ a, Commute T (LinearMap.mulLeft k
        (fun _ : Seq ν => (X a : MvPolynomial (Fin ν.degree) k)))) ∧
      ∀ r i, Commute T
        (polynomialCrossingComponent P.crossingFactor (strand_ne_strandSucc r)
          i (Seq.swap (strand r) (strandSucc r) i) (i (strand r)) (i (strandSucc r)))) ↔
    T = LinearMap.mulLeft k (T 1) ∧ T 1 ∈ contentPolynomialInvariants ν k := by
  apply P.commute_mulLeft_single_one_and_const_X_and_polynomialCrossingComponent_iff
    (fun i : Seq ν => (i : Fin ν.degree → I)) Subtype.val_injective
    (fun r => Seq.swap (strand r) (strandSucc r))
    (fun r i => funext (Seq.swap_apply _ _ i)) (contentPolynomialInvariants ν k)
  intro f
  simpa only [transposition_eq_swap, ← Seq.swap_def] using
    (mem_contentPolynomialInvariants_iff_adjacent (f := f))

/-- The centralizer of fixed-content sequence projections, uniform dots and adjacent coloured
crossing components is the algebra of multiplication by invariant polynomial families. -/
theorem centralizer_mulLeft_single_one_union_const_X_union_polynomialCrossingComponent_content :
    Subalgebra.centralizer k
      (Set.range (fun i : Seq ν => LinearMap.mulLeft k
          (Pi.single i (1 : MvPolynomial (Fin ν.degree) k))) ∪
        Set.range (fun a : Fin ν.degree => LinearMap.mulLeft k
          (fun _ : Seq ν => (X a : MvPolynomial (Fin ν.degree) k))) ∪
        Set.range (fun ri : Fin (ν.degree - 1) × Seq ν =>
          polynomialCrossingComponent P.crossingFactor (strand_ne_strandSucc ri.1)
            ri.2 (Seq.swap (strand ri.1) (strandSucc ri.1) ri.2)
              (ri.2 (strand ri.1)) (ri.2 (strandSucc ri.1)))) =
      (contentPolynomialInvariants ν k).map
        (Algebra.lsmul k k (Seq ν → MvPolynomial (Fin ν.degree) k)) := by
  apply P.centralizer_mulLeft_single_one_union_const_X_union_polynomialCrossingComponent
    (fun i : Seq ν => (i : Fin ν.degree → I)) Subtype.val_injective
    (fun r => Seq.swap (strand r) (strandSucc r))
    (fun r i => funext (Seq.swap_apply _ _ i)) (contentPolynomialInvariants ν k)
  intro f
  simpa only [transposition_eq_swap, ← Seq.swap_def] using
    (mem_contentPolynomialInvariants_iff_adjacent (f := f))

end Parameters

end TauCeti.KLR
