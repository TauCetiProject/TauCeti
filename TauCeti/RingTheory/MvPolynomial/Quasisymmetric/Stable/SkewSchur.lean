/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Algebra
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Fundamental
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Schur
import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.SkewSchur

/-!
# Gessel's expansion of the skew Schur functions

For Young diagrams `μ` and `λ`, the skew Schur function `s_(λ/μ)`, viewed as a quasisymmetric
function, is the sum of the fundamental quasisymmetric functions `F_(comp T)` over the standard
tableaux `T` of the skew shape `λ/μ`:

`ι(s_(λ/μ)) = ∑_T F_(comp T)`.

Here `comp T` is the composition of `n = |λ| - |μ|` whose descent positions are the descents of
`T` (`TauCeti.SkewStandardYoungTableau.descents`), the labels `i` such that `i + 1` lies in a row
strictly below `i`, and `F_α` sits in degree `n`. Both sides vanish unless `μ ≤ λ`: the skew Schur
function by `TauCeti.SymmetricFunction.skewSchur_eq_zero_of_not_le`, and the sum because there are
no standard tableaux of shape `λ/μ`. Read in the fundamental basis, the coordinate of
`ι(s_(λ/μ))` at `F_α`, for a composition `α` of `n`, is the number of standard tableaux of shape
`λ/μ` with descent composition `α`.

The identity is checked in every finite alphabet: the specialization of `s_(λ/μ)` is the skew Schur
polynomial (`TauCeti.SymmetricFunction.specialization_skewSchur`), whose expansion in the
fundamental quasisymmetric polynomials is Gessel's expansion in finitely many variables
(`TauCeti.skewSchurPoly_eq_sum_fundamentalQuasisymmetric`). For an empty inner diagram this is the
expansion of a Schur function,
`TauCeti.SymmetricFunction.toQuasisymmetricFunction_of_stableSchur_shapePartition`, whose proof
this file follows.

## Main results

* `TauCeti.SymmetricFunction.toQuasisymmetricFunction_skewSchur`: Gessel's expansion of a skew
  Schur function in the ring of quasisymmetric functions.
* `TauCeti.SymmetricFunction.fundamentalBasis_repr_toQuasisymmetricFunction_skewSchur`: the
  fundamental coordinates of `ι(s_(λ/μ))` count the standard tableaux of shape `λ/μ` by descent
  composition.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19, Theorem 7.19.7.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, §5.2.
-/

public section

namespace TauCeti.SymmetricFunction

open Finset

variable {R : Type*} [CommRing R]

/-- **Gessel's expansion of a skew Schur function**: for Young diagrams `μ` and `λ`, the image
`ι(s_(λ/μ))` of the skew Schur function `s_(λ/μ)` is the sum, over the standard tableaux `T` of
shape `λ/μ`, of the fundamental quasisymmetric function `F_α` of degree `|λ| - |μ|` for the
composition `α` of `|λ| - |μ|` whose descent positions are the descents of `T`. -/
theorem toQuasisymmetricFunction_skewSchur (inner outer : YoungDiagram) :
    toQuasisymmetricFunction R (skewSchur R inner outer) =
      ∑ T : SkewStandardYoungTableau inner outer, DirectSum.of _ (outer.card - inner.card)
        (stableFundamentalQuasisymmetric R
          (Composition.ofDescentSet (outer.card - inner.card) T.descents)) :=
  QuasisymmetricFunction.ext_specialization fun d => by
    simp [skewSchurPoly_eq_sum_fundamentalQuasisymmetric]

open Classical in
/-- **The fundamental coordinates of a skew Schur function**: for Young diagrams `μ` and `λ` and a
composition `α` of `|λ| - |μ|`, the coordinate of `ι(s_(λ/μ))` at `F_α` in the fundamental basis is
the number of standard tableaux of shape `λ/μ` whose descent composition is `α`. -/
theorem fundamentalBasis_repr_toQuasisymmetricFunction_skewSchur (inner outer : YoungDiagram)
    (α : Composition (outer.card - inner.card)) :
    (QuasisymmetricFunction.fundamentalBasis R).repr
        (toQuasisymmetricFunction R (skewSchur R inner outer)) ⟨outer.card - inner.card, α⟩ =
      #{T : SkewStandardYoungTableau inner outer |
        Composition.ofDescentSet (outer.card - inner.card) T.descents = α} := by
  simp [toQuasisymmetricFunction_skewSchur, ← stableFundamentalQuasisymmetricBasis_apply,
    Finsupp.single_apply, Finset.sum_boole, eq_comm (a := α)]

end TauCeti.SymmetricFunction
