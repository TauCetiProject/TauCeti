/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.StandardTableau.Descent
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Algebra
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Fundamental
import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.SkewSchur
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Gessel's expansion of the Schur functions

For a Young diagram `μ` with `n` cells, the Schur function `s_μ`, viewed as a quasisymmetric
function, is the sum of the fundamental quasisymmetric functions `F_(comp T)` over the standard
Young tableaux `T` of shape `μ`:

`ι(s_μ) = ∑_T F_(comp T)`.

Here `comp T` is the composition of `n` whose descent positions are the descents of `T`, the
labels `i` such that `i + 1` lies in a row strictly below `i`
(`TauCeti.StandardYoungTableau.descents`). Both sides are compatible families of polynomials, so
the identity is Gessel's expansion of the Schur polynomials in every finite alphabet
(`TauCeti.diagramSchurPoly_eq_sum_fundamentalQuasisymmetric`). Read in the fundamental basis, the
coordinate of `ι(s_μ)` at `F_α` is the number of standard Young tableaux of shape `μ` with descent
composition `α`.

## Main results

* `TauCeti.stableSymmetricToQuasisymmetric_stableSchur_shapePartition`: Gessel's expansion in the
  quasisymmetric functions of degree `|μ|`.
* `TauCeti.SymmetricFunction.toQuasisymmetricFunction_of_stableSchur_shapePartition`: Gessel's
  expansion in the ring of quasisymmetric functions.
* `TauCeti.SymmetricFunction.toQuasisymmetricFunction_of_stableSchur`: the same expansion for the
  Schur function of a partition of `n`.
* `SymmetricFunction.fundamentalBasis_repr_toQuasisymmetricFunction_of_stableSchur_shapePartition`:
  the fundamental coordinates of `ι(s_μ)` count the standard Young tableaux by descent composition.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19, Theorem 7.19.7.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, §5.2.
-/

public section

namespace TauCeti

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- **Gessel's expansion of a Schur function**: for a Young diagram `μ`, the Schur function `s_μ`,
as a quasisymmetric function of degree `|μ|`, is the sum, over the standard Young tableaux `T` of
shape `μ`, of the fundamental quasisymmetric function `F_α` of the composition `α` of `|μ|` whose
descent positions are the descents of `T`. -/
theorem stableSymmetricToQuasisymmetric_stableSchur_shapePartition (μ : YoungDiagram) :
    stableSymmetricToQuasisymmetric R μ.card (stableSchur R (shapePartition μ)) =
      ∑ T : StandardYoungTableau μ,
        stableFundamentalQuasisymmetric R (Composition.ofDescentSet μ.card T.descents) :=
  stableQuasisymmetricSubmodule_ext fun d => by
    simp [schurPoly_fin_shapePartition, diagramSchurPoly_eq_sum_fundamentalQuasisymmetric]

namespace SymmetricFunction

/-- **Gessel's expansion in the quasisymmetric functions**: for a Young diagram `μ`, the image
`ι(s_μ)` of the Schur function `s_μ` is the sum, over the standard Young tableaux `T` of shape
`μ`, of the fundamental quasisymmetric function `F_α` of the composition `α` of `|μ|` whose
descent positions are the descents of `T`. -/
theorem toQuasisymmetricFunction_of_stableSchur_shapePartition (μ : YoungDiagram) :
    toQuasisymmetricFunction R (DirectSum.of _ μ.card (stableSchur R (shapePartition μ))) =
      ∑ T : StandardYoungTableau μ, DirectSum.of _ μ.card
        (stableFundamentalQuasisymmetric R (Composition.ofDescentSet μ.card T.descents)) := by
  rw [toQuasisymmetricFunction_of, stableSymmetricToQuasisymmetric_stableSchur_shapePartition,
    map_sum]

/-- **Gessel's expansion of the Schur function of a partition**: for a partition `μ` of `n`, the
image `ι(s_μ)` is the sum, over the standard Young tableaux `T` of shape `μ`, of the fundamental
quasisymmetric function of the descent composition of `T`. -/
theorem toQuasisymmetricFunction_of_stableSchur {n : ℕ} (μ : n.Partition) :
    toQuasisymmetricFunction R (DirectSum.of _ n (stableSchur R μ)) =
      ∑ T : StandardYoungTableau (YoungDiagram.ofPartition μ), DirectSum.of _ n
        (stableFundamentalQuasisymmetric R (Composition.ofDescentSet n T.descents)) := by
  have h := toQuasisymmetricFunction_of_stableSchur_shapePartition (R := R)
    (YoungDiagram.ofPartition μ)
  rw [of_stableSchur_shapePartition_ofPartition] at h
  rw [h]
  refine Finset.sum_congr rfl fun T _ => DirectSum.of_eq_of_gradedMonoid_eq ?_
  refine Sigma.ext (YoungDiagram.card_ofPartition μ) ?_
  rw [YoungDiagram.card_ofPartition]

end SymmetricFunction

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

open Finset

namespace SymmetricFunction

open Classical in
/-- **The fundamental coordinates of a Schur function**: for a Young diagram `μ` and a composition
`α` of `|μ|`, the coordinate of `ι(s_μ)` at `F_α` in the fundamental basis is the number of
standard Young tableaux of shape `μ` whose descent composition is `α`. -/
theorem fundamentalBasis_repr_toQuasisymmetricFunction_of_stableSchur_shapePartition
    (μ : YoungDiagram) (α : Composition μ.card) :
    (QuasisymmetricFunction.fundamentalBasis R).repr
        (toQuasisymmetricFunction R (DirectSum.of _ μ.card (stableSchur R (shapePartition μ))))
        ⟨μ.card, α⟩ =
      #{T : StandardYoungTableau μ | Composition.ofDescentSet μ.card T.descents = α} := by
  simp [stableSymmetricToQuasisymmetric_stableSchur_shapePartition,
    ← stableFundamentalQuasisymmetricBasis_apply, Finsupp.single_apply, Finset.sum_boole,
    eq_comm (a := α)]

end SymmetricFunction

end CommRing

end TauCeti
