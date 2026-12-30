/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy.Basis
public import TauCeti.RepresentationTheory.Symmetric.SignedMurphy.Basic

/-!
# Murphy's signed basis of the symmetric group algebra

Over every commutative ring `R`, Murphy's signed elements `y_st = d(s)⁻¹ y_μ d(t)`
(`TauCeti.signedMurphyElement`), for `μ` running over the partitions of `n` and `s, t` over the
pairs of standard `μ`-tableaux, form a basis of the group algebra `R[𝔖_n]`.

They are the image of Murphy's basis of the type-`A` Hecke algebra at the parameter `q = -1`
(`TauCeti.TypeAHeckeAlgebra.murphyBasis`) under the identification of `H_n(-1)` with `R[𝔖_n]`,
`T_w ↦ w` (`TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv`). At `q = -1` the Young
`q`-symmetrizer `∑_{w ∈ 𝔖_μ} q^ℓ(w) T_w` becomes the signed row sum `y_μ = ∑_{w ∈ 𝔖_μ} sgn(w) w`,
since `(-1)^ℓ(w) = sgn(w)`. Murphy's Hecke element `m_st = T_(w_s) x_μ T_(w_t⁻¹)`, where `w_t`
carries the row-reading tableau to `t`, therefore becomes `w_s y_μ w_t⁻¹ = d(s)⁻¹ y_μ d(t)`, since
the permutation `d(t) = w_t⁻¹` relabels `t` to the row-reading tableau.

This basis is the one in which Härterich's lemma describes the kernel of the place action of
`R[𝔖_n]` on tensor space.

## Main definitions

* `TauCeti.signedMurphyBasis`: Murphy's signed basis of `R[𝔖_n]`.

## Main results

* `TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv_murphyFamily_neg_one`: the group-algebra image of
  Murphy's Hecke element at `q = -1` is the signed element `y_st`.
* `TauCeti.signedMurphyBasis_apply`: the basis vectors are the signed elements `y_st`.

## References

* G. E. Murphy, *The representations of Hecke algebras of type `A_n`*, J. Algebra 173 (1995),
  97–121.
* S. Doty, *Schur–Weyl duality in positive characteristic*, Contemp. Math. 478 (2009), §5.
-/

public section

namespace TauCeti

open StandardYoungTableau YoungTableau

variable (R : Type*) [CommRing R] {n : ℕ}

namespace TypeAHeckeAlgebra

/-- At `q = -1`, the identification of the Hecke algebra with the symmetric group algebra carries
Murphy's element `m_st` of a pair of standard tableaux to Murphy's signed element `y_st`. -/
theorem groupAlgebraEquiv_murphyFamily_neg_one (μ : n.Partition)
    (s t : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    groupAlgebraEquiv (permCoxeterSystem n) inv_neg_one.symm
        (murphyFamily (R := R) (-1) n ⟨μ, s, t⟩) =
      signedMurphyElement R μ s t := by
  -- The row Young conjugator of `u` is the inverse of the permutation `d(u)`.
  have hconj (u : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
      rowYoungConjugator u.toTableau =
        (relabelPerm u.toTableau (rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau)⁻¹ := by
    rw [relabelPerm_inv, relabelPerm_rowSuperstandard]
  -- Transport the comparison to the labels of the diagram, then compare the three factors there.
  rw [murphyFamily_apply, groupAlgebraEquiv_cast, signedMurphyElement_def]
  congr 1
  simp only [murphyElement_def, map_mul, groupAlgebraEquiv_Tw, toRowStandard_toTableau, hconj,
    inv_inv, YoungDiagram.groupAlgebraEquiv_youngRowSymmetrizer_neg_one_shapePartition]

end TypeAHeckeAlgebra

/-- **Murphy's signed basis** of the symmetric group algebra `R[𝔖_n]`: the signed elements
`y_st = d(s)⁻¹ y_μ d(t)`, for `μ` a partition of `n` and `s, t` standard `μ`-tableaux. -/
noncomputable def signedMurphyBasis (n : ℕ) :
    Module.Basis (Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ) ×
      StandardYoungTableau (YoungDiagram.ofPartition μ)) R
      (MonoidAlgebra R (Equiv.Perm (Fin n))) :=
  (TypeAHeckeAlgebra.murphyBasis (R := R) (-1) n).map
    (TypeAHeckeAlgebra.groupAlgebraEquiv (permCoxeterSystem n) inv_neg_one.symm).toLinearEquiv

/-- The vectors of Murphy's signed basis are Murphy's signed elements. -/
@[simp]
theorem signedMurphyBasis_apply (n : ℕ) (x : Σ μ : n.Partition,
      StandardYoungTableau (YoungDiagram.ofPartition μ) ×
        StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    signedMurphyBasis R n x = signedMurphyElement R x.1 x.2.1 x.2.2 := by
  obtain ⟨μ, s, t⟩ := x
  rw [signedMurphyBasis, Module.Basis.map_apply, TypeAHeckeAlgebra.coe_murphyBasis,
    AlgEquiv.toLinearEquiv_apply, TypeAHeckeAlgebra.groupAlgebraEquiv_murphyFamily_neg_one]

end TauCeti
