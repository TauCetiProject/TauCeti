/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.Algebra.MonoidAlgebra.Antipode
public import TauCeti.Combinatorics.Young.StandardTableau.Reading
public import TauCeti.RepresentationTheory.Symmetric.RowColumnSubgroup
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter

/-!
# Murphy's signed elements of the symmetric group algebra

Let `μ` be a partition of `n`, let `t^μ` be its row-reading tableau, and for a standard
`μ`-tableau `t` let `d(t)` be the permutation of the labels relabelling `t` to `t^μ`. Put
`y_μ = ∑_{w ∈ 𝔖_μ} sgn(w) w`, the signed sum over the row group of `t^μ`. Murphy's signed element
of a pair `s, t` of standard `μ`-tableaux is

`y_st = d(s)⁻¹ y_μ d(t) ∈ R[𝔖_n]`,

over any commutative ring `R`. The sign automorphism `w ↦ sgn(w) w` carries Murphy's element
`x_st = d(s)⁻¹ x_μ d(t)`, built from the unsigned row sum `x_μ`, to `sgn(d(s)) sgn(d(t)) y_st`.
The coefficients of `y_st` are read off the rows of `s` and `t`: the permutations occurring in
`y_st` are exactly those carrying each row of `t` onto the same row of `s`, each with its sign
twisted by `sgn(d(s)) sgn(d(t))`
(`TauCeti.signedMurphyElement_coeff_permCongrHom`). The antipode `w ↦ w⁻¹` interchanges `y_st` and
`y_ts` (`TauCeti.antipode_signedMurphyElement`).

The labels of a `μ`-tableau form `Fin μ.card`, where `μ` is viewed as a Young diagram; the
elements are transported to `R[𝔖_n]` along `YoungDiagram.card_ofPartition`.

These elements form a basis of `R[𝔖_n]`, as proved in
`TauCeti/RepresentationTheory/Symmetric/SignedMurphy/Basis.lean`. They describe the kernel of the
place action of `R[𝔖_n]` on `(R^d)^{⊗n}` (Härterich's lemma): the kernel is spanned by the elements
whose shape has first row longer than `d`, as proved in
`TauCeti/RepresentationTheory/Symmetric/TensorAction/Kernel.lean`.

## References

* G. E. Murphy, *On the representation theory of the symmetric groups and associated Hecke
  algebras*, J. Algebra 152 (1992), §4.
* S. Doty, *Schur–Weyl duality in positive characteristic*, Contemp. Math. 478 (2009), §§5–6.
* M. Härterich, *Murphy bases of generalized Temperley–Lieb algebras*, Arch. Math. 72 (1999),
  Lemma 3.
-/

public section

namespace TauCeti

open StandardYoungTableau YoungTableau

variable (R : Type*) [CommRing R] {n : ℕ}

open scoped Classical in
/-- **Murphy's signed element** `y_st = d(s)⁻¹ y_μ d(t)` of a pair of standard tableaux of shape
`μ`, where `y_μ` is the signed sum over the row group of the row-reading tableau `t^μ` and
`d(t)` relabels `t` to `t^μ`. It lies in the group algebra `R[𝔖_n]`, the labels of the tableaux
being identified with `Fin n` along `YoungDiagram.card_ofPartition`. -/
noncomputable def signedMurphyElement (μ : n.Partition)
    (s t : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  MonoidAlgebra.domCongr R R (finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom
    (MonoidAlgebra.single
        (relabelPerm s.toTableau (rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau)⁻¹ 1 *
      subgroupCharSum ((Units.coeHom R).comp (signLinearCharacter R _))
        (rowSubgroup (rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau) *
      MonoidAlgebra.single
        (relabelPerm t.toTableau (rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau) 1)

open scoped Classical in
/-- Unfolding `TauCeti.signedMurphyElement`: the transport to `R[𝔖_n]` of `d(s)⁻¹ y_μ d(t)`. -/
theorem signedMurphyElement_def (μ : n.Partition)
    (s t : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    signedMurphyElement R μ s t =
      MonoidAlgebra.domCongr R R (finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom
        (MonoidAlgebra.single
            (relabelPerm s.toTableau
              (rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau)⁻¹ 1 *
          subgroupCharSum ((Units.coeHom R).comp (signLinearCharacter R _))
            (rowSubgroup (rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau) *
          MonoidAlgebra.single
            (relabelPerm t.toTableau
              (rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau) 1) :=
  (rfl)

variable {R}

/-- **The coefficients of Murphy's signed element.** A permutation `σ` of the labels occurs in
`y_st` exactly when it carries each row of `t` onto the same row of `s`, and then with coefficient
`sgn(d(s)) sgn(d(t)) sgn(σ)`. The permutation is transported to `𝔖_n` along
`YoungDiagram.card_ofPartition`. -/
theorem signedMurphyElement_coeff_permCongrHom (μ : n.Partition)
    (s t : StandardYoungTableau (YoungDiagram.ofPartition μ))
    (σ : Equiv.Perm (Fin (YoungDiagram.ofPartition μ).card)) :
    (signedMurphyElement R μ s t).coeff
        ((finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom σ) =
      if ∀ k, rowIndex s.toTableau (σ k) = rowIndex t.toTableau k then
        (((Equiv.Perm.sign
            (relabelPerm s.toTableau (rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau) *
          Equiv.Perm.sign
            (relabelPerm t.toTableau (rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau) *
          Equiv.Perm.sign σ : ℤˣ) : ℤ) : R)
      else 0 := by
  classical
  rw [signedMurphyElement_def, MonoidAlgebra.coeff_domCongr, MulEquiv.symm_apply_apply,
    MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_single_mul_apply, inv_inv,
    subgroupCharSum_coeff, ← mul_assoc, relabelPerm_mul_mul_inv_relabelPerm_mem_rowSubgroup_iff,
    one_mul, mul_one]
  split_ifs
  · simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply,
      coe_signLinearCharacter_apply, map_mul, Equiv.Perm.sign_inv]
    push_cast
    ring
  · rfl

/-- **The antipode interchanges the two tableaux**: `S(y_st) = y_ts`, since inversion reverses
`d(s)⁻¹ y_μ d(t)` and fixes the signed row sum `y_μ`. -/
@[simp]
theorem antipode_signedMurphyElement (μ : n.Partition)
    (s t : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    HopfAlgebra.antipode R (signedMurphyElement R μ s t) = signedMurphyElement R μ t s := by
  classical
  rw [signedMurphyElement_def, signedMurphyElement_def, MonoidAlgebra.antipode_domCongr,
    HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_mul_antidistrib,
    MonoidAlgebra.antipode_single, MonoidAlgebra.antipode_single, inv_inv,
    antipode_subgroupCharSum _ _ fun _ _ => by
      simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply,
        coe_signLinearCharacter_apply, Equiv.Perm.sign_inv],
    ← mul_assoc]
  simp

end TauCeti
