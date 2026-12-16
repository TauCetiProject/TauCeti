/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.PointStabilizer
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.Basic
import TauCeti.RepresentationTheory.OfMulAction.Trace

/-!
# The Young permutation module of the shape `(n+1, 1)`

A tabloid of shape `TauCeti.Nat.Partition.singletonSecondRow n` is determined by the label in
its second row. Indeed, `TauCeti.youngSubgroup_singletonSecondRow` identifies the Young subgroup
with the stabilizer of `Fin.last (n+1)`, and `TauCeti.quotientStabilizerEquiv` identifies its
cosets equivariantly with `Fin (n+2)`. Thus over any commutative ring `R`, the Young permutation
module `M^{(n+1,1)}` is the natural permutation module `R[Fin (n+2)]`.

The standard representation is the kernel of the coefficient sum. Over a field, the trivial
quotient contributes `1` to the character in every characteristic. By contrast, the constant
vectors complement the kernel exactly when `n+2` is a unit in `R`
(`TauCeti.isCompl_invariantLine_augmentationSubrepresentation_iff`). For instance, on three
points the constant vectors lie in the kernel over `ZMod 3`, whereas over `ZMod 4` the
decomposition holds since `3` is a unit.

## Main definitions

* `TauCeti.singletonSecondRowTabloidEquiv`: the tabloids of `(n+1, 1)` are the labels, the coset
  of `g` naming `g` applied to the last label.
* `TauCeti.permutationModuleSingletonSecondRowIso`: the induced isomorphism from `M^{(n+1,1)}`
  to `R[Fin (n+2)]`.
* `TauCeti.permutationModuleSingletonSecondRowEquivProd`: when `n+2` is a unit, the equivariant
  splitting of `M^{(n+1,1)}` into the trivial and standard representations.

## Main results

* `TauCeti.finrank_permutationModule_singletonSecondRow`: over a nontrivial ring the rank is `n+2`.
* `TauCeti.char_permutationModule_singletonSecondRow`: the character counts fixed points in `R`.
* `TauCeti.char_permutationModule_singletonSecondRow_eq_one_add_char_standardRepresentation`:
  over any field the character is `1` plus the character of the standard representation.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Chapter 4, where
  `M^{(n-1,1)}` is the permutation module on the `n` labels.
* [W. Fulton, *Young Tableaux*][fulton1997], Section 7.2.
-/

public section

namespace TauCeti

/-! ### The permutation module of the shape `(n+1, 1)` -/

/-- **The tabloids of the shape `(n+1, 1)` are the points.**  The Young subgroup of `(n+1, 1)` is
the stabilizer of the last label, so the coset of `g` names the point `g` sends that label to. -/
noncomputable def singletonSecondRowTabloidEquiv (n : ℕ) :
    (Equiv.Perm (Fin (n + 2)) ⧸ youngSubgroup (Nat.Partition.singletonSecondRow n)) ≃
      Fin (n + 2) :=
  (Subgroup.quotientEquivOfEq (youngSubgroup_singletonSecondRow n)).trans
    (quotientStabilizerEquiv (Equiv.Perm (Fin (n + 2))) (Fin.last (n + 1)))

/-- The tabloid named by `g` is the point `g` sends the last label to. -/
@[simp]
theorem singletonSecondRowTabloidEquiv_mk (n : ℕ) (g : Equiv.Perm (Fin (n + 2))) :
    singletonSecondRowTabloidEquiv n
        (g : Equiv.Perm (Fin (n + 2)) ⧸ youngSubgroup (Nat.Partition.singletonSecondRow n)) =
      g (Fin.last (n + 1)) := by
  rw [singletonSecondRowTabloidEquiv, Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk,
    quotientStabilizerEquiv_mk, Equiv.Perm.smul_def]

/-- The identification of the `(n+1, 1)`-tabloids with the points is equivariant. -/
@[simp]
theorem singletonSecondRowTabloidEquiv_smul (n : ℕ) (σ : Equiv.Perm (Fin (n + 2)))
    (q : Equiv.Perm (Fin (n + 2)) ⧸ youngSubgroup (Nat.Partition.singletonSecondRow n)) :
    singletonSecondRowTabloidEquiv n (σ • q) = σ • singletonSecondRowTabloidEquiv n q := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, singletonSecondRowTabloidEquiv_mk,
      singletonSecondRowTabloidEquiv_mk, Equiv.Perm.smul_def, Equiv.Perm.mul_apply]

section CommRing

variable {R : Type*} [CommRing R]

/-- **The Young permutation module of `(n+1, 1)` is the natural permutation module.** The
symmetric group permutes the standard basis of `R[Fin (n+2)]` as it permutes the tabloids. -/
noncomputable def permutationModuleSingletonSecondRowIso (n : ℕ) :
    permutationModule (R := R) (Nat.Partition.singletonSecondRow n) ≅
      Rep.ofMulAction R (Equiv.Perm (Fin (n + 2))) (Fin (n + 2)) :=
  ofMulActionIsoCongr R (singletonSecondRowTabloidEquiv n) (singletonSecondRowTabloidEquiv_smul n)

/-- The isomorphism sends the tabloid named by `g` to the point `g` moves the last label to. -/
@[simp]
theorem permutationModuleSingletonSecondRowIso_hom_hom_single (n : ℕ)
    (g : Equiv.Perm (Fin (n + 2))) (r : R) :
    (permutationModuleSingletonSecondRowIso (R := R) n).hom.hom
        (MonoidAlgebra.single
          (g : Equiv.Perm (Fin (n + 2)) ⧸ youngSubgroup (Nat.Partition.singletonSecondRow n)) r) =
      MonoidAlgebra.single (g (Fin.last (n + 1))) r := by
  rw [permutationModuleSingletonSecondRowIso, ofMulActionIsoCongr_hom_hom_single,
    singletonSecondRowTabloidEquiv_mk]

/-- The inverse isomorphism sends a point back to the tabloid naming it. -/
@[simp]
theorem permutationModuleSingletonSecondRowIso_inv_hom_single (n : ℕ) (x : Fin (n + 2)) (r : R) :
    (permutationModuleSingletonSecondRowIso (R := R) n).inv.hom (MonoidAlgebra.single x r) =
      MonoidAlgebra.single ((singletonSecondRowTabloidEquiv n).symm x) r := by
  rw [permutationModuleSingletonSecondRowIso, ofMulActionIsoCongr_inv_hom_single]

/-- Over a nontrivial commutative ring, `M^{(n+1,1)}` has rank `n+2`, the number of labels. -/
@[simp]
theorem finrank_permutationModule_singletonSecondRow [Nontrivial R] (n : ℕ) :
    Module.finrank R (permutationModule (R := R) (Nat.Partition.singletonSecondRow n)).V =
      n + 2 := by
  rw [finrank_permutationModule_eq_index, Subgroup.index_eq_card,
    Nat.card_congr (singletonSecondRowTabloidEquiv n), Nat.card_fin]

/-- The character of `M^{(n+1,1)}` is the number of fixed points of `σ`, cast into `R`. -/
theorem char_permutationModule_singletonSecondRow (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) :
    (permutationModule (R := R) (Nat.Partition.singletonSecondRow n)).ρ.character σ =
      (Nat.card {x : Fin (n + 2) // σ x = x} : R) := by
  rw [Representation.char_iso
      (Representation.equivOfIso (permutationModuleSingletonSecondRowIso (R := R) n)),
    Representation.character, Representation.trace_ofMulAction]
  simp only [Equiv.Perm.smul_def]

end CommRing

/-- Over any field the character of `M^{(n+1,1)}` is `1` plus the standard character, even
when the characteristic divides `n+2`. This follows from the point-stabilizer character
identity, independently of the splitting. -/
theorem char_permutationModule_singletonSecondRow_eq_one_add_char_standardRepresentation
    {R : Type*} [Field R] (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) :
    (permutationModule (R := R) (Nat.Partition.singletonSecondRow n)).ρ.character σ =
      1 + (standardRepresentation R (Fin (n + 2))).character σ := by
  rw [char_permutationModule_singletonSecondRow,
    ← char_ind_trivial_stabilizer R (Fin.last (n + 1))]
  exact char_ind_trivial_stabilizer_eq_one_add_char_standardRepresentation R _ σ

/-! ### Splitting off the trivial representation when `n+2` is a unit -/

private theorem isUnit_card_fin_of_isUnit {R : Type*} [Monoid R] [NatCast R] {m : ℕ}
    (h : IsUnit (m : R)) : IsUnit (Fintype.card (Fin m) : R) := by
  simpa only [Fintype.card_fin] using h

variable {R : Type*} [CommRing R] (n : ℕ) (h : IsUnit ((n + 2 : ℕ) : R))

/-- When `n+2` is a unit in `R`, the constant vectors split off `M^{(n+1,1)}` equivariantly,
leaving the standard representation on the vectors whose coefficients sum to zero. -/
noncomputable def permutationModuleSingletonSecondRowEquivProd :
    (permutationModule (R := R) (Nat.Partition.singletonSecondRow n)).ρ.Equiv
      ((Representation.trivial R (Equiv.Perm (Fin (n + 2))) R).prod
        (standardRepresentation R (Fin (n + 2)))) :=
  (Representation.equivOfIso (permutationModuleSingletonSecondRowIso (R := R) n)).trans
    ((ofMulActionEquivProdAugmentation R (Equiv.Perm (Fin (n + 2))) (Fin (n + 2))
        (isUnit_card_fin_of_isUnit h)).trans
      (Representation.Equiv.mk (LinearEquiv.refl R _) fun g => by
        rw [toRepresentation_augmentationSubrepresentation]
        simp))

/-- Transport a tabloid vector to the labels, then split off its average coefficient by
`TauCeti.ofMulActionEquivProdAugmentation`. -/
@[simp]
theorem permutationModuleSingletonSecondRowEquivProd_apply
    (v : (permutationModule (R := R) (Nat.Partition.singletonSecondRow n)).V) :
    permutationModuleSingletonSecondRowEquivProd n h v =
      ofMulActionEquivProdAugmentation R (Equiv.Perm (Fin (n + 2))) (Fin (n + 2))
        (by exact isUnit_card_fin_of_isUnit h)
        ((permutationModuleSingletonSecondRowIso (R := R) n).hom.hom v) :=
  -- `(rfl)`, not `rfl`: the body of `permutationModuleSingletonSecondRowEquivProd` is not
  -- `@[expose]`d, so this must not be inferred `@[defeq]`.
  (rfl)

/-- The inverse adds the constant vector to the sum-zero vector and transports the result back
to the tabloids. -/
@[simp]
theorem permutationModuleSingletonSecondRowEquivProd_symm_apply
    (v : R × (augmentationSubrepresentation R (Equiv.Perm (Fin (n + 2)))
      (Fin (n + 2))).toSubmodule) :
    (permutationModuleSingletonSecondRowEquivProd n h).symm v =
      (permutationModuleSingletonSecondRowIso (R := R) n).inv.hom
        (v.1 • permutationSum R (Fin (n + 2)) + (v.2 : MonoidAlgebra R (Fin (n + 2)))) := by
  -- The composite inverts the splitting before the transport. This reduction is definitional
  -- here, but the body of `permutationModuleSingletonSecondRowEquivProd` is not `@[expose]`d.
  have hcomp : (permutationModuleSingletonSecondRowEquivProd n h).symm v =
      (permutationModuleSingletonSecondRowIso (R := R) n).inv.hom
        ((ofMulActionEquivProdAugmentation R (Equiv.Perm (Fin (n + 2))) (Fin (n + 2))
          (isUnit_card_fin_of_isUnit h)).symm v) := (rfl)
  rw [hcomp, ofMulActionEquivProdAugmentation_symm_apply]

end TauCeti
