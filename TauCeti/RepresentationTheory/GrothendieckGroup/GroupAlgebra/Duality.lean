/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Finrank

import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.FDRep.Dual
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Universal

/-!
# Contragredient duality on the Grothendieck ring of a group algebra

For a field `k` and a finite group `G`, taking the contragredient representation `V ↦ V^*` is
exact on finite-dimensional representations: over a field, transposing a short exact sequence of
vector spaces gives a short exact sequence. It therefore descends to the exact Grothendieck group
`G₀(k[G])` of finitely generated `k[G]`-modules. Since `(V ⊗ W)^* ≅ V^* ⊗ W^*` and `V^{**} ≅ V`
for finite-dimensional `V`, the descended map is an involutive ring automorphism
`TauCeti.groupAlgebraDualK0` sending `[V]` to `[V^*]`.

The duality preserves the virtual dimension `TauCeti.finrankK0` and commutes with restriction
`TauCeti.resK0` along a homomorphism of finite groups.

The duality is the `G₀`-level input to the tensor-dual pairing
`Hom_{k[G]}(P, U) ≅ Hom_{k[G]}(P ⊗ U^*, k)` used for projective characters: dualising a
representation and commuting duality with restriction are what let the pairing be computed
on classes in `G₀(k[G])`.

This file is ported from PaperLib, file
`PaperLib/RepresentationTheory/GrothendieckGroup/FrobeniusReciprocity.lean` of
`google-deepmind/formal-papers` at commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`,
released under the Apache 2.0 license.

## Main declarations

* `TauCeti.groupAlgebraDualK0`: contragredient duality on `G₀(k[G])`, as an involutive ring
  automorphism.
* `TauCeti.groupAlgebraDualK0_fdRepK0RingEquiv_of` and `TauCeti.groupAlgebraDualK0_of_asModule`:
  the class of `V` goes to the class of `V^*`.
* `TauCeti.groupAlgebraDualK0_involutive`, `TauCeti.groupAlgebraDualK0_apply_apply` and
  `TauCeti.groupAlgebraDualK0_symm`: the duality is self-inverse.
* `TauCeti.finrankK0_groupAlgebraDualK0`: the duality preserves virtual dimension.
* `TauCeti.resK0_groupAlgebraDualK0`: restriction commutes with the duality.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped MonoidAlgebra TensorProduct

namespace TauCeti

universe u

section Duality

variable {k G : Type u} [Field k] [Group G] [Finite G]

variable (k G) in
private noncomputable def groupAlgebraDualAddHom :
    ExactK0.{u} (finiteModulesExactStructure k[G]) →+
      ExactK0.{u} (finiteModulesExactStructure k[G]) :=
  liftFDRepK0 (fun V ↦ fdRepK0RingEquiv k G
      (ExactK0.of.{u} (FDRep.of (_root_.Representation.dual V.ρ))))
    fun {S} hS ↦ by
      have heq := congrArg (fdRepK0RingEquiv k G)
        (ExactK0.of_conflation.{u} ((ExactStructure.abelian_conflation _).mpr
          (FDRep.shortExact_dualMap hS)))
      rwa [map_add, add_comm] at heq

private theorem groupAlgebraDualAddHom_fdRepK0RingEquiv_of (V : FDRep k G) :
    groupAlgebraDualAddHom k G (fdRepK0RingEquiv k G (ExactK0.of.{u} V)) =
      fdRepK0RingEquiv k G (ExactK0.of.{u} (FDRep.of (_root_.Representation.dual V.ρ))) := by
  rw [fdRepK0RingEquiv_of]; exact liftFDRepK0_of _ _ V

private theorem groupAlgebraDualAddHom_involutive :
    Function.Involutive (groupAlgebraDualAddHom k G) := fun x ↦
  DFunLike.congr_fun (hom_ext_fdRep
    (F := (groupAlgebraDualAddHom k G).comp (groupAlgebraDualAddHom k G))
    (F' := AddMonoidHom.id _) fun V ↦ by
      rw [← fdRepK0RingEquiv_of]
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply,
        groupAlgebraDualAddHom_fdRepK0RingEquiv_of]
      let e := (_root_.Representation.equivOfIso
        (Rep.doubleDualIso (Rep.of V.ρ))).symm
      rw [FDRep.of_ρ', ← FDRep.of_ρ_eq_self V]
      exact congrArg (fdRepK0RingEquiv k G) (ExactK0.of_congr.{u} e.toFDRepIso)) x

private theorem groupAlgebraDualAddHom_mul
    (x y : ExactK0.{u} (finiteModulesExactStructure k[G])) :
    groupAlgebraDualAddHom k G (x * y) =
      groupAlgebraDualAddHom k G x * groupAlgebraDualAddHom k G y := by
  refine (AddMonoidHom.map_mul_iff (groupAlgebraDualAddHom k G)).2
    (fdRepK0RingEquiv_hom_ext₂ fun V W ↦ ?_) x y
  simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.compl₂_apply, AddMonoidHom.coe_comp,
    Function.comp_apply, AddMonoidHom.mul_apply, ← map_mul, ExactK0.of_mul_of,
    groupAlgebraDualAddHom_fdRepK0RingEquiv_of]
  -- The tensor-dual equivalence at the representation level is
  -- `Representation.tprodDual`; the two `FDRep.tprodEquiv` factors rewrite the
  -- `FDRep` tensor actions as internal tensor products (`FDRep.tensor_ρ`).
  let e := ((FDRep.tprodEquiv V W).dual.trans
    (_root_.Representation.tprodDual V.ρ W.ρ).symm).trans
    (FDRep.tprodEquiv (FDRep.of (_root_.Representation.dual V.ρ))
      (FDRep.of (_root_.Representation.dual W.ρ))).symm
  exact congrArg (fdRepK0RingEquiv k G) (ExactK0.of_congr.{u}
    (by simpa only [FDRep.of_ρ_eq_self] using e.toFDRepIso))

variable (k G) in
/-- **Contragredient duality on `G₀(k[G])`**, bundled as an involutive ring automorphism sending
`[V]` to `[V^*]`. -/
noncomputable def groupAlgebraDualK0 :
    ExactK0.{u} (finiteModulesExactStructure k[G]) ≃+*
      ExactK0.{u} (finiteModulesExactStructure k[G]) where
  __ := AddEquiv.ofBijective (groupAlgebraDualAddHom k G)
    groupAlgebraDualAddHom_involutive.bijective
  map_mul' := groupAlgebraDualAddHom_mul

/-- Contragredient duality on `G₀(k[G])` sends `fdRepK0RingEquiv k G [V]` to the class of `V^*`. -/
theorem groupAlgebraDualK0_fdRepK0RingEquiv_of (V : FDRep k G) :
    groupAlgebraDualK0 k G (fdRepK0RingEquiv k G (ExactK0.of.{u} V)) =
      fdRepK0RingEquiv k G (ExactK0.of.{u} (FDRep.of (_root_.Representation.dual V.ρ))) :=
  groupAlgebraDualAddHom_fdRepK0RingEquiv_of V

/-- Evaluation of `groupAlgebraDualK0` on the group-algebra module class of a representation. -/
@[simp]
theorem groupAlgebraDualK0_of_asModule (V : FDRep k G) :
    letI : Module.Finite k[G] (_root_.Representation.asModule V.ρ) :=
      Module.Finite.of_restrictScalars_finite k k[G] _
    letI : Module.Finite k[G]
        (_root_.Representation.asModule (_root_.Representation.dual V.ρ)) :=
      Module.Finite.of_restrictScalars_finite k k[G] _
    groupAlgebraDualK0 k G (ExactK0.of.{u} (FGModuleCat.of k[G]
        (_root_.Representation.asModule V.ρ))) =
      ExactK0.of.{u} (FGModuleCat.of k[G]
        (_root_.Representation.asModule (_root_.Representation.dual V.ρ))) := by
  rw [← fdRepK0RingEquiv_of, groupAlgebraDualK0_fdRepK0RingEquiv_of, fdRepK0RingEquiv_of]
  -- The closing `rfl` is definitional: after the rewrites the two sides are the same
  -- bundled class, differing only in the `Module.Finite` instances carried by the
  -- statements, so default transparency is needed to close the goal.
  rfl

/-- Contragredient duality on `G₀(k[G])` is an involution. -/
theorem groupAlgebraDualK0_involutive : Function.Involutive (groupAlgebraDualK0 k G) :=
  groupAlgebraDualAddHom_involutive

/-- Double contragredient duality on `G₀(k[G])` is the identity. -/
@[simp, grind =]
theorem groupAlgebraDualK0_apply_apply (x : ExactK0.{u} (finiteModulesExactStructure k[G])) :
    groupAlgebraDualK0 k G (groupAlgebraDualK0 k G x) = x :=
  groupAlgebraDualK0_involutive x

/-- `TauCeti.groupAlgebraDualK0` is self-inverse as a ring equivalence. -/
@[simp, grind =]
theorem groupAlgebraDualK0_symm : (groupAlgebraDualK0 k G).symm = groupAlgebraDualK0 k G :=
  RingEquiv.ext fun x ↦ (groupAlgebraDualK0 k G).injective
    (by rw [RingEquiv.apply_symm_apply, groupAlgebraDualK0_apply_apply])

/-- **Contragredient duality preserves virtual dimension on `G₀(k[G])`.** -/
@[simp, grind =]
theorem finrankK0_groupAlgebraDualK0 (x : ExactK0.{u} (finiteModulesExactStructure k[G])) :
    finrankK0 k k[G] (groupAlgebraDualK0 k G x) = finrankK0 k k[G] x := by
  refine DFunLike.congr_fun (hom_ext_fdRep
    (F := (finrankK0 k k[G]).comp (groupAlgebraDualK0 k G).toAddMonoidHom)
    (F' := finrankK0 k k[G]) fun V ↦ ?_) x
  rw [← fdRepK0RingEquiv_of]
  simp only [AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe]
  -- `erw` (default transparency) is needed here: the coercion of the ring equivalence
  -- to a ring hom matches `RingEquiv.coe_toRingHom` only up to definitional unfolding
  -- of the bundled composition, so plain `rw` does not fire.
  erw [RingEquiv.coe_toRingHom]
  rw [groupAlgebraDualK0_fdRepK0RingEquiv_of, finrankK0_fdRepK0RingEquiv_of,
    finrankK0_fdRepK0RingEquiv_of]
  exact congrArg Nat.cast (Subspace.dual_finrank_eq (K := k) (V := V))

/-- **Restriction commutes with contragredient duality on `G₀`.** -/
@[simp, grind =]
theorem resK0_groupAlgebraDualK0 {H : Type u} [Group H] [Finite H] (φ : H →* G)
    (x : ExactK0.{u} (finiteModulesExactStructure k[G])) :
    resK0 k φ (groupAlgebraDualK0 k G x) =
      groupAlgebraDualK0 k H (resK0 k φ x) := by
  refine DFunLike.congr_fun (hom_ext_fdRep
    (F := (resK0 k φ).comp (groupAlgebraDualK0 k G).toAddMonoidHom)
    (F' := (groupAlgebraDualK0 k H).toAddMonoidHom.comp (resK0 k φ)) fun V ↦ ?_) x
  rw [← fdRepK0RingEquiv_of]
  -- The goal is the two composites of `resK0` with the additive map of
  -- `groupAlgebraDualK0` in the two orders; unfolding these bundled compositions is
  -- definitional, and the `RingEquiv` coercion lemmas rewrite only one of the orders.
  change resK0 k φ (groupAlgebraDualK0 k G (fdRepK0RingEquiv k G (ExactK0.of.{u} V))) =
    groupAlgebraDualK0 k H (resK0 k φ (fdRepK0RingEquiv k G (ExactK0.of.{u} V)))
  rw [groupAlgebraDualK0_fdRepK0RingEquiv_of, resK0_fdRepK0RingEquiv_of,
    resK0_fdRepK0RingEquiv_of, groupAlgebraDualK0_fdRepK0RingEquiv_of]
  let Vres : FDRep k H := (Action.res (FGModuleCat k) φ).obj V
  let W1 : FDRep k H :=
    (Action.res (FGModuleCat k) φ).obj (FDRep.of (_root_.Representation.dual V.ρ))
  let W2 : FDRep k H := FDRep.of (_root_.Representation.dual Vres.ρ)
  have hρ : W2.ρ = W1.ρ := _root_.Representation.dual_comp V.ρ φ
  let eDual : _root_.Representation.Equiv W1.ρ W2.ρ :=
    hρ ▸ _root_.Representation.Equiv.refl W1.ρ
  exact congrArg (fdRepK0RingEquiv k H) (ExactK0.of_congr.{u}
    (by simpa only [FDRep.of_ρ_eq_self] using eDual.toFDRepIso))

end Duality

end TauCeti
