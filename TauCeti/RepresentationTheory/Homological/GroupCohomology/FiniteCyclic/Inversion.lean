/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.Inversion
public import TauCeti.Data.ZMod.MonoidHomEquiv
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.Basic
public import TauCeti.RepresentationTheory.Rep.OfMulDistribMulAction
import TauCeti.Data.ZMod.Torsion

/-!
# Second cohomology of the inversion action of `C₂` on `C_d`

For every `d : ℕ`, `Rep.FiniteCyclicGroup.groupCohomologyTwoInvEquivTorsionBy d` identifies
`H²(C₂, C_d^{inv})` additively with the `2`-torsion `AddSubgroup.torsionBy (ZMod d) 2`, composing
the general negation-action identification `Rep.FiniteCyclicGroup.groupCohomologyEvenEquivTorsionBy`
with the coordinate equivalence `AddSubgroup.torsionBy (Rep.ofMulDistribMulAction ...).V 2 ≃+ ...`
induced by `Rep.toAdditive` and `AddEquiv.additiveMultiplicative`. For `d = 2 * n`
with nonzero `n : ℕ`, `Rep.FiniteCyclicGroup.groupCohomologyTwoInvEquivZModTwo n` further
identifies `H²(C₂, C_{2n}^{inv})` with `ZMod 2` via `TauCeti.zmodTorsionByEquiv`.

## Main definitions

* `Rep.FiniteCyclicGroup.groupCohomologyTwoInvEquivTorsionBy`:
  `H²(C₂, C_d^{inv}) ≃+ AddSubgroup.torsionBy (ZMod d) 2` for every `d : ℕ`.
* `Rep.FiniteCyclicGroup.groupCohomologyTwoInvEquivZModTwo`: `H²(C₂, C_{2n}^{inv}) ≃+ ZMod 2`
  for `n ≠ 0`.

## Main results

* `Rep.FiniteCyclicGroup.coe_groupCohomologyTwoInvEquivTorsionBy_groupCohomologyπEven`,
  `Rep.FiniteCyclicGroup.groupCohomologyTwoInvEquivTorsionBy_symm_apply`: forward and inverse
  evaluation of `H²(C₂, C_d^{inv}) ≃+ AddSubgroup.torsionBy (ZMod d) 2` on class
  representatives.
* `Rep.FiniteCyclicGroup.natCard_groupCohomologyTwoInv_zmod`,
  `Rep.FiniteCyclicGroup.natCard_groupCohomologyTwoInv`,
  `Rep.FiniteCyclicGroup.groupCohomologyTwoInvEquivZModTwo_groupCohomologyπEven`,
  `Rep.FiniteCyclicGroup.groupCohomologyTwoInvEquivZModTwo_symm_apply`: cardinality and
  forward/inverse evaluation of `H²(C₂, C_{2n}^{inv}) ≃+ ZMod 2`.
-/

public section

namespace Rep.FiniteCyclicGroup

section Inversion

open CategoryTheory groupCohomology TauCeti

attribute [local instance] invMulDistribMulAction

/-- **Second cohomology of the inversion action on `C_d`.** For every `d : ℕ`,
`H²(C₂, C_d^{inv})` is additively isomorphic to the `2`-torsion subgroup
`AddSubgroup.torsionBy (ZMod d) 2`, obtained by composing the general negation-action
identification `Rep.FiniteCyclicGroup.groupCohomologyEvenEquivTorsionBy` with the additive
coordinate equivalence induced by `Rep.toAdditive` and `AddEquiv.additiveMultiplicative`. -/
noncomputable def groupCohomologyTwoInvEquivTorsionBy (d : ℕ) :
    groupCohomology
        (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod d))) 2 ≃+
      AddSubgroup.torsionBy (ZMod d) 2 :=
  let e₁ :=
    (groupCohomologyEvenEquivTorsionBy
      (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod d)))
      (Multiplicative.ofAdd (1 : ZMod 2)) Multiplicative.mem_zpowers_ofAdd_one
      (by rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]; exact even_two)
      (Rep.ofMulDistribMulAction_ρ_eq_neg_of_smul_eq_inv invMulDistribMulAction_ofAdd_one_smul)
      2 even_two).toAddEquiv
  let e : (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod d))).V ≃+
      ZMod d :=
    (Rep.toAdditive (M := Multiplicative (ZMod 2)) (G := Multiplicative (ZMod d))).trans
      (AddEquiv.additiveMultiplicative (ZMod d))
  let e₂ : Submodule.torsionBy ℤ
      (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod d))).V 2 ≃+
      AddSubgroup.torsionBy (ZMod d) 2 :=
    { toFun x := ⟨e x.val, AddSubgroup.torsionBy.nsmul_iff.2 <| by
        rw [two_nsmul, ← map_add, ← two_smul ℤ x.val,
          (Submodule.mem_torsionBy_iff (2 : ℤ) x.val).1 x.property, map_zero]⟩
      invFun y := ⟨e.symm y.val, (Submodule.mem_torsionBy_iff (2 : ℤ) (e.symm y.val)).2 <| by
        rw [two_smul, ← map_add, ← two_nsmul, AddSubgroup.torsionBy.nsmul_iff.1 y.property,
          map_zero]⟩
      left_inv x := Subtype.ext (e.symm_apply_apply x.val)
      right_inv y := Subtype.ext (e.apply_symm_apply y.val)
      map_add' x₁ x₂ := Subtype.ext (e.map_add x₁.val x₂.val) }
  e₁.trans e₂

/-- Under `groupCohomologyTwoInvEquivTorsionBy d`, the periodic-resolution class of an element `y`
fixed by the generator `Multiplicative.ofAdd 1` (equivalently, killed by `2`) corresponds to `y`
in `ZMod d`. -/
theorem coe_groupCohomologyTwoInvEquivTorsionBy_groupCohomologyπEven (d : ℕ)
    (y : LinearMap.ker
      ((Rep.applyAsHom
        (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod d)))
        (Multiplicative.ofAdd (1 : ZMod 2)) - 𝟙 _).hom.toLinearMap)) :
    (groupCohomologyTwoInvEquivTorsionBy d
      (groupCohomologyπEven
        (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod d)))
        (Multiplicative.ofAdd (1 : ZMod 2)) Multiplicative.mem_zpowers_ofAdd_one 2 even_two y) :
      ZMod d) =
      Multiplicative.toAdd (Additive.toMul (Rep.toAdditive y.val)) := by
  rw [groupCohomologyTwoInvEquivTorsionBy, AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv]
  dsimp only [AddEquiv.coe_mk]
  rw [LinearEquiv.coe_addEquiv_apply, groupCohomologyEvenEquivTorsionBy_groupCohomologyπEven]
  simp [AddEquiv.additiveMultiplicative_apply, -Rep.toAdditive_apply]

/-- An element of `ZMod d` killed by `2` is fixed by `Multiplicative.ofAdd 1` under the
inversion action. -/
private theorem ofAdd_one_smul_ofAdd_of_mem_torsionBy {d : ℕ} {x : ZMod d}
    (hx : x ∈ AddSubgroup.torsionBy (ZMod d) 2) :
    Multiplicative.ofAdd (1 : ZMod 2) • Multiplicative.ofAdd x = Multiplicative.ofAdd x := by
  rw [invMulDistribMulAction_ofAdd_one_smul, ← ofAdd_neg]
  congr 1
  rw [neg_eq_iff_add_eq_zero, ← two_nsmul]
  exact AddSubgroup.torsionBy.nsmul_iff.1 hx

/-- Under `(groupCohomologyTwoInvEquivTorsionBy d).symm`, a `2`-torsion element `x` of `ZMod d`
maps to the periodic-resolution class of `x`. -/
@[simp]
theorem groupCohomologyTwoInvEquivTorsionBy_symm_apply (d : ℕ)
    (x : AddSubgroup.torsionBy (ZMod d) 2) :
    (groupCohomologyTwoInvEquivTorsionBy d).symm x =
      groupCohomologyπEven
        (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod d)))
        (Multiplicative.ofAdd (1 : ZMod 2)) Multiplicative.mem_zpowers_ofAdd_one 2 even_two
        ⟨(Rep.toAdditive (M := Multiplicative (ZMod 2)) (G := Multiplicative (ZMod d))).symm
            (Additive.ofMul (Multiplicative.ofAdd (x : ZMod d))),
          Rep.mem_ker_applyAsHom_sub_of_smul_eq_self
            (by exact ofAdd_one_smul_ofAdd_of_mem_torsionBy x.property)⟩ := by
  rw [AddEquiv.symm_apply_eq, Subtype.ext_iff,
    coe_groupCohomologyTwoInvEquivTorsionBy_groupCohomologyπEven]
  simp

/-- **Second cohomology of the inversion action on `C_{2n}`.** For every nonzero `n`,
`H²(C₂, C_{2n}^{inv})` is additively isomorphic to `ZMod 2`, obtained by composing
`groupCohomologyTwoInvEquivTorsionBy (2 * n)` with `TauCeti.zmodTorsionByEquiv`. -/
noncomputable def groupCohomologyTwoInvEquivZModTwo (n : ℕ) [NeZero n] :
    groupCohomology
        (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2 * n)))) 2 ≃+
      ZMod 2 :=
  (groupCohomologyTwoInvEquivTorsionBy (2 * n)).trans (zmodTorsionByEquiv 2 n).symm

/-- For `d ≠ 0`, the second cohomology of `C₂` acting on `C_d` by inversion has `gcd 2 d`
elements: it is the `2`-torsion of `ZMod d`. -/
theorem natCard_groupCohomologyTwoInv_zmod (d : ℕ) [NeZero d] :
    Nat.card (groupCohomology
      (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod d))) 2) =
      Nat.gcd 2 d := by
  rw [Nat.card_congr (groupCohomologyTwoInvEquivTorsionBy d).toEquiv]
  simpa using ZMod.card_torsionBy 2 d

/-- `H²(C₂, C_{2n}^{inv})` has order `2` for every nonzero `n`. -/
theorem natCard_groupCohomologyTwoInv (n : ℕ) [NeZero n] :
    Nat.card (groupCohomology
      (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2 * n)))) 2) =
      2 := by
  rw [natCard_groupCohomologyTwoInv_zmod (2 * n), Nat.gcd_eq_left (dvd_mul_right 2 n)]

/-- Under `groupCohomologyTwoInvEquivZModTwo n`, the periodic-resolution class of an element `y`
fixed by the generator `Multiplicative.ofAdd 1` (equivalently, killed by `2`) corresponds to the
unique residue `x : ZMod 2` satisfying `x.val * n = a` in `ZMod (2 * n)`, where
`a := Multiplicative.toAdd (Additive.toMul (Rep.toAdditive y.val))` is the `ZMod (2 * n)`
coordinate of `y`. -/
theorem groupCohomologyTwoInvEquivZModTwo_groupCohomologyπEven (n : ℕ) [NeZero n]
    (y : LinearMap.ker
      ((Rep.applyAsHom
        (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2 * n))))
        (Multiplicative.ofAdd (1 : ZMod 2)) - 𝟙 _).hom.toLinearMap))
    (x : ZMod 2) :
    groupCohomologyTwoInvEquivZModTwo n
      (groupCohomologyπEven
        (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2 * n))))
        (Multiplicative.ofAdd (1 : ZMod 2)) Multiplicative.mem_zpowers_ofAdd_one 2 even_two y) =
      x ↔
      ((x.val * n : ℕ) : ZMod (2 * n)) =
        Multiplicative.toAdd (Additive.toMul (Rep.toAdditive y.val)) := by
  rw [groupCohomologyTwoInvEquivZModTwo, AddEquiv.trans_apply,
    zmodTorsionByEquiv_symm_apply_eq_iff,
    coe_groupCohomologyTwoInvEquivTorsionBy_groupCohomologyπEven]

/-- Under `(groupCohomologyTwoInvEquivZModTwo n).symm`, a residue `x : ZMod 2` maps to the
periodic-resolution class of the element `((x.val * n : ℕ) : ZMod (2 * n))`, which is fixed by
the generator `Multiplicative.ofAdd 1` (equivalently, killed by `2`). -/
@[simp]
theorem groupCohomologyTwoInvEquivZModTwo_symm_apply (n : ℕ) [NeZero n] (x : ZMod 2) :
    (groupCohomologyTwoInvEquivZModTwo n).symm x =
      groupCohomologyπEven
        (Rep.ofMulDistribMulAction (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2 * n))))
        (Multiplicative.ofAdd (1 : ZMod 2)) Multiplicative.mem_zpowers_ofAdd_one 2 even_two
        ⟨(Rep.toAdditive (M := Multiplicative (ZMod 2))
              (G := Multiplicative (ZMod (2 * n)))).symm
            (Additive.ofMul (Multiplicative.ofAdd ((x.val * n : ℕ) : ZMod (2 * n)))),
          Rep.mem_ker_applyAsHom_sub_of_smul_eq_self
            (by
              exact ofAdd_one_smul_ofAdd_of_mem_torsionBy
                (zmodTorsionByEquiv_apply_coe 2 n x ▸
                  (zmodTorsionByEquiv 2 n x).property))⟩ := by
  rw [groupCohomologyTwoInvEquivZModTwo, AddEquiv.symm_trans_apply, AddEquiv.symm_symm,
    groupCohomologyTwoInvEquivTorsionBy_symm_apply]
  refine congrArg _ (Subtype.ext (by dsimp only; rw [zmodTorsionByEquiv_apply_coe]))

end Inversion

end Rep.FiniteCyclicGroup
