/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Opposite
public import TauCeti.RepresentationTheory.Species.FiniteDualization
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Opposite arrows and iterated duals

To pass from left modules to the right-module convention of Dowbor, Ringel
and Simson, replace an `(E,D)`-bimodule `X` by the `(Dᵐᵒᵖ,Eᵐᵒᵖ)`-bimodule
`X.op` with the two actions exchanged. Its left duals are the opposites of
the right duals of `X`, up to an isomorphism at every iterate. Thus the right
dimensions of these left duals can be computed as left dimensions of right
duals of the original arrow.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), §1, pp. 232–233.
-/

public section

namespace TauCeti.Species.Arrow

universe u

/-- Reverse a bimodule, taking the opposite rings in the reverse order.
The right action is the old left action through the double-opposite equivalence. -/
abbrev op (X : Arrow.{u}) : Arrow.{u} := by
  letI := opOpModule X.left X.carrier
  exact
    { left := X.rightᵐᵒᵖ
      right := X.leftᵐᵒᵖ
      carrier := X.carrier
      commute := ⟨fun b a x ↦ (smul_comm a.unop.unop b x).symm⟩ }

/-- A scalar from the double opposite acts on the right of the opposite arrow
by the original left action. -/
@[simp↓]
theorem op_smul (X : Arrow) (a : X.leftᵐᵒᵖᵐᵒᵖ) (x : X.carrier) :
    letI := X.op.rightModule
    a • x = a.unop.unop • x := (rfl)

namespace Iso

variable {X Y : Arrow}

/-- Taking opposites exchanges the endpoint isomorphisms and keeps the additive map. -/
def op (e : X.Iso Y) : X.op.Iso Y.op where
  left := RingEquiv.op e.right
  right := RingEquiv.op e.left
  map := e.map
  map_left b := e.map_right b.unop
  map_right a := e.map_left a.unop

@[simp]
theorem op_left (e : X.Iso Y) : e.op.left = RingEquiv.op e.right := (rfl)

@[simp]
theorem op_right (e : X.Iso Y) : e.op.right = RingEquiv.op e.left := (rfl)

@[simp]
theorem op_map (e : X.Iso Y) : e.op.map = e.map := (rfl)

@[simp]
theorem op_refl (X : Arrow) : (refl X).op = refl X.op := by
  ext <;> simp

@[simp]
theorem op_trans {Z : Arrow} (e : X.Iso Y) (f : Y.Iso Z) :
    (e.trans f).op = e.op.trans f.op := by
  ext <;> simp

@[simp]
theorem op_symm (e : X.Iso Y) : e.symm.op = e.op.symm := by
  ext <;> simp

end Iso

variable (X : Arrow.{u})

/-- The double opposite identifies with the original arrow over the canonical
double-opposite ring isomorphisms. -/
def opOpIso : X.op.op.Iso X where
  left := (RingEquiv.opOp X.left).symm
  right := (RingEquiv.opOp X.right).symm
  map := .refl _
  map_left _ _ := rfl
  map_right _ _ := rfl

@[simp]
theorem opOpIso_left : X.opOpIso.left = (RingEquiv.opOp X.left).symm := (rfl)

@[simp]
theorem opOpIso_right : X.opOpIso.right = (RingEquiv.opOp X.right).symm := (rfl)

@[simp]
theorem opOpIso_map : X.opOpIso.map = AddEquiv.refl X.carrier := (rfl)

/-- Two arrows are semilinearly isomorphic exactly when their opposites are. -/
@[simp]
theorem nonempty_iso_op_iff {X Y : Arrow} :
    Nonempty (X.op.Iso Y.op) ↔ Nonempty (X.Iso Y) :=
  ⟨Nonempty.map fun e ↦ X.opOpIso.symm.trans (e.op.trans Y.opOpIso), Nonempty.map Iso.op⟩

/-- Left finiteness of the opposite is right finiteness of the original arrow. -/
@[simp]
theorem finiteLeft_op_iff : X.op.FiniteLeft ↔ X.FiniteRight :=
  X.op.finiteLeft_def.trans X.finiteRight_def.symm

/-- Right finiteness of the opposite is left finiteness of the original arrow. -/
@[simp]
theorem finiteRight_op_iff : X.op.FiniteRight ↔ X.FiniteLeft :=
  X.op.finiteLeft_op_iff.symm.trans X.opOpIso.finiteLeft_iff

attribute [local instance] RingHomInvPair.of_ringEquiv

/-- The right dimension of the opposite is the original left dimension. -/
@[simp]
theorem finrank_right_op :
    letI := X.op.rightModule
    Module.finrank X.op.rightᵐᵒᵖ X.op.carrier = Module.finrank X.left X.carrier := by
  let := X.op.op.leftModule
  exact X.opOpIso.toLeft.finrank_eqₛₗ

/-- The left dual of the opposite is the opposite of the right dual.
Changing values from `Dᵐᵒᵖ` to `D` leaves the precomposition action unchanged. -/
def leftDualOpIso : X.op.leftDual.Iso X.rightDual.op where
  left := .refl _
  right := .refl _
  map := (opDualCodomainEquiv X.right X.carrier).symm.toAddEquiv
  map_left a φ := by
    apply LinearMap.ext
    intro x
    -- Both actions precompose with left multiplication by `a.unop`.
    let := X.op.leftDual.leftModule
    -- The precomposition rule for homModule uses the right action on X.op
    -- and its commutation with the left action.
    let := X.op.rightModule
    let := X.op.commute
    refine Eq.trans ?_ (X.rightDual_op_smul_apply a.unop _ x).symm
    -- The isomorphism stores the additive equivalence. Expose the same map as a
    -- semilinear equivalence so that opDualCodomainEquiv_symm_apply matches.
    change (opDualCodomainEquiv X.right X.carrier).symm (a • φ) x =
      (opDualCodomainEquiv X.right X.carrier).symm φ (a.unop • x)
    rw [opDualCodomainEquiv_symm_apply, opDualCodomainEquiv_symm_apply,
      OppositeDual.homModule_smul_apply, X.op_smul, MulOpposite.unop_op]
  map_right b := (opDualCodomainEquiv X.right X.carrier).symm.map_smulₛₗ (MulOpposite.op b)

@[simp]
theorem leftDualOpIso_left : X.leftDualOpIso.left = RingEquiv.refl X.leftᵐᵒᵖ := (rfl)

@[simp]
theorem leftDualOpIso_right : X.leftDualOpIso.right = RingEquiv.refl X.rightᵐᵒᵖ := (rfl)

/-- The comparison takes `unop` of each value of the functional. -/
@[simp↓]
theorem leftDualOpIso_map_apply (φ : Module.Dual X.rightᵐᵒᵖ X.carrier) (x : X.carrier) :
    X.leftDualOpIso.map φ x = (φ x).unop :=
  opDualCodomainEquiv_symm_apply X.right X.carrier φ x

/-- The inverse comparison takes `op` of each value of the functional. -/
@[simp↓]
theorem leftDualOpIso_map_symm_apply (ψ : X.carrier →ₗ[X.rightᵐᵒᵖ] X.right) (x : X.carrier) :
    X.leftDualOpIso.map.symm ψ x = MulOpposite.op (ψ x) :=
  opDualCodomainEquiv_apply X.right X.carrier ψ x

/-- Every left dual iterate of the opposite is isomorphic to the opposite of
the corresponding right dual iterate, without any finiteness hypothesis. -/
def leftDualIterateOpIso (X : Arrow.{u}) :
    (k : ℕ) → (leftDual^[k] X.op).Iso (rightDual^[k] X).op
  | 0 => Iso.refl X.op
  | k + 1 => (leftDualIterateOpIso X k).leftDual.trans (rightDual^[k] X).leftDualOpIso

@[simp]
theorem leftDualIterateOpIso_zero : X.leftDualIterateOpIso 0 = Iso.refl X.op := (rfl)

@[simp]
theorem leftDualIterateOpIso_succ (k : ℕ) :
    X.leftDualIterateOpIso (k + 1) =
      (X.leftDualIterateOpIso k).leftDual.trans (rightDual^[k] X).leftDualOpIso := (rfl)

/-- Finite dualization is invariant under passing to the opposite arrow. -/
@[simp]
theorem hasFiniteDualization_op_iff : X.op.HasFiniteDualization ↔ X.HasFiniteDualization := by
  have orbit (Y : Arrow) :
      (∀ k : ℕ, (leftDual^[k] Y.op).FiniteLeft ∧ (leftDual^[k] Y.op).FiniteRight) ↔
        ∀ k : ℕ, (rightDual^[k] Y).FiniteLeft ∧ (rightDual^[k] Y).FiniteRight := by
    refine forall_congr' fun k ↦ ?_
    rw [(Y.leftDualIterateOpIso k).finiteLeft_iff, (Y.leftDualIterateOpIso k).finiteRight_iff,
      finiteLeft_op_iff, finiteRight_op_iff, and_comm]
  -- Apply the same comparison to the opposite, then remove the double opposite.
  rw [hasFiniteDualization_def, hasFiniteDualization_def, orbit X, ← orbit X.op, and_comm]
  exact and_congr (forall_congr' fun k ↦ and_congr (X.opOpIso.leftDualIterate k).finiteLeft_iff
    (X.opOpIso.leftDualIterate k).finiteRight_iff) Iff.rfl

/-- The opposite of the regular arrow is the regular arrow of the opposite division ring. -/
def regularOpIso (D : Type u) [DivisionRing D] : (regular Dᵐᵒᵖ).Iso (regular D).op where
  left := .refl _
  right := .refl _
  map := MulOpposite.opAddEquiv.symm
  map_left _ _ := rfl
  map_right _ _ := rfl

@[simp] theorem regularOpIso_left (D : Type u) [DivisionRing D] :
    (regularOpIso D).left = .refl _ := (rfl)

@[simp] theorem regularOpIso_right (D : Type u) [DivisionRing D] :
    (regularOpIso D).right = .refl _ := (rfl)

@[simp] theorem regularOpIso_map_apply {D : Type u} [DivisionRing D] (x : Dᵐᵒᵖ) :
    (regularOpIso D).map x = x.unop := (rfl)

end TauCeti.Species.Arrow
