/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic

/-!
# Path algebra of the opposite quiver

Reversing a path in the opposite quiver gives an original path of the same length.
For a quiver with finitely many vertices, this gives an algebra isomorphism from the path
algebra of the opposite quiver to the multiplicative opposite of the original path algebra.
-/

public noncomputable section

namespace TauCeti.PathAlgebra

open _root_.Quiver MulOpposite

universe u v

section Paths

variable {Q : Type u} [Quiver.{v} Q]

/-- Reverse a path, moving its arrows to the opposite quiver. -/
def toOppPath {a b : Q} : Path a b → Path (Opposite.op b) (Opposite.op a)
  | .nil => .nil
  | .cons p e => e.op.toPath.comp (toOppPath p)

/-- Reverse a path of opposite arrows back to the original quiver. -/
def fromOppPath {a b : Qᵒᵖ} : Path a b → Path b.unop a.unop
  | .nil => .nil
  | .cons p e => e.unop.toPath.comp (fromOppPath p)

private theorem fromOppPath_comp {a b c : Qᵒᵖ} (p : Path a b) (q : Path b c) :
    fromOppPath (p.comp q) = (fromOppPath q).comp (fromOppPath p) := by
  induction q with
  | nil => exact (Path.nil_comp _).symm
  | cons q e ih => rw [Path.comp_cons, fromOppPath, fromOppPath, ih, Path.comp_assoc]

private theorem toOppPath_comp {a b c : Q} (p : Path a b) (q : Path b c) :
    toOppPath (p.comp q) = (toOppPath q).comp (toOppPath p) := by
  induction q with
  | nil => exact (Path.nil_comp _).symm
  | cons q e ih => rw [Path.comp_cons, toOppPath, toOppPath, ih, Path.comp_assoc]

private theorem fromOppPath_toOppPath {a b : Q} (p : Path a b) :
    fromOppPath (toOppPath p) = p := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    rw [toOppPath, fromOppPath_comp, ih]
    rfl

private theorem toOppPath_fromOppPath {a b : Qᵒᵖ} (p : Path a b) :
    toOppPath (fromOppPath p) = p := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    rw [fromOppPath, toOppPath_comp, ih]
    rfl

/-- Reversing the arrows of the quiver preserves path length. -/
theorem fromOppPath_length {a b : Qᵒᵖ} (p : Path a b) : (fromOppPath p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    rw [fromOppPath, Path.length_comp, ih]
    exact Nat.add_comm _ _

/-- Moving a path to the opposite quiver preserves its length. -/
theorem toOppPath_length {a b : Q} (p : Path a b) : (toOppPath p).length = p.length :=
  (fromOppPath_length (toOppPath p)).symm.trans (congrArg Path.length (fromOppPath_toOppPath p))

/-- Bijection on the path bases, with source and target exchanged. -/
def oppositePaths : TauCeti.Quiver.TotalPath Qᵒᵖ ≃ TauCeti.Quiver.TotalPath Q where
  toFun x := ⟨x.2.1.unop, x.1.unop, fromOppPath x.2.2⟩
  invFun x := ⟨Opposite.op x.2.1, Opposite.op x.1, toOppPath x.2.2⟩
  left_inv := fun ⟨a, b, p⟩ =>
    congrArg (fun q => (⟨a, b, q⟩ : TauCeti.Quiver.TotalPath Qᵒᵖ)) (toOppPath_fromOppPath p)
  right_inv := fun ⟨a, b, p⟩ =>
    congrArg (fun q => (⟨a, b, q⟩ : TauCeti.Quiver.TotalPath Q)) (fromOppPath_toOppPath p)

/-- The path basis bijection preserves path length. -/
theorem oppositePaths_length (p : TauCeti.Quiver.TotalPath Qᵒᵖ) :
    (oppositePaths p).2.2.length = p.2.2.length := by
  unfold oppositePaths
  exact fromOppPath_length p.2.2

/-- The inverse path basis bijection preserves path length. -/
theorem oppositePaths_symm_length (p : TauCeti.Quiver.TotalPath Q) :
    (oppositePaths.symm p).2.2.length = p.2.2.length := by
  unfold oppositePaths
  exact toOppPath_length p.2.2

end Paths

variable (k : Type*) [CommSemiring k] (Q : Type u) [Quiver.{v} Q]

/-- The opposite of a quiver with finitely many vertices also has finitely many vertices. -/
local instance finiteOppositeVertices [Finite Q] : Finite Qᵒᵖ :=
  Finite.of_equiv Q Opposite.equivToOpposite

private def reverseLinear : pathAlgebra k Qᵒᵖ ≃ₗ[k] (pathAlgebra k Q)ᵐᵒᵖ :=
  (pathAlgebraBasis k Qᵒᵖ).equiv ((pathAlgebraBasis k Q).map (opLinearEquiv k)) oppositePaths

private theorem reverseLinear_path (x : TauCeti.Quiver.TotalPath Qᵒᵖ) :
    reverseLinear k Q (ofPath x) = op (ofPath (oppositePaths x)) := by
  let b := (pathAlgebraBasis k Q).map (opLinearEquiv k)
  have hv := (pathAlgebraBasis k Qᵒᵖ).equiv_apply x b oppositePaths
  simpa only [reverseLinear, b, Module.Basis.map_apply, coe_pathAlgebraBasis,
    coe_opLinearEquiv] using hv

private theorem reverseLinear_mul (x y : pathAlgebra k Qᵒᵖ) :
    reverseLinear k Q (x * y) = reverseLinear k Q x * reverseLinear k Q y := by
  let f (t : TauCeti.Quiver.TotalPath Qᵒᵖ) := op (ofPath (oppositePaths t) : pathAlgebra k Q)
  have hc {a b c : Qᵒᵖ} (p : Path a b) (q : Path c a) :
      f ⟨a, b, p⟩ * f ⟨c, a, q⟩ = f ⟨c, b, q.comp p⟩ := by
    change op _ * op _ = op _
    rw [← op_mul]
    apply congrArg op
    exact (ofPath_mul_ofPath_of_comp (fromOppPath q) (fromOppPath p)).trans
      (congrArg (fun r => ofPath ⟨_, _, r⟩) (fromOppPath_comp q p).symm)
  have hz {t s : TauCeti.Quiver.TotalPath Qᵒᵖ} (hne : s.2.1 ≠ t.1) : f t * f s = 0 := by
    change op _ * op _ = 0
    rw [← op_mul, ofPath_mul_ofPath_of_not_composable]
    · rfl
    · exact fun h => hne (congrArg Opposite.op h.symm)
  have he : (reverseLinear k Q).toLinearMap = liftLinear k f := by
    apply (pathAlgebraBasis k Qᵒᵖ).ext
    intro t
    rw [coe_pathAlgebraBasis]
    exact (reverseLinear_path k Q t).trans (liftLinear_ofPath k f t).symm
  simpa only [← he, LinearEquiv.coe_toLinearMap] using liftLinear_mul k f hc hz x y

/-- Path-algebra isomorphism from the opposite quiver to the multiplicative opposite algebra. -/
def oppositeQuiverAlgEquiv [Finite Q] :
    pathAlgebra k Qᵒᵖ ≃ₐ[k] (pathAlgebra k Q)ᵐᵒᵖ :=
  AlgEquiv.ofLinearEquiv (reverseLinear k Q) (reverseLinear_mul k Q)

/-- A basis path is sent to the opposite of its reversed path. -/
@[simp]
theorem oppositeQuiverAlgEquiv_ofPath [Finite Q] (t : TauCeti.Quiver.TotalPath Qᵒᵖ) :
    oppositeQuiverAlgEquiv k Q (ofPath t) = op (ofPath (oppositePaths t)) :=
  reverseLinear_path k Q t

/-- An opposite arrow maps to the multiplicative opposite of the original arrow generator. -/
theorem oppositeQuiverAlgEquiv_ofArrow [Finite Q] {i j : Q} (a : i ⟶ j) :
    oppositeQuiverAlgEquiv k Q (ofArrow a.op) = op (ofArrow a) := by
  rw [ofArrow_eq_ofPath, ofArrow_eq_ofPath, oppositeQuiverAlgEquiv_ofPath]
  rfl

end TauCeti.PathAlgebra
