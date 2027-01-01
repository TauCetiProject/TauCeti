/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import TauCeti.Combinatorics.Quiver.Opposite
public import TauCeti.Data.Finite.Opposite
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Path algebra of the opposite quiver

Reversing a path in the opposite quiver gives an original path of the same length.
For a quiver with finitely many vertices, this gives an algebra isomorphism from the path
algebra of the opposite quiver to the multiplicative opposite of the original path algebra.
-/

public noncomputable section

namespace TauCeti.PathAlgebra

open _root_.Quiver MulOpposite TauCeti.Quiver

universe u v

variable (k : Type*) [CommSemiring k] (Q : Type u) [Quiver.{v} Q]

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
    simp only [f, oppositePaths_apply, ← op_mul, ofPath_mul_ofPath_of_comp, Path.unop_comp]
  have hz {t s : TauCeti.Quiver.TotalPath Qᵒᵖ} (hne : s.2.1 ≠ t.1) : f t * f s = 0 := by
    have h : (oppositePaths t).2.1 ≠ (oppositePaths s).1 := by
      simp only [oppositePaths_apply_snd_fst, oppositePaths_apply]
      exact fun he => hne.symm (Opposite.unop_injective he)
    simp only [f, ← op_mul, ofPath_mul_ofPath_of_not_composable h, op_zero]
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

/-- The inverse sends the opposite of a basis path to its reversed path. -/
@[simp]
theorem oppositeQuiverAlgEquiv_symm_op_ofPath [Finite Q] (t : TauCeti.Quiver.TotalPath Q) :
    (oppositeQuiverAlgEquiv k Q).symm (op (ofPath t)) = ofPath (oppositePaths.symm t) := by
  rw [AlgEquiv.symm_apply_eq, oppositeQuiverAlgEquiv_ofPath, Equiv.apply_symm_apply]

/-- An opposite arrow maps to the multiplicative opposite of the original arrow generator. -/
theorem oppositeQuiverAlgEquiv_ofArrow [Finite Q] {i j : Q} (a : i ⟶ j) :
    oppositeQuiverAlgEquiv k Q (ofArrow a.op) = op (ofArrow a) := by
  have ha : a.op.unop = a := Hom.opEquiv.symm_apply_apply a
  simp only [ofArrow_eq_ofPath, oppositeQuiverAlgEquiv_ofPath, oppositePaths_apply,
    Path.unop_toPath, ha]

/-- Path reversal carries a vertex idempotent of `Qᵒᵖ` to the opposite of the corresponding
vertex idempotent of `Q`. -/
@[simp]
theorem oppositeQuiverAlgEquiv_vertexIdempotent [Finite Q] (i : Qᵒᵖ) :
    oppositeQuiverAlgEquiv k Q (vertexIdempotent k i) = op (vertexIdempotent k i.unop) := by
  have hnil : (Path.nil : Path i i).unop = .nil := Path.eq_nil_of_length_zero _ (by simp)
  simp only [vertexIdempotent_eq_ofPath, oppositeQuiverAlgEquiv_ofPath, oppositePaths_apply, hnil]

/-- Path reversal preserves coefficients: the coefficient of a path of `Qᵒᵖ` in `x` is the
coefficient of the reversed path in the image of `x`. -/
theorem repr_unop_oppositeQuiverAlgEquiv [Finite Q] (x : pathAlgebra k Qᵒᵖ)
    (p : TauCeti.Quiver.TotalPath Qᵒᵖ) :
    (pathAlgebraBasis k Q).repr (oppositeQuiverAlgEquiv k Q x).unop (oppositePaths p) =
      (pathAlgebraBasis k Qᵒᵖ).repr x p := by
  have h := (pathAlgebraBasis k Qᵒᵖ).repr_map_eq_of_map_basis
    ((pathAlgebraBasis k Q).reindex oppositePaths.symm)
    ((oppositeQuiverAlgEquiv k Q).toLinearEquiv.trans (opLinearEquiv k).symm)
    (fun t ↦ by simp) x
  simpa using DFunLike.congr_fun h p

end TauCeti.PathAlgebra
