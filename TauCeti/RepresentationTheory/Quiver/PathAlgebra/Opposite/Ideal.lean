/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Opposite.Quiver

/-!
# Opposite ideals of a path algebra

Transporting a two-sided ideal `I` of `pathAlgebra k Q` along the path-reversal isomorphism
`TauCeti.PathAlgebra.oppositeQuiverAlgEquiv` produces a two-sided ideal `I.oppositeIdeal` of
`pathAlgebra k Qᵒᵖ`. The quotient `pathAlgebra k Qᵒᵖ ⧸ I.oppositeIdeal` identifies with the
multiplicative opposite `(pathAlgebra k Q ⧸ I)ᵐᵒᵖ`. No condition is imposed on `I`.
-/

public section

namespace Ideal

open _root_.Quiver MulOpposite TauCeti TauCeti.PathAlgebra TauCeti.Quiver

universe u v w

variable {k : Type w} {Q : Type u} [Quiver.{v} Q] [Finite Q]

section Semiring

variable [CommSemiring k] (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided]

/-- The two-sided ideal of `pathAlgebra k Qᵒᵖ` corresponding to `I` under path reversal. -/
noncomputable def oppositeIdeal : Ideal (pathAlgebra k Qᵒᵖ) where
  carrier := {x | (oppositeQuiverAlgEquiv k Q x).unop ∈ I}
  add_mem' ha hb := by
    simpa only [Set.mem_ofPred_eq, map_add, MulOpposite.unop_add] using I.add_mem ha hb
  zero_mem' := by
    simpa only [Set.mem_ofPred_eq, map_zero, MulOpposite.unop_zero] using I.zero_mem
  smul_mem' r x hx := by
    simpa only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, MulOpposite.unop_mul] using
      I.mul_mem_right _ hx

@[simp]
theorem mem_oppositeIdeal_iff {x : pathAlgebra k Qᵒᵖ} :
    x ∈ oppositeIdeal I ↔ (oppositeQuiverAlgEquiv k Q x).unop ∈ I := Iff.rfl

instance oppositeIdeal_isTwoSided : (oppositeIdeal I).IsTwoSided where
  mul_mem_of_left b hx := by
    rw [mem_oppositeIdeal_iff, map_mul, MulOpposite.unop_mul]
    exact I.mul_mem_left _ hx

/-- A path of `Qᵒᵖ` lies in `oppositeIdeal I` iff its reversal lies in `I`. -/
theorem ofPath_mem_oppositeIdeal_iff {t : TotalPath Qᵒᵖ} :
    ofPath t ∈ oppositeIdeal I ↔ ofPath (oppositePaths t) ∈ I := by
  simp only [mem_oppositeIdeal_iff, oppositeQuiverAlgEquiv_ofPath, MulOpposite.unop_op]

/-- An opposite arrow `a.op` lies in `oppositeIdeal I` iff `a` lies in `I`. -/
theorem ofArrow_op_mem_oppositeIdeal_iff {i j : Q} (a : i ⟶ j) :
    ofArrow a.op ∈ oppositeIdeal I ↔ ofArrow a ∈ I := by
  simp only [mem_oppositeIdeal_iff, oppositeQuiverAlgEquiv_ofArrow, MulOpposite.unop_op]

/-- A product of two arrows of `Qᵒᵖ` lies in `oppositeIdeal I` iff the reversed product
lies in `I`. -/
theorem ofArrow_mul_ofArrow_mem_oppositeIdeal_iff {i j l : Qᵒᵖ} (a : i ⟶ j) (b : j ⟶ l) :
    (ofArrow b : pathAlgebra k Qᵒᵖ) * ofArrow a ∈ oppositeIdeal I ↔
      (ofArrow a.unop : pathAlgebra k Q) * ofArrow b.unop ∈ I := by
  simp only [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp, ofPath_mem_oppositeIdeal_iff,
    oppositePaths_apply, Path.unop_comp, Path.unop_toPath]

end Semiring

section Ring

variable [CommRing k] (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided]

private noncomputable def oppositeQuotientHom :
    pathAlgebra k Qᵒᵖ →ₐ[k] (pathAlgebra k Q ⧸ I)ᵐᵒᵖ :=
  (AlgHom.op (Ideal.Quotient.mkₐ k I)).comp (oppositeQuiverAlgEquiv k Q).toAlgHom

private theorem oppositeQuotientHom_apply (x : pathAlgebra k Qᵒᵖ) :
    oppositeQuotientHom I x = op (Ideal.Quotient.mk I (oppositeQuiverAlgEquiv k Q x).unop) := rfl

private theorem ker_oppositeQuotientHom :
    RingHom.ker (oppositeQuotientHom I : pathAlgebra k Qᵒᵖ →+* (pathAlgebra k Q ⧸ I)ᵐᵒᵖ) =
      oppositeIdeal I := by
  ext x
  rw [RingHom.mem_ker, RingHom.coe_coe, oppositeQuotientHom_apply,
    MulOpposite.op_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem, mem_oppositeIdeal_iff]

private theorem surjective_oppositeQuotientHom : Function.Surjective (oppositeQuotientHom I) := by
  intro y
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective y.unop
  refine ⟨(oppositeQuiverAlgEquiv k Q).symm (op a), ?_⟩
  rw [oppositeQuotientHom_apply, AlgEquiv.apply_symm_apply, MulOpposite.unop_op, ha,
    MulOpposite.op_unop]

/-- The quotient of the opposite path algebra by the opposite ideal identifies with the
multiplicative opposite of the original bound quiver algebra. -/
noncomputable def oppositeQuotientAlgEquiv :
    (pathAlgebra k Qᵒᵖ ⧸ oppositeIdeal I) ≃ₐ[k] (pathAlgebra k Q ⧸ I)ᵐᵒᵖ :=
  (Ideal.quotientEquivAlgOfEq k (ker_oppositeQuotientHom I).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := oppositeQuotientHom I)
      (surjective_oppositeQuotientHom I))

@[simp]
theorem oppositeQuotientAlgEquiv_mk (x : pathAlgebra k Qᵒᵖ) :
    oppositeQuotientAlgEquiv I (Ideal.Quotient.mk _ x) =
      op (Ideal.Quotient.mk I (oppositeQuiverAlgEquiv k Q x).unop) := by
  rw [oppositeQuotientAlgEquiv, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk k (ker_oppositeQuotientHom I).symm,
    Ideal.quotientKerAlgEquivOfSurjective_mk (f := oppositeQuotientHom I),
    oppositeQuotientHom_apply]

@[simp]
theorem oppositeQuotientAlgEquiv_symm_op_mk (x : pathAlgebra k Q) :
    (oppositeQuotientAlgEquiv I).symm (op (Ideal.Quotient.mk I x)) =
      Ideal.Quotient.mk _ ((oppositeQuiverAlgEquiv k Q).symm (op x)) := by
  rw [AlgEquiv.symm_apply_eq, oppositeQuotientAlgEquiv_mk, AlgEquiv.apply_symm_apply,
    MulOpposite.unop_op]

/-- `oppositeQuotientAlgEquiv` sends a vertex idempotent class of `Qᵒᵖ` to the opposite of the
corresponding vertex idempotent class of `Q`. -/
theorem oppositeQuotientAlgEquiv_mk_vertexIdempotent (i : Q) :
    oppositeQuotientAlgEquiv I (Ideal.Quotient.mk _ (vertexIdempotent k (Opposite.op i))) =
      op (Ideal.Quotient.mk I (vertexIdempotent k i)) := by
  rw [oppositeQuotientAlgEquiv_mk, oppositeQuiverAlgEquiv_vertexIdempotent, MulOpposite.unop_op,
    Opposite.unop_op]

end Ring

end Ideal
