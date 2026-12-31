/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Basic
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Opposite.Quiver

/-!
# Opposite ideals of a bound quiver algebra

Transporting a two-sided ideal `I` of `pathAlgebra k Q` along the path-reversal isomorphism
`TauCeti.PathAlgebra.oppositeQuiverAlgEquiv` produces a two-sided ideal `oppositeIdeal I` of
`pathAlgebra k Qᵒᵖ`. Because path reversal preserves path length, admissibility passes to
`oppositeIdeal I`, and the quotient `pathAlgebra k Qᵒᵖ ⧸ oppositeIdeal I` identifies with the
multiplicative opposite `(pathAlgebra k Q ⧸ I)ᵐᵒᵖ`.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver MulOpposite TauCeti.Quiver

universe u v w

variable {k : Type w} {Q : Type u} [Quiver.{v} Q] [Finite Q]

section Semiring

variable [CommSemiring k]

/-- Path reversal carries a vertex idempotent of `Qᵒᵖ` to the opposite of the corresponding
vertex idempotent of `Q`. -/
@[simp]
theorem oppositeQuiverAlgEquiv_vertexIdempotent (i : Qᵒᵖ) :
    oppositeQuiverAlgEquiv k Q (vertexIdempotent k i) = op (vertexIdempotent k i.unop) := by
  have hnil : (_root_.Quiver.Path.nil : _root_.Quiver.Path i i).unop = .nil := by
    have hl : (_root_.Quiver.Path.nil : _root_.Quiver.Path i i).unop.length = 0 := by simp
    cases hp : (_root_.Quiver.Path.nil : _root_.Quiver.Path i i).unop with
    | nil => rfl
    | cons _ _ => simp [hp] at hl
  simpa only [vertexIdempotent_eq_ofPath, oppositePaths_apply, hnil] using
    oppositeQuiverAlgEquiv_ofPath k Q ⟨i, i, .nil⟩

private theorem repr_unop_oppositeQuiverAlgEquiv (x : pathAlgebra k Qᵒᵖ) (p : TotalPath Qᵒᵖ) :
    (pathAlgebraBasis k Q).repr (oppositeQuiverAlgEquiv k Q x).unop (oppositePaths p) =
      (pathAlgebraBasis k Qᵒᵖ).repr x p := by
  classical
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, MulOpposite.unop_add, add_apply, hx, hy]
  | single q c =>
    rw [single_eq_smul_ofPath, map_smul, MulOpposite.unop_smul, map_smul, map_smul,
      oppositeQuiverAlgEquiv_ofPath, MulOpposite.unop_op]
    simp only [← coe_pathAlgebraBasis, Module.Basis.repr_self, smul_apply, Finsupp.single_apply,
      Equiv.apply_eq_iff_eq]

variable (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided]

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

/-- Path reversal carries the powers of the arrow ideal to those of the opposite quiver. -/
theorem oppositeIdeal_arrowIdeal_pow (n : ℕ) :
    oppositeIdeal (arrowIdeal k Q ^ n) = arrowIdeal k Qᵒᵖ ^ n := by
  ext x
  rw [mem_oppositeIdeal_iff, mem_arrowIdeal_pow, mem_arrowIdeal_pow,
    mem_pathSpan_iff, mem_pathSpan_iff]
  constructor
  · intro h p hp
    rw [← repr_unop_oppositeQuiverAlgEquiv] at hp
    simpa only [oppositePaths_length] using h (oppositePaths p) hp
  · intro h p hp
    have h1 := h (oppositePaths.symm p)
    rw [← repr_unop_oppositeQuiverAlgEquiv, Equiv.apply_symm_apply] at h1
    simpa only [oppositePaths_symm_length] using h1 hp

/-- Passing to the opposite quiver preserves admissibility of a two-sided ideal. -/
theorem _root_.TauCeti.IsAdmissibleIdeal.opposite {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]
    (h : IsAdmissibleIdeal I) : IsAdmissibleIdeal (oppositeIdeal I) := by
  rw [isAdmissibleIdeal_iff]
  obtain ⟨N, hN⟩ := h.exists_ofPath_mem
  refine ⟨⟨N, fun x hx ↦ ?_⟩, ?_⟩
  · rw [ofPath_mem_oppositeIdeal_iff]
    exact hN (oppositePaths x) (by simpa only [oppositePaths_length] using hx)
  · rw [← oppositeIdeal_arrowIdeal_pow]
    intro x hx
    exact h.le_arrowIdeal_sq hx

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

/-- `oppositeQuotientAlgEquiv` sends the class of a path of `Qᵒᵖ` to the opposite of the class
of its reversal. -/
theorem oppositeQuotientAlgEquiv_mk_ofPath (t : TotalPath Qᵒᵖ) :
    oppositeQuotientAlgEquiv I (Ideal.Quotient.mk _ (ofPath t)) =
      op (Ideal.Quotient.mk I (ofPath (oppositePaths t))) := by
  simp only [oppositeQuotientAlgEquiv_mk, oppositeQuiverAlgEquiv_ofPath, MulOpposite.unop_op]

/-- `oppositeQuotientAlgEquiv` sends a vertex idempotent class of `Qᵒᵖ` to the opposite of the
corresponding vertex idempotent class of `Q`. -/
theorem oppositeQuotientAlgEquiv_mk_vertexIdempotent (i : Q) :
    oppositeQuotientAlgEquiv I (Ideal.Quotient.mk _ (vertexIdempotent k (Opposite.op i))) =
      op (Ideal.Quotient.mk I (vertexIdempotent k i)) := by
  rw [oppositeQuotientAlgEquiv_mk, oppositeQuiverAlgEquiv_vertexIdempotent, MulOpposite.unop_op,
    Opposite.unop_op]

end Ring

end TauCeti.PathAlgebra
