/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Grading
public import TauCeti.RepresentationTheory.GaloisGerb.Weight.Basic
public import TauCeti.RepresentationTheory.GaloisDescent.Hom
public import TauCeti.Algebra.Algebra.SMulDistribClass
public import TauCeti.Algebra.Module.GradedModule.Dual.Basic

/-!
# Duals of gerb representations

The contragredient action transports the value of a functional by the image of the
extension element in the Galois group. The dual weight `x` pairs only with weight
`-x` of the original representation. This gives the object needed for rigidity.

## Main declarations

* `GroupExtension.GerbRep.dual` constructs the dual representation.
* `GroupExtension.GerbRep.weights_dual` negates the weight multiset.
* `GroupExtension.GerbRep.dual_smul_apply` evaluates a translated functional.
-/

public section

open TauCeti

namespace GroupExtension.GerbRep

variable {F K X E : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {ρ : Representation ℤ (K ≃ₐ[F] K) X} (V : GerbRep S ρ)

-- Expose the carrier so that dual vectors can be applied to vectors of V.
/-- The dual gerb representation with contragredient action and opposite weights. -/
@[expose] noncomputable def dual : GerbRep S ρ := by
  letI := MulSemiringAction.compHom K S.rightHom
  let D := Module.Dual K V.toEquivariant
  letI := DistribMulAction.compHom D
    (GaloisDescent.semilinearHomRep E K V.toEquivariant K)
  have act_eq (a : E) (φ : D) : a • φ = φ.semilinearConj a :=
    GaloisDescent.semilinearHomRep_apply a φ
  letI : SMulDistribClass E K D := ⟨by
    intro a c φ
    rw [act_eq, act_eq, LinearMap.semilinearConj_smul]⟩
  have act_apply (a : E) (φ : D) (v : V.toEquivariant) :
      (a • φ) v = a • φ (a⁻¹ • v) := by
    rw [act_eq, LinearMap.semilinearConj_apply]
  refine ⟨EquivariantModuleCat.of K E D, inferInstance,
    V.grading.dual (V.grading.finite_dualPiece_ne_bot V.grading.finite_piece_ne_bot), ?_, ?_⟩
  · intro x d φ hφ
    rw [InternalGrading.dual_piece] at hφ
    apply LinearMap.ext
    intro v
    rw [act_apply, LinearMap.smul_apply]
    have hband (c : K) : S.inl d • c = c :=
      DFunLike.congr_fun (S.rightHom_inl d) c
    rw [hband, ← map_inv, V.grading.dualPiece_apply_eq_apply_decompose hφ _,
      V.grading.dualPiece_apply_eq_apply_decompose hφ v]
    rw [V.decompose_inl_smul, Submodule.coe_smul, map_smul]
    rw [ofAdd_neg, map_inv, inv_apply, inv_inv]
  · intro a x φ hφ
    rw [InternalGrading.dual_piece] at hφ ⊢
    refine (V.grading.mem_dualPiece_iff _ _).mpr fun y v hv hy ↦ ?_
    have hne : ρ (S.rightHom a⁻¹) y ≠ -x := by
      simpa only [map_inv, Ne, Representation.inv_apply_eq_iff, map_neg] using hy
    rw [act_apply]
    rw [(V.grading.mem_dualPiece_iff x φ).mp hφ _ _ (V.smul_mem a⁻¹ y v hv) hne, smul_zero]

/-- Weight `x` consists of functionals supported on the original weight `-x`. -/
@[simp] theorem dual_piece (x : X) :
    V.dual.grading.piece x = V.grading.dualPiece x :=
  V.grading.dual_piece (V.grading.finite_dualPiece_ne_bot V.grading.finite_piece_ne_bot) x

/-- The dual has the negatives of the weights with unchanged multiplicities. -/
theorem weights_dual : V.dual.weights = V.weights.map Neg.neg := by
  apply Multiset.ext.mpr
  intro x
  obtain ⟨y, rfl⟩ := neg_surjective x
  rw [Multiset.count_map_eq_count' _ _ neg_injective, count_weights, count_weights,
    dual_piece]
  -- The carrier of the contragredient representation reduces to the linear dual.
  have h := V.grading.finrank_dualPiece (-y)
  rw [neg_neg] at h
  exact h

/-- Evaluation after the contragredient action. -/
@[simp] theorem dual_smul_apply (a : E) (φ : V.dual.toEquivariant) (v : V.toEquivariant) :
    DFunLike.coe (F := Module.Dual K V.toEquivariant) (a • φ : V.dual.toEquivariant) v =
      S.rightHom a (DFunLike.coe (F := Module.Dual K V.toEquivariant) φ (a⁻¹ • v)) := by
  let := MulSemiringAction.compHom K S.rightHom
  let ψ : Module.Dual K V.toEquivariant := φ
  exact (LinearMap.congr_fun (GaloisDescent.semilinearHomRep_apply a ψ) v).trans
    (LinearMap.semilinearConj_apply ψ a v)

end GroupExtension.GerbRep
