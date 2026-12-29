/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Grading
public import TauCeti.Algebra.Module.LinearMap.Semilinear.Conj
public import TauCeti.Algebra.Algebra.SMulDistribClass
public import TauCeti.Algebra.Module.GradedModule.Dual.Basic

/-!
# Duals of gerb representations

The contragredient action transports the value of a functional by the image of the
extension element in the Galois group. The dual weight `x` pairs only with weight
`-x` of the original representation. This gives the object needed for rigidity.

## Main declarations

* `GroupExtension.GerbRep.dual` constructs the dual representation.
* `GroupExtension.GerbRep.dual_smul_apply_smul` computes the transported pairing.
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
  letI : DistribMulAction E D :=
    { smul := fun a φ ↦ φ.semilinearConj a
      one_smul := LinearMap.semilinearConj_one
      mul_smul := fun a b φ ↦ φ.semilinearConj_mul a b
      smul_zero := LinearMap.semilinearConj_zero
      smul_add := fun a φ ψ ↦ φ.semilinearConj_add ψ a }
  letI : SMulDistribClass E K D := ⟨fun a c φ ↦ LinearMap.semilinearConj_smul c φ a⟩
  have act_apply (a : E) (φ : D) (v : V.toEquivariant) :
      (a • φ) v = a • φ (a⁻¹ • v) :=
    LinearMap.semilinearConj_apply φ a v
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

/-- Evaluation after the contragredient action. -/
@[simp] theorem dual_smul_apply (a : E) (φ : V.dual.toEquivariant) (v : V.toEquivariant) :
    DFunLike.coe (F := Module.Dual K V.toEquivariant) (a • φ : V.dual.toEquivariant) v =
      S.rightHom a (DFunLike.coe (F := Module.Dual K V.toEquivariant) φ (a⁻¹ • v)) := by
  let := MulSemiringAction.compHom K S.rightHom
  exact LinearMap.semilinearConj_apply (φ : Module.Dual K V.toEquivariant) a v

/-- Acting simultaneously on a functional and a vector transports the pairing. -/
theorem dual_smul_apply_smul (a : E) (φ : V.dual.toEquivariant) (v : V.toEquivariant) :
    DFunLike.coe (F := Module.Dual K V.toEquivariant) (a • φ : V.dual.toEquivariant) (a • v) =
      S.rightHom a (DFunLike.coe (F := Module.Dual K V.toEquivariant) φ v) := by
  rw [dual_smul_apply, inv_smul_smul]

end GroupExtension.GerbRep
