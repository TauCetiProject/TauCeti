/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import TauCeti.RepresentationTheory.GaloisGerb.Category
public import TauCeti.RepresentationTheory.GaloisGerb.Dual
public import TauCeti.RepresentationTheory.GaloisGerb.Tensor.Product
public import TauCeti.RepresentationTheory.GaloisGerb.Tensor.Unit

/-!
# Evaluation for gerb representations

For a gerb representation in the same universe as its coefficient field,
`GroupExtension.GerbRep.evaluation` pairs the dual with the original representation.
The morphism preserves weights and has values in the unit concentrated in weight zero.
`evaluation_hom_hom` identifies the linear map and `evaluation_tmul` computes it on pure tensors.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §2.
* Mathlib's `contractLeft` and the order of factors in `CategoryTheory.ExactPairing.evaluation`.
-/

public section

open CategoryTheory TauCeti SemilinearTensor

namespace GroupExtension.GerbRep

universe f k x e

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {ρ : Representation ℤ (K ≃ₐ[F] K) X}
    (V : GerbRep.{f, k, x, e, k} S ρ)

/-- Contraction on the bundled dual and vector carriers computes ordinary evaluation. -/
private theorem contractLeft_equiv_tmul (φ : V.dual.toEquivariant) (v : V.toEquivariant) :
    ((contractLeft K V.toEquivariant).comp
      (equiv K (Module.Dual K V.toEquivariant) V.toEquivariant K).toLinearMap) (tmul K φ v) =
      DFunLike.coe (F := Module.Dual K V.toEquivariant) φ v := by
  exact (congrArg (contractLeft K V.toEquivariant)
    (equiv_tmul (R := K) K (φ : Module.Dual K V.toEquivariant) v)).trans
      (contractLeft_apply φ v)

/-- Pair a functional with a vector, with values in the weight-zero tensor unit. -/
noncomputable def evaluation : V.dual.tensorProduct V ⟶ tensorUnit S ρ := by
  letI := MulSemiringAction.compHom K S.rightHom
  let T : (V.dual.tensorProduct V).toEquivariant →ₗ[K] (tensorUnit S ρ).toEquivariant :=
    (contractLeft K V.toEquivariant).comp
      (equiv K (Module.Dual K V.toEquivariant) V.toEquivariant K).toLinearMap
  have ht (φ : V.dual.toEquivariant) (v : V.toEquivariant) :
      T (tmul K φ v) = DFunLike.coe (F := Module.Dual K V.toEquivariant) φ v :=
    V.contractLeft_equiv_tmul φ v
  refine ⟨⟨T, ?_⟩, ?_⟩
  · intro a z
    refine SemilinearTensor.induction_on K (D := V.dual.toEquivariant) (D' := V.toEquivariant)
      (motive := fun t : (V.dual.tensorProduct V).toEquivariant ↦ T (a • t) = a • T t) z ?_ ?_
    · intro φ v
      rw [tensorProduct_smul_tmul, ht, tensorUnit_smul, ht, dual_smul_apply]
      rw [inv_smul_smul]
    · -- State additivity on the bundled carrier to match the action on the tensor product.
      have hadd (u v : (V.dual.tensorProduct V).toEquivariant)
          (hu : T (a • u) = a • T u) (hv : T (a • v) = a • T v) :
          T (a • (u + v)) = a • T (u + v) := by
        simp only [smul_add, map_add, hu, hv]
      exact hadd
  intro n z hz
  refine V.dual.tensorProduct_induction_on V
    (motive := fun t ↦ T t ∈ (tensorUnit S ρ).grading.piece n) hz ?_ ?_ ?_
  · rintro p q rfl φ hφ v hv
    apply (InternalGrading.mem_concentrated_piece K K).mpr
    rw [dual_piece] at hφ
    by_cases h : q = -p
    · exact Or.inl (by rw [h, add_neg_cancel])
    · exact Or.inr ((ht φ v).trans ((V.grading.mem_dualPiece_iff p φ).mp hφ q v hv h))
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro u v hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv

/-- The linear map underlying evaluation is contraction after forgetting the diagonal action. -/
-- Use this identification explicitly to keep bundled pure tensors available to simp.
theorem evaluation_hom_hom :
    letI := MulSemiringAction.compHom K S.rightHom
    V.evaluation.hom.hom = (contractLeft K V.toEquivariant).comp
      (equiv K (Module.Dual K V.toEquivariant) V.toEquivariant K).toLinearMap :=
  (rfl)

/-- Evaluation sends a pure tensor to the value of its functional on its vector. -/
@[simp] theorem evaluation_tmul (φ : V.dual.toEquivariant) (v : V.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    V.evaluation.hom.hom (tmul K φ v) =
      DFunLike.coe (F := Module.Dual K V.toEquivariant) φ v := by
  let := MulSemiringAction.compHom K S.rightHom
  rw [evaluation_hom_hom]
  exact V.contractLeft_equiv_tmul φ v

end GroupExtension.GerbRep
