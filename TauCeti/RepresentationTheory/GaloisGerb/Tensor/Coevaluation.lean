/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Coevaluation
public import TauCeti.RepresentationTheory.GaloisGerb.Category
public import TauCeti.RepresentationTheory.GaloisGerb.Dual
public import TauCeti.RepresentationTheory.GaloisGerb.Tensor.Product
public import TauCeti.RepresentationTheory.GaloisGerb.Tensor.Unit

/-!
# Coevaluation for gerb representations

For a gerb representation in the carrier universe of its coefficient field,
`GroupExtension.GerbRep.coevaluation` sends the tensor unit to the tensor product of the
representation with its dual. The lemma `coevaluation_hom_hom` identifies the underlying
linear map with Mathlib's coevaluation transported to the semilinear tensor product.
The formula `coevaluation_apply` gives its value on each scalar.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §2.
* Mathlib's `coevaluation` and the order of factors in `CategoryTheory.ExactPairing.coevaluation`.
* `TauCeti.coevaluationTensor` and `Module.Basis.coevaluationTensor_eq_sum`.
-/

public section

noncomputable section

open CategoryTheory TauCeti
open TauCeti.SemilinearTensor (equiv)

namespace GroupExtension.GerbRep

universe f k x e

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {ρ : Representation ℤ (K ≃ₐ[F] K) X}
    (V : GerbRep.{f, k, x, e, k} S ρ)

/-- The transported canonical tensor lies in weight zero. -/
private theorem coevaluation_mem :
    (equiv K V.toEquivariant (Module.Dual K V.toEquivariant) K).symm
        (coevaluationTensor K V.toEquivariant) ∈
      (V.tensorProduct V.dual).grading.piece 0 := by
  let b := V.grading.isInternal.collectedBasis fun p ↦ Module.finBasis K (V.grading.piece p)
  have hb : ∀ i, b i ∈ V.grading.piece i.1 :=
    V.grading.isInternal.collectedBasis_mem fun p ↦ Module.finBasis K (V.grading.piece p)
  let := FiniteDimensional.fintypeBasisIndex b
  rw [b.coevaluationTensor_eq_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hi : b.coord i ∈ V.dual.grading.piece (-i.1) := by
    rw [dual_piece]
    apply (V.grading.mem_dualPiece_iff (-i.1) (b.coord i)).mpr
    intro q v hv hq
    rw [neg_neg] at hq
    rw [Module.Basis.coord_apply]
    exact V.grading.isInternal.collectedBasis_repr_of_mem_ne
      (fun p ↦ Module.finBasis K (V.grading.piece p)) hq (a := i.2) hv
  rw [SemilinearTensor.equiv_symm_tmul]
  have h := V.tmul_mem_tensorProduct V.dual (hb i) hi
  rw [add_neg_cancel] at h
  exact h

/-- Each extension element fixes the transported canonical tensor. -/
private theorem coevaluation_smul (g : E) :
    letI := MulSemiringAction.compHom K S.rightHom
    let t : (V.tensorProduct V.dual).toEquivariant :=
      (equiv K V.toEquivariant (Module.Dual K V.toEquivariant) K).symm
        (coevaluationTensor K V.toEquivariant)
    g • t = t := by
  let := MulSemiringAction.compHom K S.rightHom
  let : DistribMulAction E
      (SemilinearTensor K V.toEquivariant (Module.Dual K V.toEquivariant)) :=
    inferInstanceAs (DistribMulAction E (V.tensorProduct V.dual).toEquivariant)
  let b := Module.Basis.ofVectorSpace K V.toEquivariant
  have h (v : V.toEquivariant) (φ : Module.Dual K V.toEquivariant) (w : V.toEquivariant) :
      dualTensorHom K V.toEquivariant V.toEquivariant (TensorProduct.comm K _ _
        (equiv K V.toEquivariant (Module.Dual K V.toEquivariant) K
          (g • SemilinearTensor.tmul K v φ))) w = g • (φ (g⁻¹ • w) • v) := by
    -- Match the bundled action on the dual and tensor with the underlying vector spaces.
    erw [V.tensorProduct_smul_tmul V.dual g v φ, SemilinearTensor.equiv_tmul]
    -- The second factor is the carrier of the contragredient representation.
    erw [TensorProduct.comm_tmul, dualTensorHom_apply, V.dual_smul_apply g φ w]
    exact (smul_distrib_smul g (φ (g⁻¹ • w)) v).symm
  -- Use the underlying tensor carrier so that the action distributes over its sum.
  change g • (equiv K V.toEquivariant (Module.Dual K V.toEquivariant) K).symm
      (coevaluationTensor K V.toEquivariant) =
    (equiv K V.toEquivariant (Module.Dual K V.toEquivariant) K).symm
      (coevaluationTensor K V.toEquivariant)
  apply (equiv K V.toEquivariant (Module.Dual K V.toEquivariant) K).injective
  apply (TensorProduct.comm K V.toEquivariant (Module.Dual K V.toEquivariant)).injective
  apply dualTensorHom_bijective.1
  ext w
  rw [LinearEquiv.apply_symm_apply, dualTensorHom_comm_coevaluationTensor,
    LinearMap.id_apply, b.coevaluationTensor_eq_sum]
  simp only [map_sum, Finset.smul_sum, SemilinearTensor.equiv_symm_tmul, LinearMap.sum_apply]
  simp only [h, Module.Basis.coord_apply, ← Finset.smul_sum, b.sum_repr, smul_inv_smul]

/-- The weight-preserving equivariant coevaluation of a gerb representation. -/
def coevaluation : tensorUnit S ρ ⟶ V.tensorProduct V.dual := by
  letI := MulSemiringAction.compHom K S.rightHom
  let t : (V.tensorProduct V.dual).toEquivariant :=
    (equiv K V.toEquivariant (Module.Dual K V.toEquivariant) K).symm
        (coevaluationTensor K V.toEquivariant)
  refine ⟨⟨LinearMap.toSpanSingleton K _ t, ?_⟩, ?_⟩
  · intro g a
    have ht : g • t = t := V.coevaluation_smul g
    let c : K := a
    -- The tensor unit has carrier K and the quotient action on scalars.
    change (g • c) • t = g • (c • t)
    rw [smul_distrib_smul, ht]
  · intro i a ha
    rcases (InternalGrading.mem_concentrated_piece K K).mp ha with rfl | rfl
    · let c : K := a
      exact ((V.tensorProduct V.dual).grading.piece 0).smul_mem c V.coevaluation_mem
    · -- Unpack the zero scalar in the carrier of the unit.
      change (0 : K) • t ∈ _
      rw [zero_smul]
      exact Submodule.zero_mem _

/-- On scalars, the underlying linear map multiplies the canonical coevaluation tensor. -/
@[simp] theorem coevaluation_apply (a : K) :
    letI := MulSemiringAction.compHom K S.rightHom
    V.coevaluation.hom.hom a = a •
      (equiv K V.toEquivariant (Module.Dual K V.toEquivariant) K).symm
        (coevaluationTensor K V.toEquivariant) :=
  (rfl)

/-- Transport Mathlib's coevaluation to the semilinear tensor product. -/
theorem coevaluation_hom_hom :
    letI := MulSemiringAction.compHom K S.rightHom
    V.coevaluation.hom.hom =
      (equiv K V.toEquivariant (Module.Dual K V.toEquivariant) K).symm.toLinearMap ∘ₗ
        _root_.coevaluation K V.toEquivariant := by
  let := MulSemiringAction.compHom K S.rightHom
  apply LinearMap.ext_ring
  -- The left side uses the bundled unit, whose scalar one is the field unit.
  erw [coevaluation_apply, one_smul, LinearMap.comp_apply,
    coevaluation_apply_one_eq_coevaluationTensor]
  rfl

end GroupExtension.GerbRep
