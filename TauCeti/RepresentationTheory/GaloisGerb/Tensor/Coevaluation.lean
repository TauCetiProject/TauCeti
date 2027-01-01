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
import TauCeti.Algebra.Module.GradedModule.Dual.Coevaluation
import TauCeti.LinearAlgebra.TensorProduct.Coevaluation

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

/-- The weight-preserving equivariant coevaluation of a gerb representation. -/
def coevaluation : tensorUnit S ρ ⟶ V.tensorProduct V.dual := by
  letI := MulSemiringAction.compHom K S.rightHom
  let t : (V.tensorProduct V.dual).toEquivariant :=
    (equiv K V.toEquivariant (Module.Dual K V.toEquivariant) K).symm
        (coevaluationTensor K V.toEquivariant)
  refine ⟨⟨LinearMap.toSpanSingleton K _ t, ?_⟩, ?_⟩
  · intro g a
    have ht : g • t = t := by
      let : DistribMulAction E (Module.Dual K V.toEquivariant) :=
        inferInstanceAs (DistribMulAction E V.dual.toEquivariant)
      let : SMulDistribClass E K (Module.Dual K V.toEquivariant) :=
        inferInstanceAs (SMulDistribClass E K V.dual.toEquivariant)
      exact SemilinearTensor.smul_equiv_symm_coevaluationTensor
        (L := K) (M := V.toEquivariant) g (V.dual_smul_apply g)
    let c : K := a
    -- The tensor unit has carrier K and the quotient action on scalars.
    change (g • c) • t = g • (c • t)
    rw [smul_distrib_smul, ht]
  · intro i a ha
    rcases (InternalGrading.mem_concentrated_piece K K).mp ha with rfl | rfl
    · let c : K := a
      apply ((V.tensorProduct V.dual).grading.piece 0).smul_mem c
      rw [tensorProduct_grading]
      exact ((V.grading.tensorProduct V.dual.grading).apply_mem_map_piece_iff
        (equiv K V.toEquivariant V.dual.toEquivariant K).symm 0 _).mpr
          V.grading.coevaluationTensor_mem_tensorProduct_dual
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
