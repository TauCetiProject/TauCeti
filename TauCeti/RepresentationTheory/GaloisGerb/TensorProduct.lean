/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.LinearAlgebra.TensorProduct.SemilinearTensor
public import TauCeti.RepresentationTheory.GaloisGerb.Basic
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Tensor products of gerb representations

For two representations of the same extension with the same action on weights,
`GroupExtension.GerbRep.tensorProduct` combines the diagonal semilinear action with the
total grading. Its `tmul_mem_tensorProduct` lemma places a pure tensor of homogeneous
vectors in the sum of their weights. The lemma `tensorProduct_smul_tmul` computes the
action and `tensorProduct_induction_on` reduces additive predicates on a weight space
to homogeneous pure tensors and zero.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §2.
* `TauCeti.SemilinearTensor` and `TauCeti.InternalGrading.tensorProduct`.
-/

public section

open TauCeti SemilinearTensor

namespace GroupExtension.GerbRep

variable {F K X E : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {ρ : Representation ℤ (K ≃ₐ[F] K) X}
    (V : GerbRep S ρ) (W : GerbRep S ρ)

-- Expose the carrier so that downstream pure tensors have the diagonal action.
/-- The diagonal semilinear representation with weights added on pure tensors. -/
@[expose] noncomputable def tensorProduct : GerbRep S ρ := by
  letI := MulSemiringAction.compHom K S.rightHom
  refine ⟨EquivariantModuleCat.of K E (SemilinearTensor K V.toEquivariant W.toEquivariant),
    Module.Finite.equiv (equiv K V.toEquivariant W.toEquivariant K).symm,
    (V.grading.tensorProduct W.grading).map (equiv K _ _ K).symm, ?_, ?_⟩
  · intro n d z hz
    apply V.grading.map_tensorProduct_induction_on W.grading (equiv K _ _ K).symm
      (motive := fun a ↦ S.inl d • a = (d (.ofAdd n) : K) • a) hz
    · rintro p q rfl v hv w hw
      rw [equiv_symm_tmul, smul_tmul, V.inl_smul p d v hv, W.inl_smul q d w hw]
      rw [smul_tmul_left, tmul_smul, smul_smul]
      rw [ofAdd_add, map_mul, Units.val_mul]
    · simp
    · intro a b ha hb
      rw [smul_add, ha, hb, smul_add]
  · intro e n z hz
    let G := (V.grading.tensorProduct W.grading).map (equiv K _ _ K).symm
    let f := TauCeti.DistribMulAction.toSemilinearMap K
      (SemilinearTensor K V.toEquivariant W.toEquivariant) e
    have h : G.piece n ≤ (G.piece (ρ (S.rightHom e) n)).comap f := by
      refine V.grading.map_tensorProduct_piece_le_of_add_eq W.grading (equiv K _ _ K).symm ?_
      rintro p q rfl v hv w hw
      rw [Submodule.mem_comap, equiv_symm_tmul, map_add]
      simp only [f, TauCeti.DistribMulAction.toSemilinearMap_apply, smul_tmul]
      simpa only [equiv_symm_tmul] using
        V.grading.apply_tmul_mem_map_tensorProduct_piece W.grading (equiv K _ _ K).symm
          (V.smul_mem e p v hv) (W.smul_mem e q w hw)
    simpa only [Submodule.mem_comap, f, TauCeti.DistribMulAction.toSemilinearMap_apply] using h hz

/-- Each weight space is the transport of the total-degree piece to the diagonal action. -/
@[simp] theorem tensorProduct_grading :
    (V.tensorProduct W).grading =
      (V.grading.tensorProduct W.grading).map (equiv K _ _ K).symm :=
  (rfl)

/-- An extension element acts on both factors of a pure tensor. -/
@[simp] theorem tensorProduct_smul_tmul (e : E) (v : V.toEquivariant) (w : W.toEquivariant) :
    @HSMul.hSMul E (V.tensorProduct W).toEquivariant (V.tensorProduct W).toEquivariant
      _ e (tmul K v w) = tmul K (e • v) (e • w) := by
  let := MulSemiringAction.compHom K S.rightHom
  exact SemilinearTensor.smul_tmul K e v w

/-- A tensor of vectors of weights `p` and `q` has weight `p + q`. -/
theorem tmul_mem_tensorProduct {p q : X} {v : V.toEquivariant} {w : W.toEquivariant}
    (hv : v ∈ V.grading.piece p) (hw : w ∈ W.grading.piece q) :
    tmul K v w ∈ (V.tensorProduct W).grading.piece (p + q) := by
  have h := V.grading.apply_tmul_mem_map_tensorProduct_piece W.grading (equiv K _ _ K).symm hv hw
  rw [equiv_symm_tmul] at h
  rw [tensorProduct_grading]
  exact h

/-- Induction on a weight space of the tensor product using homogeneous pure tensors,
zero and addition. -/
@[elab_as_elim]
theorem tensorProduct_induction_on {n : X} {motive : (V.tensorProduct W).toEquivariant → Prop}
    {z : (V.tensorProduct W).toEquivariant} (hz : z ∈ (V.tensorProduct W).grading.piece n)
    (pure : ∀ p q, p + q = n → ∀ v ∈ V.grading.piece p, ∀ w ∈ W.grading.piece q,
      motive (tmul K v w))
    (zero : motive 0) (add : ∀ a b, motive a → motive b → motive (a + b)) : motive z := by
  rw [tensorProduct_grading] at hz
  refine V.grading.map_tensorProduct_induction_on W.grading (equiv K _ _ K).symm
    (motive := motive) hz ?_ zero add
  intro p q hpq v hv w hw
  rw [equiv_symm_tmul]
  exact pure p q hpq v hv w hw

end GroupExtension.GerbRep
