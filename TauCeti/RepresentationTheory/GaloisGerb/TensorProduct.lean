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
vectors in the sum of their weights.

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

/-- A predicate closed under zero, addition and scalar multiplication holds on the transported
weight space if it holds on each homogeneous pure tensor of that total weight. -/
theorem tensorProduct_induction {n : X}
    {P : SemilinearTensor K V.toEquivariant W.toEquivariant → Prop}
    {z} (hz : z ∈ ((V.grading.tensorProduct W.grading).map
      (equiv K _ _ K).symm).piece n)
    (pure : ∀ p q, p + q = n → ∀ v ∈ V.grading.piece p, ∀ w ∈ W.grading.piece q,
      P (tmul K v w))
    (zero : P 0) (add : ∀ a b, P a → P b → P (a + b))
    (smul : ∀ (c : K) a, P a → P (c • a)) : P z := by
  let C : Submodule K (SemilinearTensor K V.toEquivariant W.toEquivariant) :=
    { carrier := {u | P u}
      zero_mem' := zero
      add_mem' := fun {a b} ↦ add a b
      smul_mem' := smul }
  suffices ((V.grading.tensorProduct W.grading).map (equiv K _ _ K).symm).piece n ≤ C from
    this hz
  rw [InternalGrading.map_piece, Submodule.map_le_iff_le_comap]
  refine V.grading.tensorProduct_piece_le_of_add_eq W.grading fun p q h v hv w hw ↦ ?_
  rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, equiv_symm_tmul]
  exact pure p q h v hv w hw

-- Expose the carrier so that downstream pure tensors have the diagonal action.
/-- The diagonal semilinear representation with weights added on pure tensors. -/
@[expose] noncomputable def tensorProduct : GerbRep S ρ := by
  letI := MulSemiringAction.compHom K S.rightHom
  refine ⟨EquivariantModuleCat.of K E (SemilinearTensor K V.toEquivariant W.toEquivariant),
    Module.Finite.equiv (equiv K V.toEquivariant W.toEquivariant K).symm,
    (V.grading.tensorProduct W.grading).map (equiv K _ _ K).symm, ?_, ?_⟩
  · intro n d z hz
    apply tensorProduct_induction V W (P := fun a ↦ S.inl d • a = (d (.ofAdd n) : K) • a) hz
    · rintro p q rfl v hv w hw
      rw [smul_tmul, V.inl_smul p d v hv, W.inl_smul q d w hw, smul_tmul_left, tmul_smul]
      rw [smul_smul, ofAdd_add, map_mul, Units.val_mul]
    · simp
    · intro a b ha hb
      rw [smul_add, ha, hb, smul_add]
    · intro c a ha
      rw [smul_distrib_smul, MulAction.compHom_smul_def S.rightHom, S.rightHom_inl]
      rw [one_smul, ha, smul_comm]
  · intro e n z hz
    let G := (V.grading.tensorProduct W.grading).map (equiv K _ _ K).symm
    apply tensorProduct_induction V W (P := fun a ↦
      e • a ∈ G.piece (ρ (S.rightHom e) n)) hz
    · rintro p q rfl v hv w hw
      dsimp only [G]
      rw [smul_tmul, map_add, InternalGrading.mem_map_piece_iff, LinearEquiv.symm_symm,
        equiv_tmul]
      exact V.grading.tmul_mem_tensorProduct W.grading (V.smul_mem e p v hv)
        (W.smul_mem e q w hw)
    · simp
    · intro a b ha hb
      rw [smul_add]
      exact add_mem ha hb
    · intro c a ha
      rw [smul_distrib_smul]
      exact Submodule.smul_mem _ _ ha

/-- Each weight space is the transport of the total-degree piece to the diagonal action. -/
@[simp] theorem tensorProduct_grading :
    (V.tensorProduct W).grading =
      (V.grading.tensorProduct W.grading).map (equiv K _ _ K).symm :=
  (rfl)

/-- A tensor of vectors of weights `p` and `q` has weight `p + q`. -/
theorem tmul_mem_tensorProduct {p q : X} {v : V.toEquivariant} {w : W.toEquivariant}
    (hv : v ∈ V.grading.piece p) (hw : w ∈ W.grading.piece q) :
    tmul K v w ∈ (V.tensorProduct W).grading.piece (p + q) := by
  have h := (V.grading.tensorProduct W.grading).mem_map_piece_iff
    (equiv K _ _ K).symm (p + q) (tmul K v w)
  rw [LinearEquiv.symm_symm, equiv_tmul] at h
  rw [tensorProduct_grading]
  exact h.mpr (V.grading.tmul_mem_tensorProduct W.grading hv hw)

end GroupExtension.GerbRep
