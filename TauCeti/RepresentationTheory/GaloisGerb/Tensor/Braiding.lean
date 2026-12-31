/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Category
public import TauCeti.RepresentationTheory.GaloisGerb.Tensor.Product

/-!
# Symmetry of the tensor product of gerb representations

`GroupExtension.GerbRep.braiding` lifts the symmetry of semilinear tensors.
For two representations of the same gerb with the same weight action,
`braiding_hom_tmul` interchanges pure tensor factors. This preserves total weight
because `q + p = p + q`. The inverse is the reverse swap (`braiding_inv`), so the
two swaps compose to the identity (`braiding_hom_comp_braiding_hom`).

The lemma `braiding_hom_hom_hom` identifies the underlying linear map, and
`braiding_inv_tmul` computes the inverse on pure tensors.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §2.
* `GroupExtension.GerbRep.tensorMap` was the model for the original grading proof.
* `TauCeti.InternalGrading.tensorProduct_piece_eq_map_comm` describes the swapped grading.
-/

public section

open CategoryTheory TauCeti SemilinearTensor

namespace GroupExtension.GerbRep

universe f k x e v w

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {ρ : Representation ℤ (K ≃ₐ[F] K) X}
    (V : GerbRep.{f, k, x, e, v} S ρ) (W : GerbRep.{f, k, x, e, w} S ρ)

/-- The forward map used for both directions of the symmetry. -/
private noncomputable def swapHom : V.tensorProduct W ⟶ W.tensorProduct V := by
  letI := MulSemiringAction.compHom K S.rightHom
  refine ⟨⟨(SemilinearTensor.comm K V.toEquivariant W.toEquivariant).toLinearMap,
    fun g z ↦ SemilinearTensor.comm_smul g z⟩, ?_⟩
  intro n z hz
  rw [tensorProduct_grading] at hz ⊢
  let x : SemilinearTensor K V.toEquivariant W.toEquivariant := z
  have hx := ((V.grading.tensorProduct W.grading).mem_map_piece_iff
    (equiv K V.toEquivariant W.toEquivariant K).symm n x).mp hz
  refine ((W.grading.tensorProduct V.grading).mem_map_piece_iff
    (equiv K W.toEquivariant V.toEquivariant K).symm n (SemilinearTensor.comm K _ _ x)).mpr ?_
  rw [LinearEquiv.symm_symm, equiv_comm, InternalGrading.tensorProduct_piece_eq_map_comm,
    InternalGrading.apply_mem_map_piece_iff]
  exact hx

/-- The two maps in the construction are mutually inverse. -/
private theorem swapHom_comp : swapHom V W ≫ swapHom W V = 𝟙 (V.tensorProduct W) := by
  let := MulSemiringAction.compHom K S.rightHom
  apply hom_ext
  apply EquivariantModuleCat.hom_ext
  rw [comp_hom, EquivariantModuleCat.comp_hom, id_hom, EquivariantModuleCat.id_hom]
  apply LinearMap.ext
  intro z
  apply (equiv K V.toEquivariant W.toEquivariant K).injective
  let x : SemilinearTensor K V.toEquivariant W.toEquivariant := z
  -- The composition has a bundled carrier, so expose both private arrows before rewriting.
  change equiv K _ _ K (SemilinearTensor.comm K _ _ (SemilinearTensor.comm K _ _ x)) =
    equiv K _ _ K x
  rw [equiv_comm, equiv_comm, TensorProduct.comm_comm]

/-- Swap the factors of the tensor product, preserving the grading and diagonal action. -/
noncomputable def braiding : V.tensorProduct W ≅ W.tensorProduct V where
  hom := swapHom V W
  inv := swapHom W V
  hom_inv_id := swapHom_comp V W
  inv_hom_id := swapHom_comp W V

/-- The underlying linear map of the braiding is the semilinear tensor symmetry. -/
theorem braiding_hom_hom_hom :
    letI := MulSemiringAction.compHom K S.rightHom
    (braiding V W).hom.hom.hom =
      (SemilinearTensor.comm K V.toEquivariant W.toEquivariant).toLinearMap :=
  (rfl)

/-- On a pure tensor the braiding interchanges the two vectors. -/
@[simp] theorem braiding_hom_tmul (u : V.toEquivariant) (y : W.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (braiding V W).hom.hom.hom (tmul K u y) = tmul K y u := by
  let := MulSemiringAction.compHom K S.rightHom
  rw [braiding_hom_hom_hom]
  exact SemilinearTensor.comm_tmul u y

-- Use this explicitly to preserve the normal form for Iso.hom_inv_id.
/-- The inverse braiding swaps the factors in the opposite order. -/
theorem braiding_inv : (braiding V W).inv = (braiding W V).hom := (rfl)

/-- On a pure tensor the inverse braiding interchanges the two vectors. -/
@[simp] theorem braiding_inv_tmul (y : W.toEquivariant) (u : V.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (braiding V W).inv.hom.hom (tmul K y u) = tmul K u y := by
  let := MulSemiringAction.compHom K S.rightHom
  rw [braiding_inv, braiding_hom_tmul]

/-- Swapping the factors twice gives the identity of the graded representation. -/
@[reassoc (attr := simp)] theorem braiding_hom_comp_braiding_hom :
    (braiding V W).hom ≫ (braiding W V).hom = 𝟙 (V.tensorProduct W) := by
  rw [← braiding_inv V W, Iso.hom_inv_id]

end GroupExtension.GerbRep
