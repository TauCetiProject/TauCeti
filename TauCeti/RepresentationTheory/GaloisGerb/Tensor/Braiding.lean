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

## References

* R. Kottwitz, *B(G) for all local and global fields*, §2.
* `TauCeti.SemilinearTensor.comm` and `GroupExtension.GerbRep.tensorProduct_induction_on`.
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
  let T := (SemilinearTensor.comm K V.toEquivariant W.toEquivariant).toLinearMap
  refine ⟨⟨T, fun g z ↦ SemilinearTensor.comm_smul g z⟩, ?_⟩
  intro n z hz
  let P := ((W.tensorProduct V).grading.piece n).comap T
  -- Inverse-image membership gives a submodule predicate for the induction.
  change z ∈ P
  apply V.tensorProduct_induction_on W (motive := fun t ↦ t ∈ P) hz
  · rintro p q rfl u hu y hy
    -- Expose the linear equivalence on the underlying tensor carrier.
    change SemilinearTensor.comm K _ _ (tmul K u y) ∈ (W.tensorProduct V).grading.piece (p + q)
    rw [SemilinearTensor.comm_tmul, add_comm p q]
    exact W.tmul_mem_tensorProduct V hy hu
  · exact P.zero_mem
  · exact fun _ _ ↦ P.add_mem

/-- The two maps in the construction are mutually inverse. -/
private theorem swapHom_comp : swapHom V W ≫ swapHom W V = 𝟙 (V.tensorProduct W) := by
  let := MulSemiringAction.compHom K S.rightHom
  apply hom_ext
  apply EquivariantModuleCat.hom_ext
  rw [comp_hom, EquivariantModuleCat.comp_hom, id_hom, EquivariantModuleCat.id_hom]
  apply SemilinearTensor.ext
  intro u y
  -- Unbundle both maps to use the pure tensor computation twice.
  change SemilinearTensor.comm K _ _ (SemilinearTensor.comm K _ _ (tmul K u y)) = tmul K u y
  rw [SemilinearTensor.comm_tmul, SemilinearTensor.comm_tmul]

/-- Swap the factors of the tensor product, preserving the grading and diagonal action. -/
noncomputable def braiding : V.tensorProduct W ≅ W.tensorProduct V where
  hom := swapHom V W
  inv := swapHom W V
  hom_inv_id := swapHom_comp V W
  inv_hom_id := swapHom_comp W V

/-- On a pure tensor the braiding interchanges the two vectors. -/
@[simp] theorem braiding_hom_tmul (u : V.toEquivariant) (y : W.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (braiding V W).hom.hom.hom (tmul K u y) = tmul K y u := by
  let := MulSemiringAction.compHom K S.rightHom
  exact SemilinearTensor.comm_tmul u y

-- Use this explicitly to preserve the normal form for Iso.hom_inv_id.
/-- The inverse braiding swaps the factors in the opposite order. -/
theorem braiding_inv : (braiding V W).inv = (braiding W V).hom := (rfl)

/-- Swapping the factors twice gives the identity of the graded representation. -/
@[reassoc (attr := simp)] theorem braiding_hom_comp_braiding_hom :
    (braiding V W).hom ≫ (braiding W V).hom = 𝟙 (V.tensorProduct W) := by
  rw [← braiding_inv V W, Iso.hom_inv_id]

end GroupExtension.GerbRep
