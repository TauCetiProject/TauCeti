/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Category
public import TauCeti.RepresentationTheory.GaloisGerb.Tensor.Product

/-!
# The associator for gerb representations

For three representations of the same extension with the same action on weights,
`GroupExtension.GerbRep.associator` changes the parentheses in the tensor product.
The lemmas `associator_hom_tmul` and `associator_inv_tmul` compute both directions
on pure tensors for use in the monoidal coherence laws.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §2.
* `TauCeti.SemilinearTensor.assoc` and `GroupExtension.GerbRep.tensorProduct_induction_on`.
* `Function.Semiconj.inverse_left` and `LinearMap.IsHomogeneous.linearEquiv_symm`.
-/

public section

open CategoryTheory TauCeti SemilinearTensor

namespace GroupExtension.GerbRep

universe f k x e u v w

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {ρ : Representation ℤ (K ≃ₐ[F] K) X}
    (U : GerbRep.{f, k, x, e, u} S ρ) (V : GerbRep.{f, k, x, e, v} S ρ)
    (W : GerbRep.{f, k, x, e, w} S ρ)

/-- Reassociate three gerb representations, preserving the action and each weight space. -/
noncomputable def associator :
    (U.tensorProduct V).tensorProduct W ≅ U.tensorProduct (V.tensorProduct W) := by
  letI := MulSemiringAction.compHom K S.rightHom
  let a : ((U.tensorProduct V).tensorProduct W).toEquivariant ≃ₗ[K]
      (U.tensorProduct (V.tensorProduct W)).toEquivariant :=
    SemilinearTensor.assoc K U.toEquivariant V.toEquivariant W.toEquivariant
  have he (g : E) : Function.Semiconj a (g • ·) (g • ·) :=
    fun z ↦ SemilinearTensor.assoc_smul (L := K) g z
  -- One degree-zero proof supplies both directions of the same linear equivalence.
  have h : LinearMap.IsHomogeneous a.toLinearMap
      ((U.tensorProduct V).tensorProduct W).grading.piece
      (U.tensorProduct (V.tensorProduct W)).grading.piece 0 := by
    apply LinearMap.isHomogeneous_def.2
    intro n z hz
    rw [add_zero]
    let P := (U.tensorProduct (V.tensorProduct W)).grading.piece
    let Q := fun j ↦ (P j).comap a.toLinearMap
    apply (U.tensorProduct V).tensorProduct_induction_on W (motive := fun t ↦ t ∈ Q n) hz
    · rintro s r rfl y hy w hw
      apply U.tensorProduct_induction_on V (motive := fun t ↦ tmul K t w ∈ Q (s + r)) hy
      · rintro p q rfl u hu v hv
        rw [add_assoc]
        exact (congrArg (fun t ↦ t ∈ P (p + (q + r)))
          (assoc_tmul (L := K) u v w)).mpr
          (U.tmul_mem_tensorProduct (V.tensorProduct W) hu (V.tmul_mem_tensorProduct W hv hw))
      · rw [zero_tmul]
        exact (Q _).zero_mem
      · intro b c hb hc
        rw [add_tmul]
        exact (Q _).add_mem hb hc
    · exact (Q n).zero_mem
    · exact fun _ _ ↦ (Q n).add_mem
  -- Keep the underlying linear maps explicit so both pure tensor formulas compute.
  refine ⟨⟨⟨a.toLinearMap, he⟩, ?_⟩,
    ⟨⟨a.symm.toLinearMap, fun g ↦ (he g).inverse_left a.symm_apply_apply a.apply_symm_apply⟩, ?_⟩,
    hom_ext (EquivariantModuleCat.hom_ext (LinearMap.ext a.symm_apply_apply)),
    hom_ext (EquivariantModuleCat.hom_ext (LinearMap.ext a.apply_symm_apply))⟩
  · intro n z hz
    have hm := h.map_mem hz
    rw [add_zero] at hm
    exact hm
  · intro n z hz
    have hm := h.linearEquiv_symm.map_mem hz
    rw [add_zero] at hm
    exact hm

/-- The forward associator moves the parentheses to the right. -/
@[simp] theorem associator_hom_tmul (u : U.toEquivariant) (v : V.toEquivariant)
    (w : W.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (associator U V W).hom.hom.hom (tmul K (tmul K u v) w) = tmul K u (tmul K v w) := by
  let := MulSemiringAction.compHom K S.rightHom
  exact SemilinearTensor.assoc_tmul (L := K) u v w

/-- The inverse associator moves the parentheses to the left. -/
@[simp] theorem associator_inv_tmul (u : U.toEquivariant) (v : V.toEquivariant)
    (w : W.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (associator U V W).inv.hom.hom (tmul K u (tmul K v w)) = tmul K (tmul K u v) w := by
  let := MulSemiringAction.compHom K S.rightHom
  exact SemilinearTensor.assoc_symm_tmul (L := K) u v w

end GroupExtension.GerbRep
