/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Category
public import TauCeti.RepresentationTheory.GaloisGerb.Tensor.Product

/-!
# Tensor products of morphisms of gerb representations

For two morphisms over the same extension and action on weights,
`GroupExtension.GerbRep.tensorMap` applies the maps separately on pure tensors.
It preserves the total weight because each map preserves the weight of its factor.
The identity and composition laws hold in both variables simultaneously.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §2.
* `TauCeti.SemilinearTensor.map` and `GroupExtension.GerbRep.tensorProduct_induction_on`.
-/

public section

open CategoryTheory TauCeti SemilinearTensor

namespace GroupExtension.GerbRep

universe f k x e v w

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {ρ : Representation ℤ (K ≃ₐ[F] K) X}
    {V V' V'' : GerbRep.{f, k, x, e, v} S ρ}
    {W W' W'' : GerbRep.{f, k, x, e, w} S ρ}

/-- Tensor two weight-preserving equivariant maps using the diagonal action. -/
noncomputable def tensorMap (a : V ⟶ V') (b : W ⟶ W') :
    V.tensorProduct W ⟶ V'.tensorProduct W' := by
  letI := MulSemiringAction.compHom K S.rightHom
  refine ⟨⟨SemilinearTensor.map K a.hom.hom b.hom.hom,
    SemilinearTensor.map_smul K a.hom.comm b.hom.comm⟩, ?_⟩
  intro n z hz
  let T : (V.tensorProduct W).toEquivariant →ₗ[K] (V'.tensorProduct W').toEquivariant :=
    SemilinearTensor.map K a.hom.hom b.hom.hom
  let P := ((V'.tensorProduct W').grading.piece n).comap T
  -- Membership in the inverse image gives the induction predicate its submodule structure.
  change z ∈ P
  apply V.tensorProduct_induction_on W
    (motive := fun t ↦ t ∈ P) hz
  · rintro p q rfl u hu y hy
    -- Expose inverse-image membership with the tensor carrier for the pure tensor rewrite.
    change SemilinearTensor.map K a.hom.hom b.hom.hom (tmul K u y) ∈
      (V'.tensorProduct W').grading.piece (p + q)
    rw [SemilinearTensor.map_tmul]
    exact V'.tmul_mem_tensorProduct W' (a.mapsTo p hu) (b.mapsTo q hy)
  · exact P.zero_mem
  · exact fun _ _ ↦ P.add_mem

/-- The underlying linear map is the tensor product of the two linear maps. -/
theorem tensorMap_hom_hom (a : V ⟶ V') (b : W ⟶ W') :
    letI := MulSemiringAction.compHom K S.rightHom
    (tensorMap a b).hom.hom = SemilinearTensor.map K a.hom.hom b.hom.hom :=
  (rfl)

/-- The tensor morphism acts separately on the factors of a pure tensor. -/
@[simp] theorem tensorMap_tmul (a : V ⟶ V') (b : W ⟶ W')
    (u : V.toEquivariant) (y : W.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (tensorMap a b).hom.hom (tmul K u y) = tmul K (a.hom.hom u) (b.hom.hom y) := by
  let := MulSemiringAction.compHom K S.rightHom
  exact SemilinearTensor.map_tmul K a.hom.hom b.hom.hom u y

/-- Tensoring identities gives the identity of the tensor product. -/
@[simp] theorem tensorMap_id (V : GerbRep.{f, k, x, e, v} S ρ)
    (W : GerbRep.{f, k, x, e, w} S ρ) :
    tensorMap (𝟙 V) (𝟙 W) = 𝟙 (V.tensorProduct W) := by
  let := MulSemiringAction.compHom K S.rightHom
  apply hom_ext
  apply EquivariantModuleCat.hom_ext
  simp only [tensorMap_hom_hom, id_hom, EquivariantModuleCat.id_hom, SemilinearTensor.map_id]
  -- The two identities use the bundled carrier and its underlying semilinear tensor.
  rfl

/-- Tensoring composites agrees with composing tensor morphisms. -/
theorem tensorMap_comp (a : V ⟶ V') (b : W ⟶ W') (c : V' ⟶ V'') (d : W' ⟶ W'') :
    tensorMap (a ≫ c) (b ≫ d) = tensorMap a b ≫ tensorMap c d := by
  let := MulSemiringAction.compHom K S.rightHom
  apply hom_ext
  apply EquivariantModuleCat.hom_ext
  simp only [tensorMap_hom_hom, comp_hom, EquivariantModuleCat.comp_hom,
    SemilinearTensor.map_comp]
  -- The middle object of the composite is the bundled tensor product.
  rfl

end GroupExtension.GerbRep
