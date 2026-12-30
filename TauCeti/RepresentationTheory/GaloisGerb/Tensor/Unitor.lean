/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Category
public import TauCeti.RepresentationTheory.GaloisGerb.Tensor.Product
public import TauCeti.RepresentationTheory.GaloisGerb.Tensor.Unit

/-!
# Unit isomorphisms for tensor products of gerb representations

The inverse unitors insert one in weight zero. Homogeneity of the inverse
linear equivalence then gives weight preservation in the forward direction.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §2.
* `TauCeti.SemilinearTensor.lid` and `TauCeti.SemilinearTensor.rid`.
* `EquivariantModuleCat.isoMk` and `LinearMap.IsHomogeneous.linearEquiv_symm`.
-/

public section

open CategoryTheory TauCeti SemilinearTensor

namespace GroupExtension.GerbRep

universe f k x e v

variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {ρ : Representation ℤ (K ≃ₐ[F] K) X}
    (V : GerbRep.{f, k, x, e, max k v} S ρ)

/-- Lift an equivariant equivalence whose inverse preserves weights. -/
private noncomputable def gradedIsoOfSymm {A B : GerbRep.{f, k, x, e, v} S ρ} :
    letI := MulSemiringAction.compHom K S.rightHom
    ∀ u : A.toEquivariant ≃ₗ[K] B.toEquivariant,
      (∀ (g : E) (x : A.toEquivariant), u (g • x) = g • u x) →
      LinearMap.IsHomogeneous u.symm.toLinearMap B.grading.piece A.grading.piece 0 → (A ≅ B) := by
  letI := MulSemiringAction.compHom K S.rightHom
  intro u hu h
  let i := EquivariantModuleCat.isoMk (X := A.toEquivariant) (Y := B.toEquivariant) u hu
  refine ⟨⟨i.hom, ?_⟩, ⟨i.inv, ?_⟩, hom_ext i.hom_inv_id, hom_ext i.inv_hom_id⟩
  · intro n z hz
    dsimp only [i]
    rw [EquivariantModuleCat.isoMk_hom_hom]
    have hm := h.linearEquiv_symm.map_mem hz
    rw [add_zero] at hm
    exact hm
  · intro n z hz
    dsimp only [i]
    rw [EquivariantModuleCat.isoMk_inv_hom]
    have hm := h.map_mem hz
    rw [add_zero] at hm
    exact hm

/-- Multiplication by the scalar in the left tensor factor, as a graded isomorphism. -/
noncomputable def leftUnitor : (tensorUnit S ρ).tensorProduct V ≅ V := by
  letI := MulSemiringAction.compHom K S.rightHom
  refine gradedIsoOfSymm (A := (tensorUnit S ρ).tensorProduct V) (B := V)
    (lid K V.toEquivariant) (fun g z ↦ lid_smul (L := K) g z) ?_
  apply LinearMap.isHomogeneous_def.2
  intro n y hy
  rw [add_zero]
  have h : (1 : K) ∈ (tensorUnit S ρ).grading.piece 0 :=
    (InternalGrading.mem_concentrated_piece K K).mpr (Or.inl rfl)
  have ht := (tensorUnit S ρ).tmul_mem_tensorProduct V h hy
  rw [zero_add] at ht
  exact (congrArg (fun z ↦ z ∈ ((tensorUnit S ρ).tensorProduct V).grading.piece n)
    (lid_symm_apply (L := K) y)).mpr ht

/-- Evaluate the left unitor on a pure tensor. -/
@[simp] theorem leftUnitor_hom_tmul (a : K) (y : V.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (V.leftUnitor).hom.hom.hom (tmul K a y) = a • y := by
  let := MulSemiringAction.compHom K S.rightHom
  dsimp only [leftUnitor, gradedIsoOfSymm]
  -- Match the bundled tensor carrier with the semilinear tensor in the action proof.
  erw [EquivariantModuleCat.isoMk_hom_hom]
  exact lid_tmul (L := K) a y

/-- The inverse inserts one on the left. -/
@[simp] theorem leftUnitor_inv_apply (y : V.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (V.leftUnitor).inv.hom.hom y = tmul K (1 : K) y := by
  let := MulSemiringAction.compHom K S.rightHom
  dsimp only [leftUnitor, gradedIsoOfSymm]
  -- Match the bundled tensor carrier with the semilinear tensor in the action proof.
  erw [EquivariantModuleCat.isoMk_inv_hom]
  exact lid_symm_apply (L := K) y

/-- Multiplication by the scalar in the right tensor factor, as a graded isomorphism. -/
noncomputable def rightUnitor : V.tensorProduct (tensorUnit S ρ) ≅ V := by
  letI := MulSemiringAction.compHom K S.rightHom
  refine gradedIsoOfSymm (A := V.tensorProduct (tensorUnit S ρ)) (B := V)
    (rid K V.toEquivariant) (fun g z ↦ rid_smul (L := K) g z) ?_
  apply LinearMap.isHomogeneous_def.2
  intro n y hy
  rw [add_zero]
  have h : (1 : K) ∈ (tensorUnit S ρ).grading.piece 0 :=
    (InternalGrading.mem_concentrated_piece K K).mpr (Or.inl rfl)
  have ht := V.tmul_mem_tensorProduct (tensorUnit S ρ) hy h
  rw [add_zero] at ht
  exact (congrArg (fun z ↦ z ∈ (V.tensorProduct (tensorUnit S ρ)).grading.piece n)
    (rid_symm_apply (L := K) y)).mpr ht

/-- Evaluate the right unitor on a pure tensor. -/
@[simp] theorem rightUnitor_hom_tmul (a : K) (y : V.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (V.rightUnitor).hom.hom.hom (tmul K y a) = a • y := by
  let := MulSemiringAction.compHom K S.rightHom
  dsimp only [rightUnitor, gradedIsoOfSymm]
  -- Match the bundled tensor carrier with the semilinear tensor in the action proof.
  erw [EquivariantModuleCat.isoMk_hom_hom]
  exact rid_tmul (L := K) y a

/-- The inverse inserts one on the right. -/
@[simp] theorem rightUnitor_inv_apply (y : V.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (V.rightUnitor).inv.hom.hom y = tmul K y (1 : K) := by
  let := MulSemiringAction.compHom K S.rightHom
  dsimp only [rightUnitor, gradedIsoOfSymm]
  -- Match the bundled tensor carrier with the semilinear tensor in the action proof.
  erw [EquivariantModuleCat.isoMk_inv_hom]
  exact rid_symm_apply (L := K) y

end GroupExtension.GerbRep
