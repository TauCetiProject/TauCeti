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

The semilinear unitors preserve total weight because every nonzero scalar in the
tensor unit has weight zero. Their inverses insert the scalar one.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §2.
* `TauCeti.SemilinearTensor.lid` and `TauCeti.SemilinearTensor.rid`.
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

/-- Multiplication by the scalar in the left tensor factor, as a graded isomorphism. -/
noncomputable def leftUnitor : (tensorUnit S ρ).tensorProduct V ≅ V := by
  letI := MulSemiringAction.compHom K S.rightHom
  let u := lid K V.toEquivariant
  have he : ∀ (g : E) (y : V.toEquivariant), u.symm (g • y) = g • u.symm y := by
    intro g y
    apply u.injective
    exact (u.apply_symm_apply _).trans ((lid_smul g (u.symm y)).trans
      (congrArg (g • ·) (u.apply_symm_apply y))).symm
  refine ⟨⟨⟨u.toLinearMap, lid_smul (G := E) (L := K) (D := V.toEquivariant)⟩, ?_⟩,
    ⟨⟨u.symm.toLinearMap, he⟩, ?_⟩, ?_, ?_⟩
  · intro n z hz
    let T : ((tensorUnit S ρ).tensorProduct V).toEquivariant →ₗ[K] V.toEquivariant :=
      u.toLinearMap
    let P := (V.grading.piece n).comap T
    apply (tensorUnit S ρ).tensorProduct_induction_on V (motive := fun t ↦ t ∈ P) hz
    · rintro p q rfl a ha y hy
      -- Expose the linear unitor on a pure tensor in the inverse image.
      change lid K V.toEquivariant (tmul K (a : K) y) ∈ V.grading.piece (p + q)
      -- Compare scalar multiplication in K with the bundled tensor unit.
      let b : K := a
      have hb : p = 0 ∨ b = 0 := (InternalGrading.mem_concentrated_piece K K).mp ha
      refine (congrArg (fun t : V.toEquivariant ↦ t ∈ V.grading.piece (p + q))
        (lid_tmul (L := K) b y)).mpr ?_
      rcases hb with h | h
      · rw [h, zero_add]
        exact Submodule.smul_mem _ _ hy
      · rw [h, zero_smul]
        exact Submodule.zero_mem _
    · exact P.zero_mem
    · exact fun _ _ ↦ P.add_mem
  · intro n y hy
    have h : (1 : K) ∈ (tensorUnit S ρ).grading.piece 0 :=
      (InternalGrading.mem_concentrated_piece K K).mpr (Or.inl rfl)
    -- Compute the inverse on the underlying module before comparing weights.
    change (lid K V.toEquivariant).symm y ∈ ((tensorUnit S ρ).tensorProduct V).grading.piece n
    rw [lid_symm_apply]
    have ht := (tensorUnit S ρ).tmul_mem_tensorProduct V h hy
    rw [zero_add] at ht
    exact ht
  · apply hom_ext
    apply EquivariantModuleCat.hom_ext
    exact LinearMap.ext fun z ↦ u.symm_apply_apply z
  · apply hom_ext
    apply EquivariantModuleCat.hom_ext
    exact LinearMap.ext fun y ↦ u.apply_symm_apply y

/-- Evaluate the left unitor on a pure tensor. -/
@[simp] theorem leftUnitor_hom_tmul (a : K) (y : V.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (V.leftUnitor).hom.hom.hom (tmul K a y) = a • y := by
  let := MulSemiringAction.compHom K S.rightHom
  exact lid_tmul (L := K) a y

/-- The inverse inserts one on the left. -/
@[simp] theorem leftUnitor_inv_apply (y : V.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (V.leftUnitor).inv.hom.hom y = tmul K (1 : K) y := by
  let := MulSemiringAction.compHom K S.rightHom
  exact lid_symm_apply (L := K) y

/-- Multiplication by the scalar in the right tensor factor, as a graded isomorphism. -/
noncomputable def rightUnitor : V.tensorProduct (tensorUnit S ρ) ≅ V := by
  letI := MulSemiringAction.compHom K S.rightHom
  let u := rid K V.toEquivariant
  have he : ∀ (g : E) (y : V.toEquivariant), u.symm (g • y) = g • u.symm y := by
    intro g y
    apply u.injective
    exact (u.apply_symm_apply _).trans ((rid_smul g (u.symm y)).trans
      (congrArg (g • ·) (u.apply_symm_apply y))).symm
  refine ⟨⟨⟨u.toLinearMap, rid_smul (G := E) (L := K) (D := V.toEquivariant)⟩, ?_⟩,
    ⟨⟨u.symm.toLinearMap, he⟩, ?_⟩, ?_, ?_⟩
  · intro n z hz
    let T : (V.tensorProduct (tensorUnit S ρ)).toEquivariant →ₗ[K] V.toEquivariant :=
      u.toLinearMap
    let P := (V.grading.piece n).comap T
    apply V.tensorProduct_induction_on (tensorUnit S ρ) (motive := fun t ↦ t ∈ P) hz
    · rintro p q rfl y hy a ha
      -- Expose the linear unitor on a pure tensor in the inverse image.
      change rid K V.toEquivariant (tmul K y (a : K)) ∈ V.grading.piece (p + q)
      -- Compare scalar multiplication in K with the bundled tensor unit.
      let b : K := a
      have hb : q = 0 ∨ b = 0 := (InternalGrading.mem_concentrated_piece K K).mp ha
      refine (congrArg (fun t : V.toEquivariant ↦ t ∈ V.grading.piece (p + q))
        (rid_tmul (L := K) y b)).mpr ?_
      rcases hb with h | h
      · rw [h, add_zero]
        exact Submodule.smul_mem _ _ hy
      · rw [h, zero_smul]
        exact Submodule.zero_mem _
    · exact P.zero_mem
    · exact fun _ _ ↦ P.add_mem
  · intro n y hy
    have h : (1 : K) ∈ (tensorUnit S ρ).grading.piece 0 :=
      (InternalGrading.mem_concentrated_piece K K).mpr (Or.inl rfl)
    -- Compute the inverse on the underlying module before comparing weights.
    change (rid K V.toEquivariant).symm y ∈ (V.tensorProduct (tensorUnit S ρ)).grading.piece n
    rw [rid_symm_apply]
    have ht := V.tmul_mem_tensorProduct (tensorUnit S ρ) hy h
    rw [add_zero] at ht
    exact ht
  · apply hom_ext
    apply EquivariantModuleCat.hom_ext
    exact LinearMap.ext fun z ↦ u.symm_apply_apply z
  · apply hom_ext
    apply EquivariantModuleCat.hom_ext
    exact LinearMap.ext fun y ↦ u.apply_symm_apply y

/-- Evaluate the right unitor on a pure tensor. -/
@[simp] theorem rightUnitor_hom_tmul (a : K) (y : V.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (V.rightUnitor).hom.hom.hom (tmul K y a) = a • y := by
  let := MulSemiringAction.compHom K S.rightHom
  exact rid_tmul (L := K) y a

/-- The inverse inserts one on the right. -/
@[simp] theorem rightUnitor_inv_apply (y : V.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (V.rightUnitor).inv.hom.hom y = tmul K y (1 : K) := by
  let := MulSemiringAction.compHom K S.rightHom
  exact rid_symm_apply (L := K) y

end GroupExtension.GerbRep
