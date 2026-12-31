/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Invariant.Defs
public import TauCeti.Algebra.Module.GradedModule.Concentrated
public import TauCeti.RepresentationTheory.GaloisGerb.Linear
import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# The tensor unit for gerb representations

For an extension with commutative band and an action on its weights,
`GroupExtension.GerbRep.tensorUnit` is the coefficient field in weight zero.
The formulas `tensorUnit_grading` and `tensorUnit_smul` describe the grading
and the action through the quotient. If the fixed field of the automorphisms
of `K` over `F` is `F`, `GroupExtension.GerbRep.bijective_algebraMap_end_tensorUnit`
identifies the endomorphism algebra of this unit with `F`.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §2.
* `TauCeti.InternalGrading.concentrated` and `MulSemiringAction.compHom`.
-/

public section

open TauCeti

namespace GroupExtension.GerbRep

variable {F K X E : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    (S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K))
    [DecidableEq X] (ρ : Representation ℤ (K ≃ₐ[F] K) X)

-- Expose the carrier so that the action formula can evaluate field automorphisms on vectors.
/-- The coefficient field in weight zero with the action through the quotient of the extension. -/
@[expose] noncomputable def tensorUnit : GerbRep S ρ := by
  letI := MulSemiringAction.compHom K S.rightHom
  refine ⟨EquivariantModuleCat.of K E K, inferInstance,
    InternalGrading.concentrated K K (0 : X), ?_, ?_⟩
  · intro x d a ha
    rcases (InternalGrading.mem_concentrated_piece K K).mp ha with rfl | rfl
    · rw [MulAction.compHom_smul_def S.rightHom, S.rightHom_inl, one_smul]
      simp
    · simp
  · intro e x a ha
    apply (InternalGrading.mem_concentrated_piece K K).mpr
    rcases (InternalGrading.mem_concentrated_piece K K).mp ha with rfl | rfl
    · exact Or.inl (map_zero _)
    · exact Or.inr (smul_zero e)

/-- The grading of the unit is concentrated in weight zero. -/
@[simp] theorem tensorUnit_grading :
    (tensorUnit S ρ).grading = InternalGrading.concentrated K K (0 : X) :=
  (rfl)

/-- An extension element acts on the unit by the corresponding field automorphism. -/
@[simp] theorem tensorUnit_smul (e : E) (a : (tensorUnit S ρ).toEquivariant) :
    e • a = S.rightHom e (a : K) :=
  (MulAction.compHom_smul_def (G := K) S.rightHom e a).trans
    (AlgEquiv.smul_def (S.rightHom e) a)

open CategoryTheory

/-- If every element of `K` fixed by all `F`-automorphisms comes from `F`, the scalar map
from `F` to the endomorphism algebra of the tensor unit is bijective. -/
theorem bijective_algebraMap_end_tensorUnit [Algebra.IsInvariant F K (K ≃ₐ[F] K)] :
    Function.Bijective (algebraMap F (End (tensorUnit S ρ))) := by
  let := MulSemiringAction.compHom K S.rightHom
  let ev (f : End (tensorUnit S ρ)) : K := f.asHom.hom.hom (1 : K)
  have he (a : F) : ev (algebraMap F (End (tensorUnit S ρ)) a) = algebraMap F K a := by
    let : SMulCommClass E F K := SMul.comp.smulCommClass S.rightHom
    unfold ev
    rw [End.algebraMap_asHom, smul_hom, id_hom]
    refine (EquivariantModuleCat.smul_hom_apply a (𝟙 (tensorUnit S ρ).toEquivariant)
      (1 : K)).trans ?_
    rw [EquivariantModuleCat.id_hom]
    -- The unit carrier reduces to K, so the identity at one is one and scalar action is product.
    exact mul_one (algebraMap F K a)
  constructor
  · intro a b h
    apply (algebraMap F K).injective
    rw [← he, ← he, h]
  · intro f
    have fixed (σ : K ≃ₐ[F] K) : σ • ev f = ev f := by
      obtain ⟨e, rfl⟩ := S.rightHom_surjective σ
      have h := (f.asHom.hom.comm e (1 : K)).symm
      rw [tensorUnit_smul S ρ e (1 : K), map_one, tensorUnit_smul] at h
      exact (AlgEquiv.smul_def (S.rightHom e) (ev f)).trans h
    obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := F) (ev f) fixed
    refine ⟨a, End.ext (hom_ext (EquivariantModuleCat.hom_ext ?_))⟩
    exact LinearMap.ext_ring ((he a).trans ha)

end GroupExtension.GerbRep
