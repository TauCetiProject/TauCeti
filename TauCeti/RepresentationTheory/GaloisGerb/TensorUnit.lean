/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Concentrated
public import TauCeti.RepresentationTheory.GaloisGerb.Basic

/-!
# The tensor unit for gerb representations

For an extension with commutative band and an action on its weights,
`GroupExtension.GerbRep.tensorUnit` is the coefficient field in weight zero.
The formulas `tensorUnit_grading` and `tensorUnit_smul` describe the grading
and the action through the quotient.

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

end GroupExtension.GerbRep
