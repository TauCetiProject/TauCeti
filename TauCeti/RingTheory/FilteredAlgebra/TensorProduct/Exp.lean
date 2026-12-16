/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FilteredAlgebra.Exp.Map
public import TauCeti.RingTheory.FilteredAlgebra.TensorProduct.Basic

/-!
# Completed exponentials in completed tensor products

Over rational algebras, the completed tensor inclusions
`AlgFiltration.includeLeftCompletion` and `AlgFiltration.includeRightCompletion` commute with the
completed exponential of `TauCeti.RingTheory.FilteredAlgebra.Exp.Basic`; both are instances of the
naturality lemma `AlgFiltration.mapCompletion_completedExp`. Since the two inclusions have
commuting images, the completed square `exp x ⊗̂ exp x` is the exponential of
`1 ⊗̂ x + x ⊗̂ 1` (`AlgFiltration.completedTensor_completedExp_self`).
-/

public section

open scoped TensorProduct

namespace TauCeti.AlgFiltration

variable (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A] [Algebra ℚ A]
  (F : AlgFiltration A)

variable {B : Type*} [Ring B] [Algebra R B] (G : AlgFiltration B)

/-- The completed left tensor inclusion commutes with completed exponentials. -/
theorem includeLeftCompletion_completedExp (x : F.completionIdeal 1) :
    F.includeLeftCompletion R G (F.completedExp x) =
      (F.tensorProduct R G).completedExp
        ⟨F.includeLeftCompletion R G x,
          F.includeLeftCompletion_mem_completionIdeal R G x.property⟩ := by
  simp only [includeLeftCompletion_eq_mapCompletionₐ, ← AlgHom.coe_toRingHom,
    coe_mapCompletionₐ]
  exact F.mapCompletion_completedExp (F.tensorProduct R G) _ id monotone_id _
    (F.ideal_le_comap_includeLeft R G 1) x

/-- The completed right tensor inclusion commutes with completed exponentials. -/
theorem includeRightCompletion_completedExp [Algebra ℚ B] (y : G.completionIdeal 1) :
    F.includeRightCompletion R G (G.completedExp y) =
      (F.tensorProduct R G).completedExp
        ⟨F.includeRightCompletion R G y,
          F.includeRightCompletion_mem_completionIdeal R G y.property⟩ := by
  simp only [includeRightCompletion_eq_mapCompletionₐ, ← AlgHom.coe_toRingHom,
    coe_mapCompletionₐ]
  exact G.mapCompletion_completedExp (F.tensorProduct R G) _ id monotone_id _
    (F.ideal_le_comap_includeRight R G 1) y

/-- The completed square `exp x ⊗̂ exp x` is the exponential of `1 ⊗̂ x + x ⊗̂ 1`. -/
theorem completedTensor_completedExp_self (x : F.completionIdeal 1) :
    F.completedTensor R F (F.completedExp x) (F.completedExp x) =
      (F.tensorProduct R F).completedExp
        ⟨F.completedTensor R F 1 x + F.completedTensor R F x 1,
          Ideal.add_mem _
            (by simpa using F.includeRightCompletion_mem_completionIdeal R F x.property)
            (by simpa using F.includeLeftCompletion_mem_completionIdeal R F x.property)⟩ := by
  have hcomm := F.commute_includeLeftCompletion_includeRightCompletion R F
  have hsum := (F.tensorProduct R F).completedExp_add
    ⟨_, F.includeRightCompletion_mem_completionIdeal R F x.property⟩
    ⟨_, F.includeLeftCompletion_mem_completionIdeal R F x.property⟩ (hcomm x x).symm
  simp only [completedTensor_one_left, completedTensor_one_right]
  refine Eq.trans ?_ hsum.symm
  rw [← includeLeftCompletion_completedExp, ← includeRightCompletion_completedExp,
    completedTensor_apply, (hcomm _ _).eq]

end TauCeti.AlgFiltration
