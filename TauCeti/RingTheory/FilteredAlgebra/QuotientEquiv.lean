/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.FilteredAlgebra.Completion

/-!
# Completion equivalences from quotient equivalences

An equivalence of the finite quotient systems induces an equivalence of their
filtered completions.
-/

public section

namespace TauCeti.AlgFiltration

variable {A B : Type*} [Ring A] [Ring B] (F : AlgFiltration A) (G : AlgFiltration B)
  (e : ∀ n : ℕ, (A ⧸ F.ideal (n + 1)) ≃+* (B ⧸ G.ideal (n + 1)))

variable (he : ∀ ⦃i j : ℕ⦄ (h : i ≤ j) (a : A ⧸ F.ideal (j + 1)),
  Ideal.Quotient.factor (G.antitone (Nat.succ_le_succ h)) (e j a) = e i
    (Ideal.Quotient.factor (F.antitone (Nat.succ_le_succ h)) a))

/-- The map of filtered completions induced by a commuting family of quotient equivalences. -/
noncomputable def mapCompletionOfQuotientEquiv : F.completion →+* G.completion :=
  G.lift (fun n ↦ (e n).toRingHom.comp (F.projection n)) (by
    intro i j h
    apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [he h, F.factor_projection h])

/-- The map induced by quotient equivalences acts on each projection by that equivalence. -/
@[simp]
theorem projection_mapCompletionOfQuotientEquiv (n : ℕ) (a : F.completion) :
    G.projection n (F.mapCompletionOfQuotientEquiv G e he a) = e n (F.projection n a) := by
  simp [mapCompletionOfQuotientEquiv]

/-- A commuting family of equivalences of the finite quotients induces a ring equivalence
of the filtered completions. -/
noncomputable def completionEquivOfQuotientEquiv : F.completion ≃+* G.completion := by
  have he' ⦃i j : ℕ⦄ (h : i ≤ j) (b : B ⧸ G.ideal (j + 1)) :
      Ideal.Quotient.factor (F.antitone (Nat.succ_le_succ h)) ((e j).symm b) = (e i).symm
        (Ideal.Quotient.factor (G.antitone (Nat.succ_le_succ h)) b) := by
    apply (e i).injective
    rw [← he h, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  refine
    { F.mapCompletionOfQuotientEquiv G e he with
      invFun := G.mapCompletionOfQuotientEquiv F (fun i ↦ (e i).symm) (fun _ _ h a ↦ he' h a)
      left_inv := fun a ↦ F.completion_ext (fun n ↦ by simp)
      right_inv := fun b ↦ G.completion_ext (fun n ↦ by simp) }

/-- A quotient-system equivalence acts on each projection by the specified finite equivalence. -/
@[simp]
theorem projection_completionEquivOfQuotientEquiv (n : ℕ) (a : F.completion) :
    G.projection n (F.completionEquivOfQuotientEquiv G e he a) = e n (F.projection n a) :=
  projection_mapCompletionOfQuotientEquiv F G e he n a

end TauCeti.AlgFiltration
