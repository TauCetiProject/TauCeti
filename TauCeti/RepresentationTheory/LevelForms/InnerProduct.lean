/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.RepresentationTheory.LevelForms.Basic

/-!
# The unweighted class-sum inner product of level forms

Evaluation at double coset representatives embeds the space of level forms in the Euclidean
product of the coefficient spaces. The induced inner product sums the coefficient pairings once
per class. This is the class-sum normalization at levels with trivial stabilizers, used in the
target lattice of `New.Data.targetLattice` in lsernau/grh-lean, revision `72fead1`,
`grh/src/New/Reduction/IntegralTargetForms.lean`.
-/

public section

open scoped InnerProductSpace

namespace Representation

variable {G : Type*} [Group G] {J : Subgroup G}

section Evaluation

variable {R M : Type*} [CommSemiring R] [AddCommGroup M] [Module R M]
  (ρ : Representation R Jᵐᵒᵖ M) (Γ : Subgroup G) (c : DoubleCoset.Quotient (Γ : Set G) J → G)

/-- Evaluation of level forms into the Euclidean product for the chosen class points. -/
def levelFormsClassSumEval : ρ.levelForms Γ →ₗ[R]
    PiLp 2 (fun _ : DoubleCoset.Quotient (Γ : Set G) J ↦ M) :=
  (WithLp.linearEquiv 2 R _).symm.toLinearMap.comp
    (LinearMap.pi fun q ↦ (LinearMap.proj (c q)).comp (ρ.levelForms Γ).subtype)

/-- Each component of the Euclidean evaluation is the value at the corresponding point. -/
@[simp] theorem levelFormsClassSumEval_apply (f : ρ.levelForms Γ)
    (q : DoubleCoset.Quotient (Γ : Set G) J) :
    ρ.levelFormsClassSumEval Γ c f q = (f : G → M) (c q) := (rfl)

end Evaluation

variable {𝕜 M : Type*} [RCLike 𝕜] [NormedAddCommGroup M] [InnerProductSpace 𝕜 M]
  (ρ : Representation 𝕜 Jᵐᵒᵖ M) (Γ : Subgroup G)
  [Fintype (DoubleCoset.Quotient (Γ : Set G) J)] (c : DoubleCoset.Quotient (Γ : Set G) J → G)

/-- The norm on level forms obtained by taking the Euclidean norm of their values at double
coset representatives. Supplied explicitly so it does not compete with other normalizations. -/
noncomputable abbrev levelFormsClassSumNormedAddCommGroup
    (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q) : NormedAddCommGroup (ρ.levelForms Γ) :=
  NormedAddCommGroup.induced _ _ (ρ.levelFormsClassSumEval Γ c)
    (fun f g h ↦ levelForms_ext c hc fun q ↦
      by simpa only [levelFormsClassSumEval_apply] using
        congrArg (fun v : PiLp 2 (fun _ : DoubleCoset.Quotient (Γ : Set G) J ↦ M) ↦ v q) h)

/-- The unweighted class-sum inner product on level forms. Use it with
`levelFormsClassSumNormedAddCommGroup` at the same choice of representatives. -/
noncomputable abbrev levelFormsClassSumInnerProductSpace
    (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q) :
    letI := ρ.levelFormsClassSumNormedAddCommGroup Γ c hc
    InnerProductSpace 𝕜 (ρ.levelForms Γ) :=
  InnerProductSpace.induced (ρ.levelFormsClassSumEval Γ c)

/-- The unweighted class-sum pairing is the sum of coefficient pairings at representatives. -/
@[simp] theorem levelFormsClassSum_inner (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)
    (f g : ρ.levelForms Γ) :
    letI := ρ.levelFormsClassSumNormedAddCommGroup Γ c hc
    letI := ρ.levelFormsClassSumInnerProductSpace Γ c hc
    ⟪f, g⟫_𝕜 = ∑ q, ⟪(f : G → M) (c q), (g : G → M) (c q)⟫_𝕜 := by
  rw [inner_induced_eq f g (ρ.levelFormsClassSumEval Γ c), PiLp.inner_apply]
  simp only [levelFormsClassSumEval_apply]

/-- When the level acts by isometries, the class-sum pairing is independent of the choice of
representatives. Only the right coefficient action matters, since level forms are left invariant. -/
theorem levelFormsClassSum_inner_eq (hc : ∀ q, DoubleCoset.mk Γ J (c q) = q)
    (c' : DoubleCoset.Quotient (Γ : Set G) J → G)
    (hc' : ∀ q, DoubleCoset.mk Γ J (c' q) = q)
    (hρ : ∀ (u : Jᵐᵒᵖ) (x y : M), ⟪ρ u x, ρ u y⟫_𝕜 = ⟪x, y⟫_𝕜)
    (f g : ρ.levelForms Γ) :
    (letI := ρ.levelFormsClassSumNormedAddCommGroup Γ c hc
     letI := ρ.levelFormsClassSumInnerProductSpace Γ c hc
     ⟪f, g⟫_𝕜) =
    (letI := ρ.levelFormsClassSumNormedAddCommGroup Γ c' hc'
     letI := ρ.levelFormsClassSumInnerProductSpace Γ c' hc'
     ⟪f, g⟫_𝕜) := by
  simp only [levelFormsClassSum_inner]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  obtain ⟨γ, hγ, u, hu, heq⟩ := DoubleCoset.eq.mp ((hc' q).trans (hc q).symm)
  rw [heq, levelForms_apply_mul_right f (⟨u, hu⟩ : J),
    levelForms_apply_mul_right g (⟨u, hu⟩ : J), levelForms_apply_mul_left f hγ,
    levelForms_apply_mul_left g hγ, hρ]

end Representation
