/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.Realification.Fibre
public import TauCeti.Topology.VectorBundle.Section.Basic
public import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Complexification of the underlying real bundle

The complexification of a complex vector space, regarded as a real vector space, is the
direct sum of that space and its conjugate. We use the native tensor complexification topology.

## References

* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Princeton (1974),
  Lemma 15.4, pp. 176–177.
-/

public section

noncomputable section

open Bundle
open scoped TensorProduct

namespace TauCeti

section Bundle

variable {B : Type*} [TopologicalSpace B]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] (E : B → Type*) [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E x)] [∀ x, IsComplexificationTopology (E x)]

attribute [local instance] realificationRealNormedSpace

/-- The fibrewise equivalence is a homeomorphism of the actual native total spaces,
covering the identity of the base. -/
@[expose] def complexificationRealificationTotalSpaceHomeomorph :
    letI : ∀ x, IsTopologicalAddGroup (E x) := VectorBundle.isTopologicalAddGroup ℂ F E
    letI : ∀ x, ContinuousSMul ℂ (E x) := VectorBundle.continuousSMul ℂ F E
    letI : ∀ x, IsScalarTower ℝ ℂ (E x) := fun x ↦ by
      let : ContinuousSMul ℝ (E x) := VectorBundle.continuousSMul ℝ F E x
      let : T2Space (E x) := FiberBundle.t2Space F E x
      infer_instance
    TotalSpace (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x) ≃ₜ
      TotalSpace (F × Conjugate F) (E ×ᵇ ConjugateBundle E) := by
  let : ∀ x, IsTopologicalAddGroup (E x) := VectorBundle.isTopologicalAddGroup ℂ F E
  let : ∀ x, ContinuousSMul ℂ (E x) := VectorBundle.continuousSMul ℂ F E
  let : ∀ x, IsScalarTower ℝ ℂ (E x) := fun x ↦ by
    let : ContinuousSMul ℝ (E x) := VectorBundle.continuousSMul ℝ F E x
    let : T2Space (E x) := FiberBundle.t2Space F E x
    infer_instance
  exact {
    toFun p := ⟨p.proj, complexificationRealificationEquiv (E p.proj) p.snd⟩
    invFun p := ⟨p.proj, (complexificationRealificationEquiv (E p.proj)).symm p.snd⟩
    left_inv p := by cases p; simp
    right_inv p := by cases p; simp
    continuous_toFun := by
      rw [(FiberBundle.Prod.isInducing_diag (F₁ := F) (E₁ := E)
        (F₂ := Conjugate F) (E₂ := ConjugateBundle E)).continuous_iff,
        Function.comp_def, continuous_prodMk]
      obtain ⟨hre, him⟩ := (continuous_complexification_totalSpace_iff (F := F) (E := E)).mp
        continuous_id
      refine ⟨?_, ?_⟩
      · exact (hre.add_totalSpace ℂ ((continuous_const (y := Complex.I)).smul_totalSpace him)).congr
          fun p ↦ by simp [complexificationRealificationEquiv_apply]
      · exact ((ConjugateBundle.toConjHomeomorph F E).continuous.comp
          (hre.sub_totalSpace ℂ ((continuous_const (y := Complex.I)).smul_totalSpace him))).congr
          fun p ↦ by simp [complexificationRealificationEquiv_apply]
    continuous_invFun := by
      have hc := (FiberBundle.Prod.isInducing_diag (F₁ := F) (E₁ := E)
        (F₂ := Conjugate F) (E₂ := ConjugateBundle E)).continuous
      have hfst := continuous_fst.comp hc
      have hsnd : Continuous fun p : TotalSpace (F × Conjugate F) (E ×ᵇ ConjugateBundle E) ↦
          TotalSpace.mk' F p.proj (Conjugate.ofConj p.snd.2) :=
        ((ConjugateBundle.toConjHomeomorph F E).symm.continuous.comp
          (continuous_snd.comp hc)).congr fun p ↦ by
            dsimp only [Function.comp_def]
            rw [ConjugateBundle.toConjHomeomorph_symm_apply]
      refine (continuous_complexification_totalSpace_iff (F := F) (E := E)).mpr ⟨?_, ?_⟩
      · exact ((continuous_const (y := (1 / 2 : ℂ))).smul_totalSpace
          (hfst.add_totalSpace ℂ hsnd)).congr fun p ↦ by
            simp [complexificationRealificationEquiv_symm_apply]
      · exact ((continuous_const (y := (-Complex.I / 2))).smul_totalSpace
          (hfst.sub_totalSpace ℂ hsnd)).congr fun p ↦ by
            simp [complexificationRealificationEquiv_symm_apply] }

omit [IsScalarTower ℝ ℂ F] in
/-- The native realification homeomorphism preserves every base point. -/
@[simp] theorem proj_complexificationRealificationTotalSpaceHomeomorph
    (p : TotalSpace (Complexification F) (fun x ↦ ℂ ⊗[ℝ] E x)) :
    (complexificationRealificationTotalSpaceHomeomorph F E p).proj = p.proj := rfl

end Bundle

end TauCeti
