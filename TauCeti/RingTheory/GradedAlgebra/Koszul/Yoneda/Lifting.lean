/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.Syzygy
import TauCeti.Algebra.Category.GradedModuleCat.Free
import TauCeti.Algebra.Homology.Ext.Realization

/-!
# Lifting first-letter maps for the second Yoneda boundary

If the kernel has zero degree-one component, a graded epimorphism is bijective in
degree one. Inverting it on the letters and extending over suffixes gives a graded
lift. If the first presentation is surjective, second-syzygy representatives exist
for targets with zero degree-one component. For a nonnegative grading this includes
the augmentation module shifted by two.

This module builds on an earlier unpublished formalization by The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.InternalGrading

open CategoryTheory CategoryTheory.Abelian GradedModuleCat MulOpposite
open scoped FirstLetter

universe w u v

variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

attribute [local instance] degreeZeroModule degreeZeroActionsComm firstLetterRightModule
  firstLetterRightTower

local notation "S₀" => G.piece 0
local notation "V₁" => G.piece 1
local notation "C" => GradedModuleCat G.opposite.piece

private theorem firstLetterModule_lift {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : S.X₁.grading.piece 1 = ⊥) (g : G.firstLetterModule ⟶ S.X₃) :
    ∃ f : G.firstLetterModule ⟶ S.X₂, f ≫ S.g = g := by
  have hinj {x y : S.X₂} (hx : x ∈ S.X₂.grading.piece 1) (hy : y ∈ S.X₂.grading.piece 1)
      (hxy : S.g.hom x = S.g.hom y) : x = y := by
    have hzero : S.g.hom (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨z, hz⟩ := (GradedModuleCat.exact_iff.1 hS.exact (x - y)).1 hzero
    have hz₁ : z ∈ S.X₁.grading.piece 1 := S.f.isHomogeneous.mem_of_injective
      ((GradedModuleCat.mono_iff_injective _).1 hS.mono_f)
      (by rw [hz, add_zero]; exact sub_mem hx hy)
    rw [h₁, Submodule.mem_bot] at hz₁
    exact sub_eq_zero.1 (by rw [← hz, hz₁, map_zero])
  have hpre (v : V₁) : ∃ x ∈ S.X₂.grading.piece 1,
      S.g.hom x = G.firstLetterEvalAtUnit g v :=
    exists_mem_piece_of_surjective S.g ((GradedModuleCat.epi_iff_surjective _).1 hS.epi_g) 1
      (G.firstLetterEvalAtUnit_mem g v)
  choose l hl hval using hpre
  -- The unique degree-one lifts respect addition and the degree-zero scalar action.
  let f : V₁ →ₗ[S₀ᵐᵒᵖ] S.X₂ :=
    { toFun := l
      map_add' := fun v w =>
        hinj (hl _) (add_mem (hl v) (hl w)) (by simp only [hval, map_add])
      map_smul' := fun s v => by
        have hs : op s.unop.val ∈ G.opposite.piece 0 :=
          (G.op_mem_opposite_piece_iff 0 _).2 s.unop.prop
        have hsmul : s • l v ∈ S.X₂.grading.piece 1 := by
          rw [FirstLetter.rightBaseModule_smul]
          simpa only [vadd_eq_add, zero_add] using S.X₂.gradedSMul.smul_mem hs (hl v)
        exact hinj (hl _) hsmul (by
          simp only [RingHom.id_apply, hval, FirstLetter.rightBaseModule_smul,
            LinearMap.map_smul]) }
  refine ⟨G.extendFirstLetterHom f hl, G.firstLetterEvalAtUnit_injective ?_⟩
  apply LinearMap.ext
  intro v
  calc
    G.firstLetterEvalAtUnit (G.extendFirstLetterHom f hl ≫ S.g) v = S.g.hom (f v) := by
      rw [G.firstLetterEvalAtUnit_apply, GradedModuleCat.hom_comp, LinearMap.comp_apply,
        ← G.firstLetterEvalAtUnit_apply, G.firstLetterEvalAtUnit_extendFirstLetterHom]
    _ = G.firstLetterEvalAtUnit g v := hval v

/-- Extensions of the first-letter module by a module vanishing in degree one split. -/
theorem firstLetterModule_ext_one_eq_zero [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]
    (Y : C) (hY : Y.grading.piece 1 = ⊥) (e : Ext.{w} G.firstLetterModule Y 1) : e = 0 := by
  let P := Classical.choice (EnoughProjectives.presentation G.firstLetterModule)
  have hP : (ShortComplex.mk (Limits.kernel.ι P.f) P.f (Limits.kernel.condition P.f)).ShortExact :=
    ShortComplex.ShortExact.mk (ShortComplex.exact_kernel P.f)
  obtain ⟨E, i, p, hip, hT, rfl⟩ := hP.exists_extClass_eq Y e
  exact hT.extClass_eq_zero_iff_exists_section.2 (G.firstLetterModule_lift hT hY (𝟙 _))

/-- Every two-extension with target vanishing in degree one has a second-syzygy representative. -/
theorem secondBoundary_surjective [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]
    [Epi G.firstPresentationMap]
    (Y : C) (hY : Y.grading.piece 1 = ⊥) : Function.Surjective (G.secondBoundary Y) := by
  intro e
  obtain ⟨x, rfl⟩ := (G.rightSyzygyExtEquiv Y 0).surjective e
  obtain ⟨f, hf⟩ := Ext.contravariant_sequence_exact₃ G.firstSyzygySequence_shortExact Y x
    (G.firstLetterModule_ext_one_eq_zero Y hY _) (n₀ := 0) rfl
  refine ⟨Ext.linearEquiv₀ (R := k) f, ?_⟩
  rw [G.secondBoundary_apply, homBoundary_apply, Ext.mk₀_linearEquiv₀_apply, hf]

end TauCeti.InternalGrading
