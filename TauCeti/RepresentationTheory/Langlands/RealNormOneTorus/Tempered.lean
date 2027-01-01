/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.RepresentationTheory.Langlands.RealNormOneTorus.Basic
public import TauCeti.RepresentationTheory.Langlands.Tempered.Basic
import TauCeti.GroupTheory.CrossedCocycle.Splitting
import TauCeti.RepresentationTheory.Langlands.RealNormOneTorus.Restriction

/-!
# Temperedness for the real norm-one torus

A parameter kills the real units on restriction to the complex Weil group. Thus its dual
coordinate takes all its values on two circles in the real Weil group, the unit circle and
its translate by the quaternionic generator. Continuity there gives compact image.
-/

public section

open TauCeti.ClassFieldTheory TauCeti.ClassFieldTheory.WeilGroupReal

namespace TauCeti.Langlands.RealNormOneTorus

variable (c : CrossedCocycle (galoisAction.comp toGalois.toMonoidHom))

/-- The dual coordinate of an abstract parameter is determined on both Weil cosets
by its values above the unit circle and the translate by `j`. -/
theorem range_eq_union_circle :
    Set.range c = Set.range (fun u : Circle ↦ c (includeComplex (Circle.toUnits u))) ∪
      Set.range (fun u : Circle ↦ c (j * includeComplex (Circle.toUnits u))) := by
  let χ : ℂˣ →* ℂˣ :=
    { toFun := fun z ↦ c (includeComplex z)
      map_one' := by simp
      map_mul' := by intros; simp [c.apply_mul] }
  have hr := (exists_splitting_iff χ).mp ⟨c.toSplitting, fun _ ↦ c.left_toSplitting _⟩
  have h (z : ℂˣ) :
      ∃ u : Circle, c (includeComplex (Circle.toUnits u)) = c (includeComplex z) := by
    let r := Units.mk0 ‖(z : ℂ)‖ (norm_ne_zero_iff.mpr z.ne_zero)
    let a := Units.map (algebraMap ℝ ℂ : ℝ →* ℂ) r
    have hu : ‖((z / a : ℂˣ) : ℂ)‖ = 1 := by
      simp [a, r, Complex.norm_real, z.ne_zero]
    let u : Circle := ⟨_, mem_sphere_zero_iff_norm.mpr hu⟩
    refine ⟨u, ?_⟩
    change χ (Circle.toUnits u) = χ z
    rw [show Circle.toUnits u = z / a from Units.ext rfl, map_div, show χ a = 1 from hr r,
      div_one]
  apply Set.Subset.antisymm
  · rintro _ ⟨w, rfl⟩
    obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := exists_includeComplex_or_j_mul w
    · exact Or.inl (h z)
    · obtain ⟨u, hu⟩ := h z
      exact Or.inr ⟨u, by simp only [c.apply_mul, hu]⟩
  · rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩) <;> exact ⟨_, rfl⟩

/-- Every continuous parameter of the real norm-one torus is tempered. -/
theorem isTempered (hc : Continuous c) : c.IsTempered := by
  have hu : Continuous Circle.toUnits :=
    Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtypeVal
  have hi := continuous_includeComplex.comp hu
  rw [CrossedCocycle.isTempered_iff, range_eq_union_circle]
  exact ((isCompact_range (hc.comp hi)).union
    (isCompact_range (hc.comp ((continuous_const (y := j)).mul hi)))).closure

end TauCeti.Langlands.RealNormOneTorus
