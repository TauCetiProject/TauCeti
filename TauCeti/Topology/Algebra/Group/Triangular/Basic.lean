/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Defs
public import TauCeti.GroupTheory.SpecificGroups.Triangular

/-!
# The topology of the triangular group

The matrix coordinates give the triangular group the topology of four copies of the real line.
The coordinate homeomorphism groups the logarithmic diagonal entry with the entry it scales
under left translation.
-/

public section

namespace TauCeti.TriangularGroup

/-- The product topology in the real coordinates of the triangular group. -/
instance : TopologicalSpace TriangularGroup :=
  .induced (fun g ↦ ((g.τ, g.d), (g.a, g.b))) inferInstance

/-- The coordinate homeomorphism, in the order `((τ, d), (a, b))`. -/
def coordsHomeomorph : TriangularGroup ≃ₜ (ℝ × ℝ) × (ℝ × ℝ) :=
  Equiv.toHomeomorphOfIsInducing
    { toFun g := ((g.τ, g.d), (g.a, g.b))
      invFun p := ⟨p.2.1, p.2.2, p.1.2, p.1.1⟩
      left_inv _ := rfl
      right_inv _ := rfl } ⟨rfl⟩

@[simp]
theorem coordsHomeomorph_apply (g : TriangularGroup) :
    coordsHomeomorph g = ((g.τ, g.d), (g.a, g.b)) := (rfl)

@[simp]
theorem coordsHomeomorph_symm_apply (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    coordsHomeomorph.symm p = ⟨p.2.1, p.2.2, p.1.2, p.1.1⟩ := (rfl)

@[fun_prop]
theorem continuous_a : Continuous a := coordsHomeomorph.continuous.snd.fst

@[fun_prop]
theorem continuous_b : Continuous b := coordsHomeomorph.continuous.snd.snd

@[fun_prop]
theorem continuous_d : Continuous d := coordsHomeomorph.continuous.fst.snd

@[fun_prop]
theorem continuous_τ : Continuous τ := coordsHomeomorph.continuous.fst.fst

/-- A family of triangular matrices is continuous if each coordinate is continuous. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → TriangularGroup} :
    Continuous f ↔ (Continuous fun x ↦ (f x).τ) ∧ (Continuous fun x ↦ (f x).d) ∧
      (Continuous fun x ↦ (f x).a) ∧ (Continuous fun x ↦ (f x).b) := by
  rw [← coordsHomeomorph.comp_continuous_iff]
  simp only [Function.comp_def, coordsHomeomorph_apply, continuous_prodMk, and_assoc]

/-- Anti-diagonal reflection is continuous in the matrix coordinates. -/
@[fun_prop]
theorem continuous_reflect : Continuous reflect := by
  simp only [continuous_iff, reflect_τ, reflect_d, reflect_a, reflect_b]
  exact ⟨continuous_τ, continuous_a, continuous_d, continuous_b⟩

instance : T2Space TriangularGroup := coordsHomeomorph.symm.t2Space

instance : LocallyCompactSpace TriangularGroup :=
  coordsHomeomorph.isOpenEmbedding.locallyCompactSpace

instance : SecondCountableTopology TriangularGroup := coordsHomeomorph.secondCountableTopology

instance : IsTopologicalGroup TriangularGroup where
  continuous_mul := by
    simp only [continuous_iff, mul_τ, mul_d, mul_a, mul_b]
    exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩
  continuous_inv := by
    simp only [continuous_iff, inv_τ, inv_d, inv_a, inv_b]
    exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩

end TauCeti.TriangularGroup
