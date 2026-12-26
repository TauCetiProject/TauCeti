/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Topology.Algebra.Algebra.FixedInvertedUnits
import Mathlib.Algebra.Ring.Action.ConjAct
import TauCeti.LinearAlgebra.Matrix.SkewAdjoint

/-!
# Actions through endomorphisms and anti-endomorphisms

The complex dual group `H` of a quasi-split classical group is a general linear, symplectic or
special orthogonal group, and the Weil group `W` acts on it through conjugations by matrices or, for
unitary groups, also through `g ↦ J (gᵀ)⁻¹ J⁻¹`. This file isolates the common feature of these
actions. The group `H` is, up to components, a group of units of a complex algebra fixed by some
endomorphisms and inverted by some anti-endomorphisms
(`Subgroup.IsFixedInvertedUnitsUpToComponent`), and every element of `W` acts on `H` through an
endomorphism `φ` of the algebra or as `h ↦ (ψ h)⁻¹` for an anti-endomorphism `ψ`.

## Main definitions

* `MonoidHom.IsFixedInvertedAction`: the actions with this feature, called fixed-inverted actions.

## Main results

* `Subgroup.IsFixedInvertedUnitsUpToComponent.isFixedInvertedAction_subtype`: an action by
  conjugations on a group of fixed and inverted units up to components is a fixed-inverted action.
  The isometry groups of invertible matrices are such groups by
  `TauCeti.ConstantForm.isFixedInvertedUnitsUpToComponent_pointsSubgroup`.
* `TauCeti.isFixedInvertedAction_generalLinearGroup`: the actions on `GL n ℂ` through
  conjugations and the maps `g ↦ J (gᵀ)⁻¹ J⁻¹` are fixed-inverted actions.

## References

* R. Kurinczuk, D. Skodlerack, S. Stevens, *Endo-parameters for p-adic classical groups*,
  Invent. Math. 223 (2021), §1.20, for the parameters of classical groups.
-/

public section

open MulOpposite Matrix

namespace TauCeti

section Defs

variable {A H W : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A] [IsTopologicalRing A]
  [Group H] [Group W]

/-- An action `α` of a group `W` on a group `H`, mapped by `ι` to the units of a complex algebra
`A`, is a **fixed-inverted action** if

* the image of `H` is a group of fixed and inverted units up to components
  (`Subgroup.IsFixedInvertedUnitsUpToComponent`), and
* each `α w` is the restriction of an algebra endomorphism `φ` of `A`, or is given by
  `h ↦ (ψ h)⁻¹` for an algebra anti-endomorphism `ψ` of `A`. -/
structure _root_.MonoidHom.IsFixedInvertedAction (ι : H →* Aˣ) (α : W →* MulAut H) : Prop where
  /-- The image of the group is a group of fixed and inverted units up to components. -/
  isFixedInvertedUnitsUpToComponent_range : ι.range.IsFixedInvertedUnitsUpToComponent
  /-- Each element acts through an algebra endomorphism, or through the inverse of an
  anti-endomorphism. -/
  exists_algHom_or (w : W) : (∃ φ : A →ₐ[ℂ] A, ∀ h, φ (ι h) = ι (α w h)) ∨
    ∃ ψ : A →ₐ[ℂ] Aᵐᵒᵖ, ∀ h, ψ (ι h) = op (↑(ι (α w h))⁻¹ : A)

/-- An action on the full group of units is a fixed-inverted action exactly when each element acts
through an algebra endomorphism, or through the inverse of an anti-endomorphism. -/
theorem _root_.MonoidHom.isFixedInvertedAction_id_iff {α : W →* MulAut Aˣ} :
    (MonoidHom.id Aˣ).IsFixedInvertedAction α ↔ ∀ w,
      (∃ φ : A →ₐ[ℂ] A, ∀ u : Aˣ, φ u = α w u) ∨
        ∃ ψ : A →ₐ[ℂ] Aᵐᵒᵖ, ∀ u : Aˣ, ψ u = op (↑(α w u)⁻¹ : A) :=
  ⟨fun h ↦ by simpa only [MonoidHom.id_apply] using h.exists_algHom_or, fun h ↦
    ⟨by simpa [MonoidHom.range_eq_top.mpr fun u : Aˣ ↦ ⟨u, MonoidHom.id_apply _ u⟩]
      using Subgroup.isFixedInvertedUnitsUpToComponent_top,
      by simpa only [MonoidHom.id_apply] using h⟩⟩

/-- The trivial action on a group is a fixed-inverted action exactly when the image of the group is
a group of fixed and inverted units up to components. -/
theorem _root_.MonoidHom.isFixedInvertedAction_one_iff {ι : H →* Aˣ} :
    ι.IsFixedInvertedAction (1 : W →* MulAut H) ↔ ι.range.IsFixedInvertedUnitsUpToComponent :=
  ⟨fun h ↦ h.isFixedInvertedUnitsUpToComponent_range, fun h ↦ ⟨h, fun _ ↦ .inl ⟨.id ℂ A, by simp⟩⟩⟩

/-- An action by conjugation by units on a group of fixed and inverted units up to components is a
fixed-inverted action. For the L-group of an even special orthogonal group, `W` acts through
orthogonal matrices, whose determinant may be `-1`. -/
theorem _root_.Subgroup.IsFixedInvertedUnitsUpToComponent.isFixedInvertedAction_subtype
    {G : Subgroup Aˣ} (hG : G.IsFixedInvertedUnitsUpToComponent) {α : W →* MulAut G}
    (hα : ∀ w, ∃ x : Aˣ, ∀ g : G, (α w g : Aˣ) = x * g * x⁻¹) :
    G.subtype.IsFixedInvertedAction α := by
  refine ⟨by rwa [G.range_subtype], fun w ↦ .inl ?_⟩
  obtain ⟨x, hx⟩ := hα w
  exact ⟨MulSemiringAction.toAlgHom ℂ A (ConjAct.toConjAct x), fun g ↦ by
    simp [hx, ConjAct.units_smul_def]⟩

end Defs

section Matrix

variable {n W : Type*} [Fintype n] [DecidableEq n] [Group W]

/-- **Dual unitary actions.** An action on `GL n ℂ` in which each element acts by conjugation by an
invertible matrix or by `g ↦ J (gᵀ)⁻¹ J⁻¹` for an invertible matrix `J` is a fixed-inverted action.
The action in the L-group of a unitary group is of this kind, with trivial conjugations and a single
matrix `J`. -/
theorem isFixedInvertedAction_generalLinearGroup {α : W →* MulAut (GL n ℂ)}
    (hα : ∀ w, (∃ x : GL n ℂ, ∀ g, α w g = x * g * x⁻¹) ∨ ∃ J : GL n ℂ, ∀ g : GL n ℂ,
      (α w g : Matrix n n ℂ) = J * (↑g⁻¹ : Matrix n n ℂ)ᵀ * (↑J⁻¹ : Matrix n n ℂ)) :
    (MonoidHom.id (GL n ℂ)).IsFixedInvertedAction α := by
  refine MonoidHom.isFixedInvertedAction_id_iff.mpr fun w ↦ (hα w).imp
    (fun ⟨x, hx⟩ ↦ ⟨MulSemiringAction.toAlgHom ℂ _ (ConjAct.toConjAct x), fun g ↦ by
      simp [hx, ConjAct.units_smul_def]⟩)
    fun ⟨J, hJ⟩ ↦ ⟨transposeConjAlgHom _ J⁻¹.isUnit, fun g ↦ ?_⟩
  rw [← map_inv, hJ, inv_inv, transposeConjAlgHom_apply, transposeConj_apply, ← coe_units_inv,
    inv_inv]

end Matrix

end TauCeti
