/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.PointsSubgroup
public import TauCeti.LinearAlgebra.Matrix.SkewAdjoint
public import TauCeti.Topology.Algebra.Algebra.FixedInvertedUnits
import Mathlib.Algebra.Ring.Action.ConjAct

/-!
# Actions of classical type

The complex dual group `H` of a quasi-split classical group is a general linear, symplectic or
special orthogonal group, and the Weil group `W` acts on it through conjugations by matrices or, for
unitary groups, also through `g ↦ J (gᵀ)⁻¹ J⁻¹`. This file isolates the common feature of these
actions. The group `H` is, up to components, a group of units of a complex algebra fixed by some
endomorphisms and inverted by some anti-endomorphisms (`Subgroup.IsClassical`), and every element of
`W` acts on `H` through an endomorphism `φ` of the algebra or as `h ↦ (ψ h)⁻¹` for an
anti-endomorphism `ψ`.

## Main definitions

* `MonoidHom.IsClassicalAction`: actions of classical type.

## Main results

* `TauCeti.isClassical_pointsSubgroup`, `TauCeti.isClassical_pointsSubgroup_inf_ker_det`: the
  isometry group of an invertible matrix, orthogonal or symplectic when the matrix is symmetric or
  alternating, and its subgroup of matrices of determinant one are of classical type.
* `Subgroup.IsClassical.isClassicalAction_subtype`: an action by conjugations on a group of
  classical type is of classical type.
* `TauCeti.isClassicalAction_generalLinearGroup`: the actions on `GL n ℂ` through
  `g ↦ J (gᵀ)⁻¹ J⁻¹` are of classical type.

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
`A`, is of **classical type** if

* the image of `H` is of classical type (`Subgroup.IsClassical`), and
* each `α w` is the restriction of an algebra endomorphism `φ` of `A`, or is given by
  `h ↦ (ψ h)⁻¹` for an algebra anti-endomorphism `ψ` of `A`. -/
structure _root_.MonoidHom.IsClassicalAction (ι : H →* Aˣ) (α : W →* MulAut H) : Prop where
  /-- The image of the group is of classical type. -/
  isClassical_range : ι.range.IsClassical
  /-- Each element acts through an algebra endomorphism, or through the inverse of an
  anti-endomorphism. -/
  exists_algHom_or (w : W) : (∃ φ : A →ₐ[ℂ] A, ∀ h, φ (ι h) = ι (α w h)) ∨
    ∃ ψ : A →ₐ[ℂ] Aᵐᵒᵖ, ∀ h, ψ (ι h) = op (↑(ι (α w h))⁻¹ : A)

/-- An action on the full group of units is of classical type exactly when each element acts through
an algebra endomorphism, or through the inverse of an anti-endomorphism. -/
theorem _root_.MonoidHom.isClassicalAction_id_iff {α : W →* MulAut Aˣ} :
    (MonoidHom.id Aˣ).IsClassicalAction α ↔ ∀ w,
      (∃ φ : A →ₐ[ℂ] A, ∀ u : Aˣ, φ u = α w u) ∨
        ∃ ψ : A →ₐ[ℂ] Aᵐᵒᵖ, ∀ u : Aˣ, ψ u = op (↑(α w u)⁻¹ : A) :=
  ⟨fun h ↦ h.exists_algHom_or, fun h ↦
    ⟨by simpa [MonoidHom.range_eq_top.mpr fun u : Aˣ ↦ ⟨u, MonoidHom.id_apply _ u⟩]
      using Subgroup.isClassical_top, h⟩⟩

/-- The trivial action on a group is of classical type exactly when the group is. -/
theorem _root_.MonoidHom.isClassicalAction_one_iff {ι : H →* Aˣ} :
    ι.IsClassicalAction (1 : W →* MulAut H) ↔ ι.range.IsClassical :=
  ⟨fun h ↦ h.isClassical_range, fun h ↦ ⟨h, fun _ ↦ .inl ⟨.id ℂ A, fun _ ↦ rfl⟩⟩⟩

/-- An action by conjugation by units on a group of units of classical type is of classical type.
For the L-group of an even special orthogonal group, `W` acts through orthogonal matrices, whose
determinant may be `-1`. -/
theorem _root_.Subgroup.IsClassical.isClassicalAction_subtype {G : Subgroup Aˣ}
    (hG : G.IsClassical) {α : W →* MulAut G}
    (hα : ∀ w, ∃ x : Aˣ, ∀ g : G, (α w g : Aˣ) = x * g * x⁻¹) :
    G.subtype.IsClassicalAction α := by
  refine ⟨by rwa [G.range_subtype], fun w ↦ .inl ?_⟩
  obtain ⟨x, hx⟩ := hα w
  exact ⟨MulSemiringAction.toAlgHom ℂ A (ConjAct.toConjAct x), fun g ↦ by
    simp [hx, ConjAct.units_smul_def]⟩

end Defs

section Matrix

variable {n W : Type*} [Fintype n] [DecidableEq n] [Group W]

/-- An invertible matrix preserves the form `J` exactly when the anti-endomorphism `a ↦ J aᵀ J⁻¹`
inverts it. -/
theorem mem_fixedInvertedUnits_transposeConjAlgHom_iff {k : Type*} [CommRing k] (J g : GL n k) :
    g ∈ fixedInvertedUnits (k := k) ∅ {transposeConjAlgHom _ J⁻¹.isUnit} ↔
      g ∈ ConstantForm.pointsSubgroup (J : Matrix n n k) := by
  simp only [mem_fixedInvertedUnits, Set.mem_empty_iff_false, false_imp_iff, implies_true,
    true_and, Set.mem_singleton_iff, forall_eq, transposeConjAlgHom_apply, op_inj,
    transposeConj_apply, ConstantForm.mem_pointsSubgroup_iff, ← coe_units_inv, inv_inv]
  rw [Units.mul_inv_eq_iff_eq_mul, Units.eq_inv_mul_iff_mul_eq, ← Matrix.mul_assoc]

/-- **Dual unitary actions.** An action on `GL n ℂ` in which each element acts trivially or by
`g ↦ J (gᵀ)⁻¹ J⁻¹`, for a fixed invertible matrix `J`, is of classical type. This is the action in
the L-group of a unitary group. -/
theorem isClassicalAction_generalLinearGroup {α : W →* MulAut (GL n ℂ)} (J : GL n ℂ)
    (hα : ∀ w, α w = 1 ∨ ∀ g : GL n ℂ,
      (α w g : Matrix n n ℂ) = J * (↑g⁻¹ : Matrix n n ℂ)ᵀ * (↑J⁻¹ : Matrix n n ℂ)) :
    (MonoidHom.id (GL n ℂ)).IsClassicalAction α := by
  refine MonoidHom.isClassicalAction_id_iff.mpr fun w ↦ (hα w).imp (fun h ↦ ⟨.id ℂ _, by simp [h]⟩)
    fun h ↦ ⟨transposeConjAlgHom _ J⁻¹.isUnit, fun g ↦ ?_⟩
  rw [← map_inv, h, inv_inv, transposeConjAlgHom_apply, transposeConj_apply, ← coe_units_inv,
    inv_inv]

/-- A group of matrices lying between the isometry group of an invertible matrix `J` and its
identity component is of classical type. -/
theorem isClassical_of_le_pointsSubgroup {J : GL n ℂ} {H : Subgroup (GL n ℂ)}
    (hH : H ≤ ConstantForm.pointsSubgroup (J : Matrix n n ℂ))
    (hH' : (ConstantForm.pointsSubgroup (J : Matrix n n ℂ)).ambientConnectedComponentOfOne ≤ H) :
    H.IsClassical := by
  have hJ : fixedInvertedUnits ∅ {transposeConjAlgHom _ J⁻¹.isUnit} =
      ConstantForm.pointsSubgroup (J : Matrix n n ℂ) :=
    Subgroup.ext fun g ↦ mem_fixedInvertedUnits_transposeConjAlgHom_iff J g
  exact Subgroup.isClassical_iff.mpr
    ⟨∅, {transposeConjAlgHom _ J⁻¹.isUnit}, by rwa [hJ], by rwa [hJ]⟩

/-- The identity component of the isometry group of a matrix with invertible determinant consists of
matrices of determinant one. -/
theorem ConstantForm.ambientConnectedComponentOfOne_pointsSubgroup_le_ker_det {R : Type*}
    [CommRing R] [NoZeroDivisors R] [TopologicalSpace R] [IsTopologicalRing R] [T1Space R]
    {C : Matrix n n R} (hC : IsUnit C.det) :
    (ConstantForm.pointsSubgroup C).ambientConnectedComponentOfOne ≤
      (GeneralLinearGroup.det : GL n R →* Rˣ).ker := by
  have hdet : Set.MapsTo (fun g : GL n R ↦ (g : Matrix n n R).det)
      (ConstantForm.pointsSubgroup C).ambientConnectedComponentOfOne {1, -1} :=
    fun g hg ↦ mul_self_eq_one_iff.mp <| ConstantForm.det_mul_self_eq_one_of_mul_mul_transpose_eq
      hC ((ConstantForm.mem_pointsSubgroup_iff g).mp
        (Subgroup.ambientConnectedComponentOfOne_le _ hg))
  intro g hg
  ext
  simpa using (Subgroup.isPreconnected_ambientConnectedComponentOfOne _).constant_of_mapsTo
    (Set.toFinite {1, -1}).isDiscrete (by fun_prop) hdet hg (one_mem _)

/-- **Orthogonal and symplectic groups.** The isometry group of an invertible matrix `J` is of
classical type. -/
theorem isClassical_pointsSubgroup (J : GL n ℂ) :
    (ConstantForm.pointsSubgroup (J : Matrix n n ℂ)).IsClassical :=
  isClassical_of_le_pointsSubgroup le_rfl (Subgroup.ambientConnectedComponentOfOne_le _)

/-- **Special orthogonal groups.** The group of isometries of determinant one of an invertible
matrix `J` is of classical type. -/
theorem isClassical_pointsSubgroup_inf_ker_det (J : GL n ℂ) :
    (ConstantForm.pointsSubgroup (J : Matrix n n ℂ) ⊓
      (GeneralLinearGroup.det : GL n ℂ →* ℂˣ).ker).IsClassical :=
  isClassical_of_le_pointsSubgroup inf_le_left
    (le_inf (Subgroup.ambientConnectedComponentOfOne_le _)
      (ConstantForm.ambientConnectedComponentOfOne_pointsSubgroup_le_ker_det
        (isUnits_det_units J)))

end Matrix

end TauCeti
