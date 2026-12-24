/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Pi
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The topology of unitary groups over a product of rings

Let `e : R ≃+* ∀ i, S i` be a ring isomorphism of commutative topological rings with involution,
continuous in both directions, whose components commute with `star`. Then the isomorphism
`Matrix.unitaryGroupOf.piEquiv` from the unitary group of a form `J` over `R` to the product of the
unitary groups of its images over the `S i` is one of topological groups. The form need not be
invertible, and the rings need not be Hausdorff.

## Main definitions

* `Matrix.unitaryGroupOf.piContinuousMulEquiv`: the isomorphism of topological groups
  `unitaryGroupOf J ≃ₜ* ∀ i, unitaryGroupOf (J' i)`.
-/

public section

namespace Matrix.unitaryGroupOf

variable {n ι R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]
  [TopologicalSpace R] {S : ι → Type*} [∀ i, CommRing (S i)] [∀ i, StarRing (S i)]
  [∀ i, TopologicalSpace (S i)] {J : Matrix n n R} {J' : ∀ i, Matrix n n (S i)}

/-- `Matrix.unitaryGroupOf.piEquiv` as an isomorphism of topological groups, for a ring isomorphism
`e : R ≃+* ∀ i, S i` that is continuous in both directions. -/
def piContinuousMulEquiv (e : R ≃+* ∀ i, S i) (hc : Continuous e) (hc' : Continuous e.symm)
    (he : ∀ r i, e (star r) i = star (e r i)) (hJ : ∀ i, J.map (fun r ↦ e r i) = J' i) :
    unitaryGroupOf J ≃ₜ* ∀ i, unitaryGroupOf (J' i) where
  __ := piEquiv e he hJ
  continuous_toFun := by
    refine continuous_pi fun i ↦ continuous_induced_rng.2 ?_
    have hf : Continuous ((Pi.evalRingHom S i).comp e.toRingHom) := (continuous_apply i).comp hc
    exact (hf.generalLinearGroup_map.comp continuous_subtypeVal).congr fun g ↦
      Units.ext <| Matrix.ext fun a b ↦ by simp
  continuous_invFun := by
    refine continuous_induced_rng.2 (Units.continuous_iff.2
      ⟨continuous_matrix fun a b ↦ ?_, continuous_matrix fun a b ↦ ?_⟩)
    · exact (hc'.comp (continuous_pi fun i ↦ (continuous_val.matrix_elem a b).comp
        (continuous_apply i))).congr fun u ↦ (coe_piEquiv_symm_apply he hJ u a b).symm
    · -- The inverse of the matrix at `u` is the matrix at `u⁻¹`.
      have h_inv (i : ι) : Continuous fun u : ∀ i, unitaryGroupOf (J' i) ↦
          (((u i)⁻¹ : unitaryGroupOf (J' i)) : GL n (S i)).val a b :=
        (Units.continuous_coe_inv.comp (continuous_subtypeVal.comp
          (continuous_apply i))).matrix_elem a b
      refine (hc'.comp (continuous_pi h_inv)).congr fun u ↦ ?_
      simpa only [Function.comp_apply, Pi.inv_apply, map_inv, Subgroup.coe_inv,
        MulEquiv.invFun_eq_symm] using (coe_piEquiv_symm_apply he hJ u⁻¹ a b).symm

/-- As a function, `piContinuousMulEquiv` is `piEquiv`. -/
@[simp]
theorem coe_piContinuousMulEquiv {e : R ≃+* ∀ i, S i} (hc : Continuous e)
    (hc' : Continuous e.symm) (he : ∀ r i, e (star r) i = star (e r i))
    (hJ : ∀ i, J.map (fun r ↦ e r i) = J' i) :
    ⇑(piContinuousMulEquiv e hc hc' he hJ) = piEquiv e he hJ :=
  (rfl)

/-- As a function, the inverse of `piContinuousMulEquiv` is that of `piEquiv`. -/
@[simp]
theorem coe_piContinuousMulEquiv_symm {e : R ≃+* ∀ i, S i} (hc : Continuous e)
    (hc' : Continuous e.symm) (he : ∀ r i, e (star r) i = star (e r i))
    (hJ : ∀ i, J.map (fun r ↦ e r i) = J' i) :
    ⇑(piContinuousMulEquiv e hc hc' he hJ).symm = (piEquiv e he hJ).symm :=
  (rfl)

end Matrix.unitaryGroupOf
