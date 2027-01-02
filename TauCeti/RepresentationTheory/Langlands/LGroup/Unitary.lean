/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.GraphAutomorphism
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

/-!
# The L-group of a quasi-split unitary group

Let `E / F` be a separable quadratic extension with quadratic character `ε`. The dual group of the
quasi-split unitary group of `E / F` in `n + 1` variables is `GL_{n+1}`, on which an element `w`
with `ε w = -1` acts by `g ↦ Q (g⁻¹)ᵀ Q⁻¹`, where `Q` is the antidiagonal matrix with entries
`1, -1, 1, …` from the top row (`TauCeti.GeneralLinear.unitaryDualPinnedAction`).
For any homomorphism `ε : W →* {1, -1}`, this file identifies the L-group of this action with the
semidirect product of `GL_{n+1}(A)` and `W` for the action on matrices. It is a topological group if
the kernel of `ε` is open. It is not the direct product in the evident way: if `ε w = -1`, then `w`
does not commute with the scalar matrix of a unit `u` with `u² ≠ 1`. For the unitary group itself
and its absolute root datum see
`TauCeti.Langlands.LGroup.exists_continuousMulEquiv_unitary_of_isInnerTwist`.

For `n = 0` the unitary group is the norm-one torus of `E / F`, and the action on `GL_1(A)` is
inversion (`TauCeti.typeAGraphAutomorphism_zero`).

## Main definitions

* `TauCeti.Langlands.LGroup.unitaryMulEquiv` and
  `TauCeti.Langlands.LGroup.unitaryContinuousMulEquiv`: the L-group is `GL_{n+1}(A) ⋊ W`, as a group
  and as a topological group.

## Main results

* `TauCeti.Langlands.LGroup.isTopologicalGroup_unitary`: it is a topological group if the kernel of
  `ε` is open.
* `TauCeti.Langlands.LGroup.not_commute_inr_inl_scalar`: the section of `W` does not commute with
  `GL_{n+1}(A)`.

## References

* A. Borel, *Automorphic L-functions*, §2.
* B. Conrad, *Reductive Group Schemes* (2014), Example 7.1.10.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LGroup

universe u

variable (R : Type u) [CommRing R] (n : ℕ) {W : Type*} [Group W] (ε : W →* ℤˣ)
  (A : Type*) [CommRing A] [Algebra R A]

/-- **The L-group of the quasi-split unitary action is a topological group** if the kernel of `ε`
is open. -/
theorem isTopologicalGroup_unitary [TopologicalSpace W] [IsTopologicalGroup W]
    (hε : IsOpen (ε.ker : Set W)) [TopologicalSpace A] [IsTopologicalSemiring A] :
    IsTopologicalGroup (LGroup ((GeneralLinear.typeAGraphAction R n).comp ε) A) :=
  isTopologicalGroup (Subgroup.isOpen_mono (fun w hw ↦ by simp [MonoidHom.mem_ker.mp hw]) hε) A

/-- The identification of points with matrices intertwines the two actions of `W`. The statement
has the form of the compatibility hypothesis of `SemidirectProduct.congr`. -/
private theorem pointsAction_trans_pointsMulEquiv (w : W) :
    (pointsAction ((GeneralLinear.typeAGraphAction R n).comp ε) A w).trans
        (GeneralLinear.pointsMulEquiv (n + 1)) =
      (GeneralLinear.pointsMulEquiv (n + 1)).trans
        ((typeAGraphMulAut n A).comp ε (MulEquiv.refl W w)) :=
  MulEquiv.ext fun x ↦ GeneralLinear.pointsMulEquiv_pointsAction_typeAGraphAction_comp ε A w x

/-- **The L-group of a quasi-split unitary group** in `n + 1` variables is `GL_{n+1}(A) ⋊ W`, where
`w` acts by the graph automorphism `g ↦ Q (g⁻¹)ᵀ Q⁻¹` if `ε w = -1`, and trivially if `ε w = 1`. -/
def unitaryMulEquiv : LGroup ((GeneralLinear.typeAGraphAction R n).comp ε) A ≃*
    Matrix.GeneralLinearGroup (Fin (n + 1)) A ⋊[(typeAGraphMulAut n A).comp ε] W :=
  SemidirectProduct.congr (GeneralLinear.pointsMulEquiv (n + 1)) (.refl W)
    (pointsAction_trans_pointsMulEquiv R n ε A)

@[simp]
theorem unitaryMulEquiv_left (x : LGroup ((GeneralLinear.typeAGraphAction R n).comp ε) A) :
    (unitaryMulEquiv R n ε A x).left = GeneralLinear.pointsMulEquiv (n + 1) x.left := by
  rw [unitaryMulEquiv, SemidirectProduct.congr_apply_left]

@[simp]
theorem unitaryMulEquiv_right (x : LGroup ((GeneralLinear.typeAGraphAction R n).comp ε) A) :
    (unitaryMulEquiv R n ε A x).right = x.right := by
  rw [unitaryMulEquiv, SemidirectProduct.congr_apply_right, MulEquiv.refl_apply]

@[simp]
theorem unitaryMulEquiv_symm_left
    (x : Matrix.GeneralLinearGroup (Fin (n + 1)) A ⋊[(typeAGraphMulAut n A).comp ε] W) :
    ((unitaryMulEquiv R n ε A).symm x).left =
      (GeneralLinear.pointsMulEquiv (n + 1)).symm x.left := by
  rw [unitaryMulEquiv, SemidirectProduct.congr_symm_apply_left]

@[simp]
theorem unitaryMulEquiv_symm_right
    (x : Matrix.GeneralLinearGroup (Fin (n + 1)) A ⋊[(typeAGraphMulAut n A).comp ε] W) :
    ((unitaryMulEquiv R n ε A).symm x).right = x.right := by
  rw [unitaryMulEquiv, SemidirectProduct.congr_symm_apply_right, MulEquiv.refl_symm,
    MulEquiv.refl_apply]

section Topology

variable [TopologicalSpace W] [TopologicalSpace A] [IsTopologicalRing A]

/-- **The L-group of a quasi-split unitary group as a topological group**: the isomorphism
`unitaryMulEquiv` is a homeomorphism for the product topologies. -/
def unitaryContinuousMulEquiv : LGroup ((GeneralLinear.typeAGraphAction R n).comp ε) A ≃ₜ*
    Matrix.GeneralLinearGroup (Fin (n + 1)) A ⋊[(typeAGraphMulAut n A).comp ε] W :=
  continuousMulEquivCongr (GeneralLinear.pointsContinuousMulEquiv (n + 1)) (.refl W) <| by
    rw [GeneralLinear.coe_pointsContinuousMulEquiv]
    exact pointsAction_trans_pointsMulEquiv R n ε A

@[simp]
theorem unitaryContinuousMulEquiv_apply
    (x : LGroup ((GeneralLinear.typeAGraphAction R n).comp ε) A) :
    unitaryContinuousMulEquiv R n ε A x = unitaryMulEquiv R n ε A x := by
  ext1 <;> simp [unitaryContinuousMulEquiv]

/-- The underlying group isomorphism of `unitaryContinuousMulEquiv` is `unitaryMulEquiv`. -/
@[simp]
theorem coe_unitaryContinuousMulEquiv :
    (unitaryContinuousMulEquiv R n ε A : _ ≃* _) = unitaryMulEquiv R n ε A :=
  MulEquiv.ext (unitaryContinuousMulEquiv_apply R n ε A)

@[simp]
theorem unitaryContinuousMulEquiv_symm_apply
    (x : Matrix.GeneralLinearGroup (Fin (n + 1)) A ⋊[(typeAGraphMulAut n A).comp ε] W) :
    (unitaryContinuousMulEquiv R n ε A).symm x = (unitaryMulEquiv R n ε A).symm x := by
  apply (unitaryContinuousMulEquiv R n ε A).injective
  rw [ContinuousMulEquiv.apply_symm_apply, unitaryContinuousMulEquiv_apply,
    MulEquiv.apply_symm_apply]

end Topology

variable {n ε A}

/-- **The L-group of a quasi-split unitary group is not a direct product through its section**: if
`ε w = -1` and `u` is a unit with `u ^ 2 ≠ 1`, then `w` does not commute with the scalar
matrix `u`. -/
theorem not_commute_inr_inl_scalar {w : W} (hw : ε w = -1) {u : Aˣ} (hu : u ^ 2 ≠ 1) :
    ¬ Commute (inr w : LGroup ((GeneralLinear.typeAGraphAction R n).comp ε) A)
      (inl ((GeneralLinear.pointsMulEquiv (n + 1)).symm
        (Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) u))) := by
  intro h
  have hl := congrArg (GeneralLinear.pointsMulEquiv (n + 1)) (commute_inr_iff.mp h.symm).1
  rw [left_inl, GeneralLinear.pointsMulEquiv_pointsAction_typeAGraphAction_comp, hw,
    typeAGraphMulAut_neg_one, MulEquiv.apply_symm_apply, typeAGraphAutomorphism_scalar] at hl
  have hu' := Matrix.GeneralLinearGroup.scalar_injective hl
  exact hu (by rw [sq, ← inv_eq_iff_mul_eq_one, hu'])

end TauCeti.Langlands.LGroup
