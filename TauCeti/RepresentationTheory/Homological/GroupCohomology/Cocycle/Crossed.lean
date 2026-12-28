/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.Algebra.Group.Hom.Lift.Cocycle
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle

/-!
# One-cocycles of a representation as crossed cocycles and as lifts

Let `M` be a representation of a group `Γ`, and let `e` be an equivariant isomorphism from `M`,
written multiplicatively, to a group `N` on which `Γ` acts. Then the `1`-cocycles of `M` are the
crossed cocycles of `Γ` with values in `N`, and gauge by `e m` subtracts the coboundary of `m`.

If `N` is the kernel of `π : E →* G` and `Γ` acts on it by conjugation through a lift `φ₀` of
`φ : Γ →* G`, then the `1`-cocycles of `M` are the lifts of `φ` through `π`. This is the common form
of the description of the lifts to the dual numbers for `GL_n` and for an affine group.

## Main declarations

* `groupCohomology.cocycles₁EquivCrossedCocycle`: `1`-cocycles are crossed cocycles.
* `MonoidHom.LiftThrough.cocycles₁Equiv`: `1`-cocycles are lifts.
* `MonoidHom.LiftThrough.coe_cocycles₁Equiv_symm_smul`: conjugation subtracts a coboundary.
-/

public section

open TauCeti groupCohomology

universe u

variable {k Γ : Type u} [CommRing k] [Group Γ] {M : Rep k Γ}

namespace groupCohomology

variable {N : Type*} [Group N] {α : Γ →* MulAut N} (e : Multiplicative M ≃* N)
  (he : ∀ γ m, e (.ofAdd (M.ρ γ m)) = α γ (e (.ofAdd m)))

/-- An equivariant isomorphism `e` from a representation, written multiplicatively, to a group `N`
identifies the `1`-cocycles with the crossed cocycles with values in `N`. -/
def cocycles₁EquivCrossedCocycle : cocycles₁ M ≃ CrossedCocycle α where
  toFun c := ⟨fun γ ↦ e (.ofAdd (c γ)), fun γ δ ↦ by
    rw [cocycles₁_map_mul, add_comm, ofAdd_add, map_mul, he]⟩
  invFun C := ⟨fun γ ↦ (e.symm (C γ)).toAdd, (mem_cocycles₁_iff _).2 fun γ δ ↦
    Multiplicative.ofAdd.injective <| e.injective <| by
      rw [add_comm, ofAdd_add, map_mul e, he]
      simp only [ofAdd_toAdd, MulEquiv.apply_symm_apply, C.apply_mul]⟩
  left_inv c := cocycles₁_ext fun γ ↦ congrArg Multiplicative.toAdd (e.symm_apply_apply _)
  right_inv C := CrossedCocycle.ext fun γ ↦ e.apply_symm_apply _

/-- The crossed cocycle of a `1`-cocycle `c` has the value `e (c γ)` at `γ`. -/
@[simp]
theorem cocycles₁EquivCrossedCocycle_apply (c : cocycles₁ M) (γ : Γ) :
    cocycles₁EquivCrossedCocycle e he c γ = e (.ofAdd (c γ)) :=
  (rfl)

/-- The `1`-cocycle of a crossed cocycle `C` has the value `e⁻¹ (C γ)` at `γ`. -/
@[simp]
theorem cocycles₁EquivCrossedCocycle_symm_apply (C : CrossedCocycle α) (γ : Γ) :
    (cocycles₁EquivCrossedCocycle e he).symm C γ = (e.symm (C γ)).toAdd :=
  (rfl)

/-- Gauge by `e m` subtracts the coboundary of `m` from the `1`-cocycle. -/
theorem coe_cocycles₁EquivCrossedCocycle_symm_smul (C : CrossedCocycle α) (m : M) :
    ⇑((cocycles₁EquivCrossedCocycle e he).symm (e (.ofAdd m) • C)) =
      (cocycles₁EquivCrossedCocycle e he).symm C - (d₀₁ M).hom m := by
  funext γ
  rw [Pi.sub_apply, d₀₁_hom_apply, cocycles₁EquivCrossedCocycle_symm_apply,
    cocycles₁EquivCrossedCocycle_symm_apply, CrossedCocycle.smul_apply, ← he]
  simp only [map_mul, map_inv, MulEquiv.symm_apply_apply, toAdd_mul, toAdd_inv, toAdd_ofAdd]
  abel

end groupCohomology

namespace MonoidHom.LiftThrough

variable {G E : Type*} [MulOneClass G] [Group E] {π : E →* G} {φ : Γ →* G} {φ₀ : Γ →* E}
  {K : Subgroup E} [K.Normal] (hK : K = π.ker) (h : π.comp φ₀ = φ) (e : Multiplicative M ≃* K)
  (he : ∀ γ m, e (.ofAdd (M.ρ γ m)) = MulAut.conjNormal (φ₀ γ) (e (.ofAdd m)))

/-- **Lifts are `1`-cocycles.** Let `φ₀` be a lift of `φ` through `π`, and let `e` be an equivariant
isomorphism from the representation `M` to the kernel `K` of `π`, on which `Γ` acts by conjugation
through `φ₀`. Then the `1`-cocycles `c` of `M` correspond to the lifts `γ ↦ e (c γ) * φ₀ γ`. -/
def cocycles₁Equiv : cocycles₁ M ≃ LiftThrough π φ :=
  (cocycles₁EquivCrossedCocycle (α := MulAut.conjNormal.comp φ₀) e he).trans
    (crossedCocycleEquiv hK h)

/-- The lift of a `1`-cocycle `c` has the value `e (c γ) * φ₀ γ` at `γ`. -/
@[simp]
theorem coe_cocycles₁Equiv_apply (c : cocycles₁ M) (γ : Γ) :
    (cocycles₁Equiv hK h e he c).val γ = (e (.ofAdd (c γ)) : E) * φ₀ γ := by
  rw [cocycles₁Equiv, Equiv.trans_apply, coe_crossedCocycleEquiv_apply,
    cocycles₁EquivCrossedCocycle_apply]

/-- The `1`-cocycle of a lift comes from its crossed cocycle through `e⁻¹`. -/
theorem cocycles₁Equiv_symm_apply (σ : LiftThrough π φ) (γ : Γ) :
    (cocycles₁Equiv hK h e he).symm σ γ =
      (e.symm ((crossedCocycleEquiv hK h).symm σ γ)).toAdd :=
  (rfl)

/-- Conjugation of a lift by `e m` subtracts the coboundary of `m` from its `1`-cocycle. -/
theorem coe_cocycles₁Equiv_symm_smul (σ : LiftThrough π φ) (m : M) :
    letI := conjugation (φ := φ) hK.le
    ⇑((cocycles₁Equiv hK h e he).symm (e (.ofAdd m) • σ)) =
      (cocycles₁Equiv hK h e he).symm σ - (d₀₁ M).hom m := by
  rw [cocycles₁Equiv, Equiv.symm_trans_apply, Equiv.symm_trans_apply,
    crossedCocycleEquiv_symm_smul]
  exact coe_cocycles₁EquivCrossedCocycle_symm_smul e he _ m

end MonoidHom.LiftThrough
