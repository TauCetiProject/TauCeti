/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.LocallyFinite
public import TauCeti.Topology.Algebra.Group.LocallyConstant
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Homomorphisms with open kernel

`TauCeti.openKerHom G A` is the subgroup of homomorphisms `G →* A` with open kernel.
For compact `G`, the `TauCeti.Group.IsLocallyFinite` instance makes every finitely generated
subgroup finite, since each open-kernel homomorphism has finite order.

The definition does not use a topology on `A`, so an isomorphism `A ≃* B` induces an isomorphism
`openKerHom G A ≃* openKerHom G B` (`TauCeti.openKerHom.congrRight`). If all continuous
homomorphisms from `G` to the topological groups `A` and `B` have open kernel, it follows that the
continuous homomorphisms correspond, even if the isomorphism `A ≃* B` is not continuous
(`MulEquiv.continuousMonoidHomCongrRightOfIsOpenKer`).
-/

public section

namespace TauCeti

section OpenKerHom

variable (G A : Type*) [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] [CommGroup A]

/-- The subgroup of homomorphisms `G →* A` whose kernel is open in `G`. -/
def openKerHom : Subgroup (G →* A) where
  carrier := {χ : G →* A | IsOpen (χ.ker : Set G)}
  mul_mem' {χ ψ} hχ hψ :=
    Subgroup.isOpen_mono (MonoidHom.ker_inf_ker_le_ker_mul χ ψ) (hχ.inter hψ)
  one_mem' := by simp [MonoidHom.ker_one]
  inv_mem' {χ} hχ := by rwa [Set.mem_ofPred_eq, MonoidHom.ker_inv]

variable {G A}

/-- Membership in `openKerHom G A` is openness of the kernel. -/
@[simp]
theorem mem_openKerHom {χ : G →* A} : χ ∈ openKerHom G A ↔ IsOpen (χ.ker : Set G) := by
  exact Iff.rfl

/-- Open-kernel homomorphisms out of a compact group form a locally finite group. -/
instance [CompactSpace G] : TauCeti.Group.IsLocallyFinite (openKerHom G A) :=
  TauCeti.Group.isLocallyFinite_iff_isMulTorsion.2 fun χ ↦
    Submonoid.isOfFinOrder_coe.1 (χ.val.isOfFinOrder_of_isOpen_ker (mem_openKerHom.1 χ.property))

namespace openKerHom

variable {B : Type*} [CommGroup B]

/-- An isomorphism `e : A ≃* B` induces an isomorphism from the homomorphisms `G →* A` with open
kernel to the homomorphisms `G →* B` with open kernel. No topology on `A` or `B` is involved. -/
def congrRight (e : A ≃* B) : openKerHom G A ≃* openKerHom G B :=
  (e.monoidHomCongrRight.subgroupMap (openKerHom G A)).trans <| .subgroupCongr <| by
    ext χ
    refine (Subgroup.mem_map_equiv (f := e.monoidHomCongrRight)).trans ?_
    rw [mem_openKerHom, mem_openKerHom, MulEquiv.symm_monoidHomCongrRight,
      MulEquiv.monoidHomCongrRight_apply, χ.ker_mulEquiv_comp e.symm]

@[simp]
theorem congrRight_apply_apply (e : A ≃* B) (χ : openKerHom G A) (g : G) :
    (congrRight e χ).val g = e (χ.val g) :=
  (rfl)

@[simp]
theorem congrRight_symm (e : A ≃* B) :
    (congrRight e : openKerHom G A ≃* openKerHom G B).symm = congrRight e.symm :=
  (rfl)

section Topology

variable [TopologicalSpace A] [IsTopologicalGroup A] [TopologicalSpace B] [IsTopologicalGroup B]

/-- If all continuous homomorphisms `G →ₜ* A` have open kernel, then they are the homomorphisms with
open kernel. The hypothesis holds if `G` is nonarchimedean and `A` has no small subgroups, by
`ContinuousMonoidHom.isOpen_ker_of_nonarchimedean`. -/
def continuousMonoidHomEquiv (hA : ∀ χ : G →ₜ* A, IsOpen (χ.ker : Set G)) :
    (G →ₜ* A) ≃* openKerHom G A where
  toFun χ := ⟨χ, mem_openKerHom.mpr (hA χ)⟩
  invFun χ := ⟨χ.val, χ.val.continuous_of_isOpen_ker (mem_openKerHom.mp χ.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem continuousMonoidHomEquiv_apply_apply (hA : ∀ χ : G →ₜ* A, IsOpen (χ.ker : Set G))
    (χ : G →ₜ* A) (g : G) : (continuousMonoidHomEquiv hA χ).val g = χ g :=
  (rfl)

@[simp]
theorem continuousMonoidHomEquiv_symm_apply_apply (hA : ∀ χ : G →ₜ* A, IsOpen (χ.ker : Set G))
    (χ : openKerHom G A) (g : G) : (continuousMonoidHomEquiv hA).symm χ g = χ.val g :=
  (rfl)

/-- **Transport of continuous homomorphisms along a discontinuous isomorphism.** If all continuous
homomorphisms from `G` to `A` and to `B` have open kernel, then composition with an isomorphism
`e : A ≃* B` is a bijection between them, although `e` need not be continuous. For example `e` can
come from an isomorphism of fields from an algebraic closure of `ℚ_ℓ` to `ℂ`. -/
def _root_.MulEquiv.continuousMonoidHomCongrRightOfIsOpenKer (e : A ≃* B)
    (hA : ∀ χ : G →ₜ* A, IsOpen (χ.ker : Set G)) (hB : ∀ χ : G →ₜ* B, IsOpen (χ.ker : Set G)) :
    (G →ₜ* A) ≃* (G →ₜ* B) :=
  (continuousMonoidHomEquiv hA).trans <| (congrRight e).trans (continuousMonoidHomEquiv hB).symm

@[simp]
theorem _root_.MulEquiv.continuousMonoidHomCongrRightOfIsOpenKer_apply_apply (e : A ≃* B)
    (hA : ∀ χ : G →ₜ* A, IsOpen (χ.ker : Set G)) (hB : ∀ χ : G →ₜ* B, IsOpen (χ.ker : Set G))
    (χ : G →ₜ* A) (g : G) : e.continuousMonoidHomCongrRightOfIsOpenKer hA hB χ g = e (χ g) :=
  (rfl)

@[simp]
theorem _root_.MulEquiv.continuousMonoidHomCongrRightOfIsOpenKer_symm (e : A ≃* B)
    (hA : ∀ χ : G →ₜ* A, IsOpen (χ.ker : Set G)) (hB : ∀ χ : G →ₜ* B, IsOpen (χ.ker : Set G)) :
    (e.continuousMonoidHomCongrRightOfIsOpenKer hA hB).symm =
      e.symm.continuousMonoidHomCongrRightOfIsOpenKer hB hA :=
  (rfl)

end Topology

end openKerHom

end OpenKerHom

end TauCeti
