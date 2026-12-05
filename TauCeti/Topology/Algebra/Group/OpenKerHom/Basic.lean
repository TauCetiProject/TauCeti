/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.LocallyFinite
public import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Homomorphisms with open kernel

`TauCeti.openKerHom G A` is the subgroup of homomorphisms `G →* A` with open kernel.
For compact `G`, the `TauCeti.Group.IsLocallyFinite` instance makes every finitely generated
subgroup finite, since each open-kernel homomorphism has finite order.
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

end OpenKerHom

end TauCeti
