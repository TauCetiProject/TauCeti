/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.LocallyFinite
public import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.Topology.Algebra.Group.DenseRange

/-!
# Homomorphisms with open kernel

`TauCeti.openKerHom G A` is the subgroup of homomorphisms `G →* A` with open kernel.
For compact `G`, the `TauCeti.Group.IsLocallyFinite` instance makes every finitely generated
subgroup finite, since each open-kernel homomorphism has finite order.

`TauCeti.exists_mem_openKerHom_comp_eq_of_denseRange` extends a homomorphism `φ : H →* A` along a
homomorphism `f : H →* G` with dense range, if `φ` is trivial on the preimage of an open normal
subgroup of `G`.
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

/-- **Extension along a homomorphism with dense range.** Let `f : H →* G` have dense range and let
`V` be an open normal subgroup of `G`. A homomorphism `φ : H →* A` which is trivial on the preimage
of `V` extends along `f` to a homomorphism `G →* A` with open kernel, since `H` maps onto
`G ⧸ V`. -/
theorem exists_mem_openKerHom_comp_eq_of_denseRange {G A H : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CommGroup A] [Group H] {f : H →* G} (hf : DenseRange f)
    {V : Subgroup G} [V.Normal] (hV : IsOpen (V : Set G)) {φ : H →* A} (h : V.comap f ≤ φ.ker) :
    ∃ χ ∈ openKerHom G A, χ.comp f = φ := by
  let q := (QuotientGroup.mk' V).comp f
  have hq : Function.Surjective q := fun y ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨x, u, hu, rfl⟩ := hf.exists_mul_eq hV g
    exact ⟨x, by simpa [q] using hu⟩
  have hker : q.ker ≤ φ.ker := by rwa [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  refine ⟨(q.liftOfSurjective hq ⟨φ, hker⟩).comp (QuotientGroup.mk' V), mem_openKerHom.mpr ?_, ?_⟩
  · refine Subgroup.isOpen_mono ?_ hV
    rw [← MonoidHom.comap_ker]
    exact fun v hv ↦ by simp [(QuotientGroup.eq_one_iff v).mpr hv]
  · rw [MonoidHom.comp_assoc]
    exact q.liftOfRightInverse_comp _ _ ⟨φ, hker⟩

end TauCeti
