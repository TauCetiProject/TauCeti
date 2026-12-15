/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.OpenMapping

/-!
# The thin part of a group action

The thin part for a set `U` consists of the points fixed by a nonidentity
element of `U`. For a continuous transitive action of a σ-compact group
on a Hausdorff Baire space, the thin part is open if `U` is open.
-/

public section

open Filter Set
open scoped Topology

namespace MulAction

section

variable {G : Type*} [One G]

/-- Points with a nonidentity stabilizer element in a prescribed set. -/
def thinPart (X : Type*) [SMul G X] (U : Set G) : Set X :=
  {x | ∃ g ∈ U, g ≠ 1 ∧ g • x = x}

/-- The thin part is the set of points fixed by a nonidentity element of `U`. -/
theorem thinPart_def (X : Type*) [SMul G X] (U : Set G) :
    thinPart X U = {x | ∃ g ∈ U, g ≠ 1 ∧ g • x = x} := (rfl)

variable {X : Type*} [SMul G X] {U : Set G} {x : X}

/-- A nonidentity element of `U` fixes each point of the thin part. -/
@[simp] theorem mem_thinPart_iff :
    x ∈ thinPart X U ↔ ∃ g ∈ U, g ≠ 1 ∧ g • x = x := (Iff.rfl)

/-- Outside the thin part, only the identity can fix `x` in `U`. -/
theorem mem_compl_thinPart_iff :
    x ∈ (thinPart X U)ᶜ ↔ ∀ g ∈ U, g • x = x → g = 1 := by
  rw [mem_compl_iff, mem_thinPart_iff]
  exact ⟨fun h g hg hx ↦ Classical.byContradiction fun hn ↦ h ⟨g, hg, hn, hx⟩,
    fun h ⟨g, hg, hn, hx⟩ ↦ hn (h g hg hx)⟩

end

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [SigmaCompactSpace G] [T2Space X]
  [MulAction.IsPretransitive G X]

/-- The points fixed by some nonidentity element of an open set `U`
form an open set. -/
theorem isOpen_thinPart [BaireSpace X] {U : Set G} (hU : IsOpen U) : IsOpen (thinPart X U) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨g, hg, hne, hx⟩ := mem_thinPart_iff.mp hx
  have hc : Continuous (fun a : G ↦ a * g * a⁻¹) := by fun_prop
  have h : ∀ᶠ a : G in 𝓝 1, a * g * a⁻¹ ∈ U :=
    hc.continuousAt (hU.mem_nhds (by simpa))
  have ho : IsOpenMap (fun a : G ↦ a • x) := isOpenMap_smul_of_sigmaCompact x
  have him := ho.image_mem_nhds h
  rw [one_smul] at him
  refine mem_of_superset him ?_
  rintro _ ⟨a, ha, rfl⟩
  refine mem_thinPart_iff.mpr ⟨_, ha, ?_, by simp [mul_smul, hx]⟩
  exact conj_eq_one_iff.not.mpr hne

end MulAction
