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
element of `U`. For an action with open orbit maps, the thin part is open if `U` is open.
For a locally compact group and an identity neighborhood `U`, one compact identity
neighborhood gives injective orbit charts at every point outside the thin part.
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

/-- `x` lies in the thin part if and only if some nonidentity element of `U` fixes `x`. -/
@[simp] theorem mem_thinPart_iff :
    x ∈ thinPart X U ↔ ∃ g ∈ U, g ≠ 1 ∧ g • x = x := (Iff.rfl)

/-- Outside the thin part, only the identity can fix `x` in `U`. -/
theorem mem_compl_thinPart_iff :
    x ∈ (thinPart X U)ᶜ ↔ ∀ g ∈ U, g • x = x → g = 1 := by
  rw [mem_compl_iff, mem_thinPart_iff]
  exact ⟨fun h g hg hx ↦ Classical.byContradiction fun hn ↦ h ⟨g, hg, hn, hx⟩,
    fun h ⟨g, hg, hn, hx⟩ ↦ hn (h g hg hx)⟩

/-- Enlarging the set of allowed stabilizer elements enlarges the thin part. -/
@[gcongr] theorem thinPart_mono {V : Set G} (h : U ⊆ V) : thinPart X U ⊆ thinPart X V := by
  rintro y ⟨g, hg, hne, hy⟩
  exact ⟨g, h hg, hne, hy⟩

@[simp] theorem thinPart_empty : thinPart X (∅ : Set G) = ∅ := by
  ext
  simp

end

variable {G X : Type*} [Group G] [MulAction G X] {U : Set G} {x : X}

open scoped Pointwise in
/-- Away from the thin part, the orbit map is injective on each set whose
pairwise quotients lie in `U`. -/
theorem injOn_smul_of_notMem_thinPart {V : Set G} (hV : V⁻¹ * V ⊆ U) (hx : x ∉ thinPart X U) :
    InjOn (· • x) V := by
  intro g hg h hh heq
  have hi := mem_compl_thinPart_iff.mp hx _ (hV (mul_mem_mul (inv_mem_inv.mpr hh) hg))
  exact (inv_mul_eq_one.mp (hi (by rw [mul_smul]; exact inv_smul_eq_iff.mpr heq))).symm

/-- Translating the base point conjugates the set of possible stabilizer elements. -/
theorem smul_mem_thinPart_iff (a : G) :
    a • x ∈ thinPart X U ↔ x ∈ thinPart X ((fun g ↦ a * g * a⁻¹) ⁻¹' U) := by
  constructor
  · rintro ⟨g, hg, hne, hx⟩
    refine ⟨a⁻¹ * g * a, ?_, ?_, ?_⟩
    · simpa [mem_preimage, mul_assoc] using hg
    · have h : a⁻¹ * g * (a⁻¹)⁻¹ ≠ 1 := conj_eq_one_iff.not.mpr hne
      simpa only [inv_inv] using h
    · simp [mul_smul, hx]
  rintro ⟨g, hg, hne, hx⟩
  exact ⟨_, hg, conj_eq_one_iff.not.mpr hne, by simp [mul_smul, hx]⟩

open scoped Pointwise in
/-- The interior of one compact identity neighborhood gives injective orbit charts
at every point outside the thin part. No topology on the acted-on set is required. -/
theorem exists_isCompact_forall_mem_compl_thinPart_injOn_smul
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] (hU : U ∈ 𝓝 1) :
    ∃ K : Set G, IsCompact K ∧ 1 ∈ interior K ∧
      ∀ y ∈ (thinPart X U)ᶜ, InjOn (fun g : G ↦ g • y) (interior K) := by
  obtain ⟨V, hV, _, hv, hsub⟩ := exists_closed_nhds_one_inv_eq_mul_subset hU
  obtain ⟨K, hK, hK1, hKV⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hV)
  have hinj (y : X) (hy : y ∈ (thinPart X U)ᶜ) :
      InjOn (fun g : G ↦ g • y) (interior K) := by
    apply injOn_smul_of_notMem_thinPart _ hy
    have hm : interior K ⊆ V := interior_subset.trans (hKV.trans interior_subset)
    exact (Set.mul_subset_mul (show (interior K)⁻¹ ⊆ V by
      rw [← hv]; exact Set.inv_subset_inv.mpr hm) hm).trans hsub
  exact ⟨K, hK, hK1, hinj⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]

/-- If every orbit map is open, then the thin part of an open set is open. -/
theorem isOpen_thinPart (ho : ∀ x : X, IsOpenMap (fun g : G ↦ g • x)) (hU : IsOpen U) :
    IsOpen (thinPart X U) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨g, hg, hne, hx⟩ := mem_thinPart_iff.mp hx
  have hc : Continuous (fun a : G ↦ a * g * a⁻¹) := by fun_prop
  have h : ∀ᶠ a : G in 𝓝 1, a * g * a⁻¹ ∈ U :=
    hc.continuousAt (hU.mem_nhds (by simpa))
  have him := (ho x).image_mem_nhds h
  rw [one_smul] at him
  refine mem_of_superset him ?_
  rintro _ ⟨a, ha, rfl⟩
  exact (smul_mem_thinPart_iff a).mpr ⟨g, ha, hne, hx⟩

end MulAction
