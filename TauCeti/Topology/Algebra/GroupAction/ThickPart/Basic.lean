/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.OpenMapping

/-!
# The thin part of a group action

`Continuous.isProperMap_of_isCompact_compl_thinPart` gives a properness criterion
for equivariant maps. The closed orbit step in the work of Margulis and Tomanov
motivates the application. The criterion applies to the orbit map from a subgroup
modulo a stabilizer. Properness gives a closed image.

The thin part for a set `U` consists of the points fixed by a nonidentity
element of `U`. For an action with open orbit maps, the thin part is open if `U` is open.
For a locally compact group and an identity neighborhood `U`, one compact identity
neighborhood gives injective orbit charts at every point outside the thin part.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups over
  local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10, pp. 386–387.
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

/-- For a monoid action, if the stabilizer of `x` is discrete, the thin part of some
neighborhood of the identity misses `x`. -/
theorem exists_notMem_thinPart_of_discreteTopology_stabilizer {G X : Type*}
    [Monoid G] [MulAction G X] [TopologicalSpace G] (x : X)
    [DiscreteTopology (stabilizerSubmonoid G x)] :
    ∃ U ∈ 𝓝 (1 : G), x ∉ thinPart X U := by
  have hd : IsDiscrete (stabilizerSubmonoid G x : Set G) :=
    isDiscrete_iff_discreteTopology.mpr inferInstance
  obtain ⟨U, hu, hU⟩ :=
    nhds_inter_eq_singleton_of_mem_discrete hd (stabilizerSubmonoid G x).one_mem
  refine ⟨U, hu, mem_compl_thinPart_iff.mpr fun g hg hx ↦ ?_⟩
  have h : g ∈ U ∩ (stabilizerSubmonoid G x : Set G) := ⟨hg, hx⟩
  rwa [hU, mem_singleton_iff] at h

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

open MulAction in
/-- A continuous equivariant map to a Hausdorff space is proper if each target
point locally avoids a thin part whose complement in the source is compact. -/
theorem Continuous.isProperMap_of_isCompact_compl_thinPart
    {G X Y : Type*} [One G] [SMul G X] [SMul G Y] [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f)
    (he : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (h : ∀ y : Y, ∃ U : Set G, IsCompact (thinPart X U)ᶜ ∧
      ∀ᶠ z in 𝓝 y, z ∉ thinPart Y U) : IsProperMap f := by
  refine isProperMap_iff_ultrafilter_of_t2.mpr ⟨hf, ?_⟩
  intro l y hy
  obtain ⟨U, hU, havoid⟩ := h y
  have hmem : (thinPart X U)ᶜ ∈ l := by
    filter_upwards [hy.eventually havoid] with x hx
    apply mem_compl_thinPart_iff.mpr
    intro g hg hfix
    exact mem_compl_thinPart_iff.mp hx g hg ((he g x).symm.trans (congrArg f hfix))
  obtain ⟨x, -, hx⟩ := isCompact_iff_ultrafilter_le_nhds'.mp hU l hmem
  exact ⟨x, hx⟩
