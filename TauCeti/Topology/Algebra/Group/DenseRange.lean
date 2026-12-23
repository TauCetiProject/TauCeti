/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Image
public import Mathlib.Topology.Algebra.Group.Neighborhood
public import Mathlib.Topology.Maps.OpenQuotient

/-!
# Approximation along dense maps into topological groups

A subset of a topological group with dense image under an open quotient homomorphism has dense
product with the kernel, and a dense subset meets every coset of an open subgroup.

Moreover, a dense map into a topological additive group approximates a finite set in both
directions, while retaining prescribed small elements in the source. A separate element can be
approximated in the same neighbourhood. This supplies the finite data for perturbing
rational presentations, with padding chosen to generate an open ideal or contain a unit.
-/

public section

open Topology
open scoped Pointwise

section Mul

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- For a homomorphism `f` that is an open quotient map, the product of a set `s` with the kernel
of `f` is dense exactly when the image of `s` is dense. -/
@[to_additive /-- For a homomorphism `f` of additive groups that is an open
quotient map, the sum of a set `s` with the kernel of `f` is dense exactly when the image of `s` is
dense. -/]
theorem IsOpenQuotientMap.dense_mul_ker_iff {H : Type*} [Group H] [TopologicalSpace H]
    {f : G →* H} (hf : IsOpenQuotientMap f) (s : Set G) :
    Dense (s * (f.ker : Set G)) ↔ Dense (f '' s) := by
  have h : s * (f.ker : Set G) = f ⁻¹' (f '' s) := by
    ext x
    simp only [Set.mem_mul, SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, by rw [map_mul, hb, mul_one]⟩
    · rintro ⟨a, ha, hax⟩
      exact ⟨a, ha, a⁻¹ * x, by rw [map_mul, map_inv, hax, inv_mul_cancel],
        mul_inv_cancel_left a x⟩
  rw [h, hf.dense_preimage_iff]

/-- If `f` has dense range in `G` and `U` is an open subgroup, then every element of `G` is a
product `f x * u` with `u ∈ U`. -/
@[to_additive /-- If `f` has dense range in the additive group `G` and `U` is an open
additive subgroup, then every element of `G` is a sum `f x + u` with `u ∈ U`. -/]
theorem DenseRange.exists_mul_eq [ContinuousConstSMul G G] {X : Type*} {f : X → G}
    (hf : DenseRange f) {U : Subgroup G} (hU : IsOpen (U : Set G)) (g : G) :
    ∃ x, ∃ u ∈ U, f x * u = g := by
  obtain ⟨x, hx⟩ := hf.exists_mem_open (hU.smul g) ⟨g, 1, U.one_mem, mul_one g⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at hx
  exact ⟨x, (f x)⁻¹ * g, by simpa using U.inv_mem hx, mul_inv_cancel_left _ g⟩

end Mul

/-- A finite set containing zero and a separate element admit approximations along a dense map,
within a neighbourhood of zero. The approximating finite set may be required to contain
any prescribed finite set whose image lies in that neighbourhood. Both directions of
approximation are retained, so adjoining these small elements introduces no new bounds. -/
theorem DenseRange.exists_finset_superset_forall_sub_mem {R B : Type*}
    [AddGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    {φ : R → B} (hφ : DenseRange φ) {V : Set B} (hV : V ∈ 𝓝 0) {T : Finset B}
    (hT : 0 ∈ T) (S : Finset R) (hS : ∀ x ∈ S, φ x ∈ V) (s : B) :
    ∃ (T' : Finset R) (s' : R), S ⊆ T' ∧
      (∀ t ∈ T, ∃ u ∈ T', t - φ u ∈ V) ∧
      (∀ u ∈ T', ∃ t ∈ T, φ u - t ∈ V) ∧ s - φ s' ∈ V := by
  classical
  have happrox : ∀ b : B, ∃ x : R, φ x - b ∈ V ∧ b - φ x ∈ V := fun b ↦ by
    simpa using mem_closure_iff_nhds_zero.mp (hφ b) _
      (Filter.inter_mem hV (neg_mem_nhds_zero B hV))
  choose a ha ha' using happrox
  refine ⟨T.image a ∪ S, a s, Finset.subset_union_right,
    fun t ht ↦ ⟨a t, by grind, ha' t⟩, fun u hu ↦ ?_, ha' s⟩
  -- The prescribed small elements are close to zero, which belongs to the target set.
  obtain hu | hu := Finset.mem_union.mp hu
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨t, ht, ha t⟩
  · exact ⟨0, hT, by simpa using hS u hu⟩
