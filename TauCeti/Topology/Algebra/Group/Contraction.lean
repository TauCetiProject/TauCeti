/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Baire.Lemmas

/-!
# Uniform contraction on compact sets

Suppose continuous homomorphisms from a Baire group converge pointwise to the
constant map with value one. Then convergence is uniform on each compact set.
This gives the uniform contraction of the inverse maps for expanding Følner windows.
If the windows expand from a compact neighborhood of one, they cover the group.
-/

public section

open Filter Set Topology
open scoped Pointwise

/-- If inverse automorphisms converge pointwise to one, the forward images
of a compact neighborhood of one give a countable compact cover. -/
theorem IsCompact.sigmaCompactSpace_of_tendsto_symm
    {H : Type*} [Mul H] [One H] [TopologicalSpace H] {e : ℕ → H ≃ₜ* H}
    {K : Set H} (hK : IsCompact K) (h1 : K ∈ 𝓝 1)
    (he : ∀ x, Tendsto (fun n ↦ (e n).symm x) atTop (𝓝 1)) : SigmaCompactSpace H := by
  refine ⟨⟨fun n ↦ e n '' K, fun n ↦ hK.image (e n).continuous, ?_⟩⟩
  apply eq_univ_of_forall
  intro x
  obtain ⟨n, hn⟩ := ((he x).eventually (eventually_mem_set.mpr h1)).exists
  exact mem_iUnion.mpr ⟨n, _, hn, (e n).apply_symm_apply x⟩

namespace TauCeti

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [BaireSpace H] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {e : ℕ → H →ₜ* G}

private theorem eventually_mapsTo_nhds_one
    (he : ∀ x, Tendsto (fun n ↦ e n x) atTop (𝓝 1)) {U : Set G} (hU : U ∈ 𝓝 1) :
    ∃ W ∈ 𝓝 (1 : H), ∀ᶠ n in atTop, MapsTo (e n) W U := by
  obtain ⟨V, hV, hc, hi, hmul⟩ := exists_closed_nhds_one_inv_eq_mul_subset hU
  let A := fun j : ℕ ↦ ⋂ n ≥ j, e n ⁻¹' V
  have hclosed (j) : IsClosed (A j) := isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
    hc.preimage (e n).continuous
  have hall : ⋃ j, A j = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨j, hj⟩ := eventually_atTop.mp ((he x).eventually (eventually_mem_set.mpr hV))
    exact mem_iUnion.mpr ⟨j, mem_iInter₂.mpr hj⟩
  obtain ⟨j, y, hy⟩ := nonempty_interior_of_iUnion_of_closed hclosed hall
  refine ⟨(y * ·) ⁻¹' A j, (continuous_const_mul y).continuousAt ?_, ?_⟩
  · simpa only [mul_one] using mem_interior_iff_mem_nhds.mp hy
  filter_upwards [eventually_ge_atTop j] with n hn x hx
  have hy' : e n y ∈ V := mem_iInter₂.mp (interior_subset hy : y ∈ A j) n hn
  have hx' : e n (y * x) ∈ V := mem_iInter₂.mp hx n hn
  have hinv : (e n y)⁻¹ ∈ V := by rw [← hi]; exact inv_mem_inv.mpr hy'
  simpa only [map_mul, inv_mul_cancel_left] using hmul (mul_mem_mul hinv hx')

/-- Continuous homomorphisms from a Baire group that converge pointwise to one
converge uniformly on each compact set. -/
theorem eventually_mapsTo_of_tendsto_one
    (he : ∀ x, Tendsto (fun n ↦ e n x) atTop (𝓝 1))
    {K : Set H} {U : Set G} (hk : IsCompact K) (hu : U ∈ 𝓝 1) :
    ∀ᶠ n in atTop, MapsTo (e n) K U := by
  obtain ⟨V, hv, h1, hmul⟩ := exists_open_nhds_one_mul_subset hu
  obtain ⟨W, hw, hW⟩ := eventually_mapsTo_nhds_one he (hv.mem_nhds h1)
  obtain ⟨s, hs⟩ := compact_covered_by_mul_left_translates hk
    ⟨1, mem_interior_iff_mem_nhds.mpr hw⟩
  have ht : ∀ᶠ n in atTop, ∀ x ∈ s, e n x⁻¹ ∈ V :=
    (eventually_all_finite s.finite_toSet).mpr fun x _ ↦
      (he x⁻¹).eventually (hv.eventually_mem h1)
  filter_upwards [hW, ht] with n hn hnv y hy
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (hs hy)
  have hz : e n (x * y) ∈ V := hn hxy
  simpa only [← map_mul, inv_mul_cancel_left] using hmul (mul_mem_mul (hnv x hx) hz)

end TauCeti
