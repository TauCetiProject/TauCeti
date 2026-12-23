/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Connected neighborhoods for expanding group automorphisms

Suppose that every inverse orbit of a continuous automorphism `D` tends
to the identity. In a locally compact and locally connected Hausdorff
group, each compact set lies in the interior of a compact connected
symmetric neighborhood `B` of the identity with `D.symm '' B ⊆ B`.

The Baire theorem gives a compact set with nonempty interior that is
stable under the inverse. Take differences and then the identity
component to obtain a connected neighborhood. Its forward images
increase and cover each compact set after finitely many steps.
-/

public section

open Filter Set
open scoped Topology Pointwise

namespace ContinuousMulEquiv

variable {H : Type*} [Group H] [TopologicalSpace H] {D : H ≃ₜ* H} {B : Set H}

theorem image_iterate_eq_preimage_symm (D : H ≃ₜ* H) (n : ℕ) (K : Set H) :
    D^[n] '' K = D.symm^[n] ⁻¹' K := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ((Function.LeftInverse.iterate (g := D.symm) (f := D) D.symm_apply_apply n u).symm ▸
      hu : D.symm^[n] (D^[n] u) ∈ K)
  · intro hx
    exact ⟨_, hx, Function.LeftInverse.iterate (g := D) (f := D.symm) D.apply_symm_apply n x⟩

/-- The forward images of an inverse invariant set increase with the iterate. -/
theorem monotone_image_iterate (hB : MapsTo D.symm B B) :
    Monotone (fun n ↦ D^[n] '' B) := by
  apply monotone_nat_of_le_succ
  intro n
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, hB hx, by rw [Function.iterate_succ_apply, D.apply_symm_apply]⟩

/-- A compact set lies in the interior of some forward image of any
neighborhood that is stable under the inverse. -/
theorem exists_subset_interior_image_iterate
    (hD : ∀ u, Tendsto (fun n ↦ D.symm^[n] u) atTop (𝓝 1))
    (h1 : B ∈ 𝓝 1) (hB : MapsTo D.symm B B) {K : Set H} (hk : IsCompact K) :
    ∃ n : ℕ, K ⊆ interior (D^[n] '' B) := by
  have hall : K ⊆ ⋃ n, interior (D^[n] '' B) := by
    intro x _
    obtain ⟨n, hn⟩ := ((hD x).eventually (eventually_mem_set.mpr
      (interior_mem_nhds.mpr h1))).exists
    refine mem_iUnion.mpr ⟨n, ?_⟩
    rw [image_iterate_eq_preimage_symm]
    exact (isOpen_interior.preimage (show Continuous D.symm^[n] from
      D.symm.continuous.iterate n)).subset_interior_iff.mpr (preimage_mono interior_subset) hn
  exact hk.elim_directed_cover _ (fun _ ↦ isOpen_interior) hall
    (show Monotone fun n ↦ interior (D^[n] '' B) from
      fun _ _ hn ↦ interior_mono (monotone_image_iterate hB hn)).directed_le

variable [LocallyCompactSpace H] [T2Space H]

private theorem exists_stable_set (hD : ∀ u, Tendsto (fun n ↦ D.symm^[n] u) atTop (𝓝 1)) :
    ∃ A : Set H, IsCompact A ∧ (interior A).Nonempty ∧ ∀ u ∈ A, D.symm u ∈ A := by
  obtain ⟨K, hK, h1⟩ := exists_compact_mem_nhds (1 : H)
  let A := fun n : ℕ ↦ ⋂ m ≥ n, D.symm^[m] ⁻¹' K
  have hc (n) : IsClosed (A n) := isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦
    hK.isClosed.preimage (D.symm.continuous.iterate m)
  have hall : ⋃ n, A n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := eventually_atTop.1 ((hD x).eventually (eventually_mem_set.mpr h1))
    exact mem_iUnion.mpr ⟨n, mem_iInter₂.mpr hn⟩
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed hc hall
  refine ⟨A n, (hK.image (D.continuous.iterate n)).of_isClosed_subset (hc n) ?_, hn, ?_⟩
  · change A n ⊆ D^[n] '' K
    rw [image_iterate_eq_preimage_symm]
    exact iInter₂_subset n le_rfl
  · intro u hu
    refine mem_iInter₂.mpr fun m hm ↦ ?_
    simpa only [mem_preimage, Function.iterate_succ_apply] using
      (mem_iInter₂.mp hu (m + 1) (hm.trans m.le_succ) : u ∈ D.symm^[m + 1] ⁻¹' K)

variable [IsTopologicalGroup H]

private theorem exists_connected_set [LocallyConnectedSpace H]
    (hD : ∀ u, Tendsto (fun n ↦ D.symm^[n] u) atTop (𝓝 1)) :
    ∃ F : Set H, IsCompact F ∧ F ∈ 𝓝 1 ∧ IsPreconnected F ∧ MapsTo D.symm F F := by
  obtain ⟨A, hA, ⟨x, hx⟩, ha⟩ := exists_stable_set hD
  let E := A * A⁻¹
  have hE : IsCompact E := hA.mul hA.inv
  have h1 : E ∈ 𝓝 1 := by
    have ht : ∀ᶠ z in 𝓝 (1 : H), z * x ∈ A :=
      (continuous_mul_const x).continuousAt (by simpa using mem_interior_iff_mem_nhds.mp hx)
    filter_upwards [ht] with z hz
    exact ⟨_, hz, x⁻¹, inv_mem_inv.mpr (interior_subset hx), mul_inv_cancel_right z x⟩
  have hd : MapsTo D.symm E E := by
    rintro _ ⟨a, h1, b, h2, rfl⟩
    rw [map_mul]
    exact mul_mem_mul (ha a h1) (mem_inv.mpr (by rw [← map_inv]; exact ha _ h2))
  let F := closure (connectedComponentIn E 1)
  have hf : IsCompact F := hE.of_isClosed_subset isClosed_closure
    (closure_minimal (connectedComponentIn_subset E 1) hE.isClosed)
  have hf1 : F ∈ 𝓝 1 := mem_of_superset (connectedComponentIn_mem_nhds h1) subset_closure
  have hdf : MapsTo D.symm F F := by
    apply MapsTo.closure _ (show Continuous D.symm from D.symm.continuous)
    let R := connectedComponentIn E 1
    have hR : IsPreconnected R := isPreconnected_connectedComponentIn
    have hR1 : 1 ∈ D.symm '' R :=
      ⟨1, mem_of_mem_nhds (connectedComponentIn_mem_nhds h1), map_one D.symm⟩
    have hc := hR.image D.symm D.symm.continuous.continuousOn
    have hs : D.symm '' R ⊆ E := image_subset_iff.mpr fun _ hy ↦
      hd (connectedComponentIn_subset E 1 hy)
    exact image_subset_iff.mp (hc.subset_connectedComponentIn hR1 hs)
  exact ⟨F, hf, hf1, isPreconnected_connectedComponentIn.closure, hdf⟩

/-- Each compact set lies inside a compact, connected and symmetric
neighborhood of the identity that is stable under the inverse of `D`. -/
theorem exists_isCompact_isConnected_mapsTo_symm [LocallyConnectedSpace H]
    (hD : ∀ u, Tendsto (fun n ↦ D.symm^[n] u) atTop (𝓝 1)) {K : Set H} (hK : IsCompact K) :
    ∃ B : Set H, IsCompact B ∧ IsConnected B ∧ B⁻¹ = B ∧ B ∈ 𝓝 1 ∧
      MapsTo D.symm B B ∧ K ⊆ interior B := by
  obtain ⟨F, hf, h1, hc, hs⟩ := exists_connected_set hD
  obtain ⟨n, hn⟩ := exists_subset_interior_image_iterate hD h1 hs (hK.insert (1 : H))
  let J := D^[n] '' F
  have hj : IsCompact J := hf.image (D.continuous.iterate n)
  have hjc : IsPreconnected J := hc.image _ (D.continuous.iterate n).continuousOn
  have hj1 : J ∈ 𝓝 1 := mem_interior_iff_mem_nhds.mp (hn (mem_insert ..))
  have hjs : MapsTo D.symm J J := by
    unfold J
    rw [image_iterate_eq_preimage_symm]
    intro x hx
    change D.symm^[n] (D.symm x) ∈ F
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    exact hs hx
  have hsub : J ⊆ J * J⁻¹ := fun y hy ↦
    ⟨y, hy, 1, mem_inv.mpr (by rw [inv_one]; exact mem_of_mem_nhds hj1), mul_one _⟩
  refine ⟨J * J⁻¹, hj.mul hj.inv, ⟨⟨1, hsub (mem_of_mem_nhds hj1)⟩, ?_⟩, ?_,
    mem_of_superset hj1 hsub, ?_, (subset_insert _ _).trans (hn.trans (interior_mono hsub))⟩
  · have hi : IsPreconnected J⁻¹ := by
      simpa only [image_inv_eq_inv] using hjc.image _ continuous_inv.continuousOn
    rw [show J * J⁻¹ = _ from (image_prod (· * ·) (s := J) (t := J⁻¹)).symm]
    exact (hjc.prod hi).image _ continuous_mul.continuousOn
  · rw [mul_inv_rev, inv_inv]
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [map_mul]
    exact mul_mem_mul (hjs ha) (mem_inv.mpr (by rw [← map_inv]; exact hjs hb))

end ContinuousMulEquiv
