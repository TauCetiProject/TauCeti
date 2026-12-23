/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import TauCeti.Topology.Homeomorph.Iterate
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Algebra.Group.Pointwise
import TauCeti.Topology.Compactness.Compact

/-!
# Connected neighborhoods for expanding group automorphisms

Suppose every orbit of `D.symm` tends to the identity in a locally compact,
locally connected group. Every compact set lies in the interior of a compact,
connected, symmetric neighborhood `B` of the identity that `D.symm` maps into itself.
The nested forward images of `B` give connected windows for exit arguments and
for doubling and Følner estimates.

## References

* G. A. Margulis and G. M. Tomanov, Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces, Invent. Math. 116 (1994), Definition 7.1
  and Lemmas 7.2–7.3, pp. 370–372, and Proposition 8.3, pp. 378–380.
  These results motivate the expanding windows. The construction here uses the Baire
  theorem and the connected component of the identity.
-/

public section

open Filter Set
open scoped Topology Pointwise

namespace ContinuousMulEquiv

variable {H : Type*} [Group H] [TopologicalSpace H] {D : H ≃ₜ* H}

private theorem mapsTo_mul_inv {S : Set H} (hs : MapsTo D.symm S S) :
    MapsTo D.symm (S * S⁻¹) (S * S⁻¹) := by
  rw [mapsTo_iff_image_subset, Set.image_mul, Set.image_inv]
  exact Set.mul_subset_mul hs.image_subset (Set.inv_subset_inv.mpr hs.image_subset)

variable [IsTopologicalGroup H] [LocallyCompactSpace H]

private theorem exists_stable_set (hD : ∀ u, Tendsto (fun n ↦ D.symm^[n] u) atTop (𝓝 1)) :
    ∃ A : Set H, IsCompact A ∧ (interior A).Nonempty ∧ MapsTo D.symm A A := by
  obtain ⟨K, h1, hK, hclosed⟩ := exists_mem_nhds_isCompact_isClosed (1 : H)
  let A := fun n : ℕ ↦ ⋂ m ≥ n, D.symm^[m] ⁻¹' K
  have hc (n) : IsClosed (A n) := isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦
    hclosed.preimage ((map_continuous D.symm).iterate m)
  have hall : ⋃ n, A n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := eventually_atTop.1 ((hD x).eventually (eventually_mem_set.mpr h1))
    exact mem_iUnion.mpr ⟨n, mem_iInter₂.mpr hn⟩
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed hc hall
  refine ⟨A n, (hK.image ((map_continuous D).iterate n)).of_isClosed_subset (hc n) ?_, hn, ?_⟩
  · rw [congrFun (Set.image_eq_preimage_of_inverse
      (Function.LeftInverse.iterate (g := D.symm) (f := D) D.symm_apply_apply n)
      (Function.RightInverse.iterate (g := D.symm) (f := D) D.apply_symm_apply n)) K]
    exact iInter₂_subset n le_rfl
  · intro u hu
    refine mem_iInter₂.mpr fun m hm ↦ ?_
    simpa only [mem_preimage, Function.iterate_succ_apply] using
      (mem_iInter₂.mp hu (m + 1) (hm.trans m.le_succ) : u ∈ D.symm^[m + 1] ⁻¹' K)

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
  have hd : MapsTo D.symm E E := mapsTo_mul_inv ha
  refine ⟨connectedComponentIn E 1, hE.connectedComponentIn 1, connectedComponentIn_mem_nhds h1,
    isPreconnected_connectedComponentIn, ?_⟩
  simpa only [map_one] using
    (((map_continuous D.symm).continuousOn.mapsTo_connectedComponentIn
      (mem_of_mem_nhds h1)).mono_right (connectedComponentIn_mono _ hd.image_subset))

/-- Suppose every orbit of `D.symm` tends to the identity in a locally compact,
locally connected group. Every compact set lies in the interior of a compact, connected,
symmetric neighborhood `B` of the identity such that `D.symm` maps `B` into itself. -/
theorem exists_isCompact_isConnected_mapsTo_symm [LocallyConnectedSpace H]
    (hD : ∀ u, Tendsto (fun n ↦ D.symm^[n] u) atTop (𝓝 1)) {K : Set H} (hK : IsCompact K) :
    ∃ B : Set H, IsCompact B ∧ IsConnected B ∧ B⁻¹ = B ∧ B ∈ 𝓝 1 ∧
      MapsTo D.symm B B ∧ K ⊆ interior B := by
  obtain ⟨F, hf, h1, hc, hs⟩ := exists_connected_set hD
  -- The underlying homeomorphism and its inverse act by the same maps as D and D.symm.
  obtain ⟨n, hn⟩ :=
    D.toHomeomorph.exists_subset_interior_image_iterate hD h1 hs (hK.insert (1 : H))
  let J := D^[n] '' F
  have hj : IsCompact J := hf.image ((map_continuous D).iterate n)
  have hjc : IsPreconnected J := hc.image _ ((map_continuous D).iterate n).continuousOn
  have hj1 : J ∈ 𝓝 1 := mem_interior_iff_mem_nhds.mp (hn (mem_insert ..))
  have hcomm : Function.Commute D D.symm := fun x ↦ by
    rw [D.apply_symm_apply, D.symm_apply_apply]
  have hjs : MapsTo D.symm J J := Function.Semiconj.mapsTo_image (hcomm.iterate_left n) hs
  have hsub : J ⊆ J * J⁻¹ := fun y hy ↦
    ⟨y, hy, 1, mem_inv.mpr (by rw [inv_one]; exact mem_of_mem_nhds hj1), mul_one _⟩
  refine ⟨J * J⁻¹, hj.mul hj.inv, ⟨⟨1, hsub (mem_of_mem_nhds hj1)⟩, ?_⟩, ?_,
    mem_of_superset hj1 hsub, ?_, (subset_insert _ _).trans (hn.trans (interior_mono hsub))⟩
  · have hi : IsPreconnected J⁻¹ := by
      simpa only [image_inv_eq_inv] using hjc.image _ continuous_inv.continuousOn
    rw [← image_mul_prod]
    exact (hjc.prod hi).image _ continuous_mul.continuousOn
  · rw [mul_inv_rev, inv_inv]
  · exact mapsTo_mul_inv hjs

end ContinuousMulEquiv
