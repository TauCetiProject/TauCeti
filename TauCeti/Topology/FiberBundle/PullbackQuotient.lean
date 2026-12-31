/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Pullback

/-!
# Quotient maps from pullbacks of fibre bundles

Let `E` be a topological family over `B`, `f : B' → B` a map, and
`Pullback.lift f : TotalSpace F (f *ᵖ E) → TotalSpace F E` the canonical lift from the pullback
bundle to `E`. Mathlib's `Bundle.Pullback.isOpenMap_lift` proves that `Pullback.lift f` is open
when `f` is open (and gives the quotient covering-map statement for quotient covering maps). This
file proves the complementary **closed-map** statement needed for the mapping-torus classification
of `SurfaceBundlesAndMappingClassGroupsOfSpheres` §5.3:

if `f` is a closed map with finite fibres, then `Pullback.lift f` is a **quotient map** on total
spaces.

The argument is the standard finite-fibre compactness argument: for an open set `O` in the pullback
total space and a point `x` in the image of `O`, every lift of `x` has a product neighbourhood
`A_z × B_z ⊆ (proj, lift)⁻¹ O`. Taking the union of the `A_z`, the complement of its image under
the closed map `f` is a neighbourhood of `x.proj`; intersecting the `B_z` with the preimage of
that neighbourhood gives a neighbourhood of `x` contained in `lift '' O`. This is precisely the
step used when the base is the unit interval mapping to the circle by `t ↦ t mod 1`, where `f` is
closed with fibres of size at most two (and is *not* open at the endpoints): it makes the map from
the closed-interval mapping torus to a bundle over the circle a quotient map, and hence a
homeomorphism once it is known to be bijective.

## Main result

* `Bundle.Pullback.isQuotientMap_lift_of_isClosedMap`: the canonical lift of a fibre bundle along
  a closed map with finite fibres is a quotient map.
-/

public section

noncomputable section

open Bundle Set Topology

namespace Bundle.Pullback

/-- **The pullback of a fibre bundle along a closed map with finite fibres is a quotient map on
total spaces.** Let `E` be a topological family over `B` with continuous projection, and let
`f : B' → B` be a continuous surjection that is closed and has finite fibres. Then the canonical
map `Pullback.lift f : TotalSpace F (f *ᵖ E) → TotalSpace F E` is a quotient map. -/
theorem isQuotientMap_lift_of_isClosedMap {B B' F : Type*} {E : B → Type*}
    [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace F]
    [TopologicalSpace (TotalSpace F E)] {f : B' → B}
    (hclosed : IsClosedMap f) (hfin : ∀ b, (f ⁻¹' {b}).Finite)
    (hsurj : Function.Surjective f) (hπ : Continuous (π F E)) :
    IsQuotientMap (Pullback.lift (F := F) (E := E) f) := by
  let L : TotalSpace F (f *ᵖ E) → TotalSpace F E := Pullback.lift f
  let emb : TotalSpace F (f *ᵖ E) → B' × TotalSpace F E :=
    pullbackTotalSpaceEmbedding (F := F) (E := E) f
  have hL : Continuous L := Pullback.continuous_lift F E f
  have hLsurj : Function.Surjective L := by
    rintro ⟨b, v⟩
    obtain ⟨t, ht⟩ := hsurj b
    refine ⟨TotalSpace.mk' F t (show E (f t) from cast (congrArg E ht.symm) v), ?_⟩
    change Pullback.lift f
      (TotalSpace.mk' F t (show E (f t) from cast (congrArg E ht.symm) v)) = ⟨b, v⟩
    rw [Pullback.lift_mk]
    exact TotalSpace.mk_cast (F := F) ht.symm v
  have hpre : ∀ V : Set (TotalSpace F E), IsOpen (L ⁻¹' V) → IsOpen V := by
    intro V hV
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rcases x with ⟨b, v⟩
    -- The finite fibre of `L` over `x`: all lifts of `x` to the pullback total space.
    let Z : Set (TotalSpace F (f *ᵖ E)) := {z | L z = ⟨b, v⟩}
    have hZfin : Z.Finite := by
      have himg : (fun z : TotalSpace F (f *ᵖ E) => z.proj) '' Z ⊆ f ⁻¹' {b} := by
        rintro _ ⟨z, hz, rfl⟩
        have h := congrArg TotalSpace.proj hz
        simpa [L, Pullback.lift] using h
      have hinj : Set.InjOn (fun z : TotalSpace F (f *ᵖ E) => z.proj) Z := by
        intro z₁ hz₁ z₂ hz₂ hproj
        exact Bundle.Pullback.totalSpace_ext (f := f) hproj (hz₁.trans hz₂.symm)
      exact Set.Finite.of_finite_image ((hfin b).subset himg) hinj
    obtain ⟨W, hW, hWO⟩ :=
      (inducing_pullbackTotalSpaceEmbedding (F := F) (E := E) f).isOpen_iff.mp hV
    -- A product neighbourhood of each lift, contained in the open set `L ⁻¹' V`.
    have hdata0 : ∀ z ∈ Z, ∃ A : Set B', ∃ B : Set (TotalSpace F E),
        IsOpen A ∧ z.proj ∈ A ∧ IsOpen B ∧ L z ∈ B ∧ A ×ˢ B ⊆ W := by
      intro z hz
      have hzV : z ∈ L ⁻¹' V := by
        rw [mem_preimage, hz]
        exact hx
      have hzW : emb z ∈ W := by
        have hz' : z ∈ emb ⁻¹' W := by
          rw [hWO]
          exact hzV
        exact hz'
      have hmem : W ∈ 𝓝 (emb z) := hW.mem_nhds hzW
      rw [nhds_prod_eq] at hmem
      obtain ⟨A₀, hA₀, B₀, hB₀, hAB₀⟩ := Filter.mem_prod_iff.mp hmem
      obtain ⟨A, hA_sub, hA_open, hzA⟩ := mem_nhds_iff.mp hA₀
      obtain ⟨B, hB_sub, hB_open, hzB⟩ := mem_nhds_iff.mp hB₀
      refine ⟨A, B, hA_open, hzA, hB_open, hzB, ?_⟩
      exact (Set.prod_mono hA_sub hB_sub).trans hAB₀
    -- Choose these neighbourhoods for every lift of `x` (arbitrary outside `Z`).
    have hdata' : ∀ z : TotalSpace F (f *ᵖ E), ∃ p : Set B' × Set (TotalSpace F E),
        z ∈ Z → IsOpen p.1 ∧ z.proj ∈ p.1 ∧ IsOpen p.2 ∧ L z ∈ p.2 ∧
          p.1 ×ˢ p.2 ⊆ W := by
      intro z
      by_cases hz : z ∈ Z
      · obtain ⟨A, B, hA, hzA, hB, hzB, hAB⟩ := hdata0 z hz
        exact ⟨(A, B), fun _ => ⟨hA, hzA, hB, hzB, hAB⟩⟩
      · exact ⟨(univ, univ), fun h => (hz h).elim⟩
    let data : TotalSpace F (f *ᵖ E) → Set B' × Set (TotalSpace F E) :=
      fun z => Classical.choose (hdata' z)
    have hdata_spec : ∀ z, z ∈ Z → IsOpen (data z).1 ∧ z.proj ∈ (data z).1 ∧
        IsOpen (data z).2 ∧ L z ∈ (data z).2 ∧ (data z).1 ×ˢ (data z).2 ⊆ W :=
      fun z hz => Classical.choose_spec (hdata' z) hz
    let A : TotalSpace F (f *ᵖ E) → Set B' := fun z => (data z).1
    let B : TotalSpace F (f *ᵖ E) → Set (TotalSpace F E) := fun z => (data z).2
    have hA_open (z : TotalSpace F (f *ᵖ E)) (hz : z ∈ Z) : IsOpen (A z) :=
      (hdata_spec z hz).1
    have hAz (z : TotalSpace F (f *ᵖ E)) (hz : z ∈ Z) : z.proj ∈ A z :=
      (hdata_spec z hz).2.1
    have hB_open (z : TotalSpace F (f *ᵖ E)) (hz : z ∈ Z) : IsOpen (B z) :=
      (hdata_spec z hz).2.2.1
    have hBz (z : TotalSpace F (f *ᵖ E)) (hz : z ∈ Z) : L z ∈ B z :=
      (hdata_spec z hz).2.2.2.1
    have hAB (z : TotalSpace F (f *ᵖ E)) (hz : z ∈ Z) : A z ×ˢ B z ⊆ W :=
      (hdata_spec z hz).2.2.2.2
    let Aall : Set B' := ⋃ z ∈ Z, A z
    let Ball : Set (TotalSpace F E) := ⋂ z ∈ Z, B z
    have hAall_open : IsOpen Aall := isOpen_biUnion fun z hz => hA_open z hz
    have hBall_open : IsOpen Ball := hZfin.isOpen_biInter fun z hz => hB_open z hz
    have hxAall (z : TotalSpace F (f *ᵖ E)) (hz : z ∈ Z) : z.proj ∈ Aall :=
      mem_biUnion hz (hAz z hz)
    have hxBall (z : TotalSpace F (f *ᵖ E)) (hz : z ∈ Z) :
        (⟨b, v⟩ : TotalSpace F E) ∈ B z := by
      have hzx : L z = ⟨b, v⟩ := hz
      rw [← hzx]
      exact hBz z hz
    -- `b` is not in the image of the complement of `Aall`, since every preimage of `b` is a
    -- lift of `x` and hence lies in `Aall`.
    have hxW : b ∈ (f '' Aallᶜ)ᶜ := by
      rw [mem_compl_iff, mem_image]
      rintro ⟨t, htA, hft⟩
      let zt : TotalSpace F (f *ᵖ E) :=
        TotalSpace.mk' F t (show E (f t) from cast (congrArg E hft.symm) v)
      have hzt : L zt = ⟨b, v⟩ := by
        change Pullback.lift f zt = ⟨b, v⟩
        rw [Pullback.lift_mk]
        exact TotalSpace.mk_cast (F := F) hft.symm v
      have hztZ : zt ∈ Z := hzt
      exact htA (hxAall zt hztZ)
    have hWbase_open : IsOpen (f '' Aallᶜ)ᶜ :=
      isOpen_compl_iff.mpr (hclosed Aallᶜ hAall_open.isClosed_compl)
    let Vbase : Set (TotalSpace F E) := Ball ∩ (π F E) ⁻¹' (f '' Aallᶜ)ᶜ
    have hVbase_open : IsOpen Vbase := hBall_open.inter (hπ.isOpen_preimage _ hWbase_open)
    have hxVbase : (⟨b, v⟩ : TotalSpace F E) ∈ Vbase :=
      ⟨mem_iInter₂.mpr fun z hz => hxBall z hz, hxW⟩
    -- Every point of `Vbase` lifts into `V`.
    refine Filter.mem_of_superset (hVbase_open.mem_nhds hxVbase) ?_
    intro y hy
    rcases y with ⟨by_, vy⟩
    obtain ⟨t, ht⟩ := hsurj by_
    have htAall : t ∈ Aall := by
      by_contra htA
      exact hy.2 ⟨t, htA, ht⟩
    obtain ⟨z, hzZ, htzA⟩ := mem_iUnion₂.mp htAall
    have hyB : (⟨by_, vy⟩ : TotalSpace F E) ∈ B z := mem_iInter₂.mp hy.1 z hzZ
    let zy : TotalSpace F (f *ᵖ E) :=
      TotalSpace.mk' F t (show E (f t) from cast (congrArg E ht.symm) vy)
    have hzy : L zy = ⟨by_, vy⟩ := by
      change Pullback.lift f zy = ⟨by_, vy⟩
      rw [Pullback.lift_mk]
      exact TotalSpace.mk_cast (F := F) ht.symm vy
    have hzyW : emb zy ∈ W := by
      change (t, L zy) ∈ W
      rw [hzy]
      exact hAB z hzZ ⟨htzA, hyB⟩
    have hzyV : zy ∈ L ⁻¹' V := by
      have : zy ∈ emb ⁻¹' W := hzyW
      rw [hWO] at this
      exact this
    rw [mem_preimage, hzy] at hzyV
    exact hzyV
  exact ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen fun V => ⟨hpre V, fun hV =>
    hL.isOpen_preimage V hV⟩, hLsurj⟩

end Bundle.Pullback
