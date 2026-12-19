/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.CompactApproximation
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic

/-!
# Connectivity of the stages of a sequential colimit

Let `F` be a sequence of `T1` spaces `F 0 → F 1 → ⋯` with colimit `c` in `TopCat`, whose maps
from the stages to the colimit are embeddings, as for the union `⋃ₙ RPⁿ` of the real projective
spaces with its final topology. If the maps `F m → F (m + 1)` of the sequence are `n`-connected
from the stage `N` on, then so is the map `F N → colim F` from the stage `N` to the colimit
(`TauCeti.TopCat.isNConnected_ι_app_of_isColimit`).

Indeed every map of a compact space into the colimit lands in a single stage, and so does every
homotopy between such maps, so the homotopy groups of the colimit are the colimits of those of the
stages (`TauCeti.exists_homotopyGroupMap_map_eq_of_homotopyGroupMap_ι_app_eq` and
`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.exists_homotopyGroupMap_ι_app_eq`, for the
coherent approximation `TauCeti.TopCat.isCoherentCompactApprox_of_isColimit`), and the maps
`F N → F m` for `N ≤ m` are `n`-connected as composites of `n`-connected maps
(`TauCeti.TopCat.isNConnected_map_homOfLE`).

## Main results

* `TauCeti.TopCat.isNConnected_map_homOfLE`: the maps `F N → F m` of the sequence are
  `n`-connected when its one-step maps from `F N` on are.
* `TauCeti.TopCat.map_homOfLE_apply_eq_of_succ`: points carried to one another by the one-step
  maps of a sequence are carried to one another by all its maps.
* `TauCeti.TopCat.isNConnected_ι_app_of_isColimit`: the map from a stage to the colimit is
  `n`-connected when the one-step maps of the sequence from that stage on are.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1 (`n`-connected maps) and the proof of Proposition 4.13 (homotopy groups of an
  increasing union of subcomplexes).
-/

public section

open CategoryTheory Limits Set
open scoped Topology Topology.Homotopy

universe w

namespace TauCeti.TopCat

variable {F : ℕ ⥤ TopCat.{w}} {N n : ℕ}

/-- **The maps of a sequence are `n`-connected from a stage on** if its one-step maps
`F m → F (m + 1)` are `n`-connected for every `m ≥ N`: then `F N → F m` is `n`-connected for every
`m ≥ N`, as the composite of the one-step maps, or the identity for `m = N`. -/
theorem isNConnected_map_homOfLE
    (hF : ∀ m, N ≤ m → (F.map (homOfLE m.le_succ)).hom.IsNConnected n) {m : ℕ} (h : N ≤ m) :
    (F.map (homOfLE h)).hom.IsNConnected n := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [show homOfLE (le_refl N) = 𝟙 N from Subsingleton.elim _ _, F.map_id]
    exact ContinuousMap.IsWeakHomotopyEquivalence.id.isNConnected n
  | succ m hNm ih =>
    rw [show homOfLE (hNm.trans m.le_succ) = homOfLE hNm ≫ homOfLE m.le_succ from
        Subsingleton.elim _ _,
      F.map_comp, TopCat.hom_comp]
    exact (hF m hNm).comp ih

/-- **Points carried along the one-step maps of a sequence are carried along all its maps.** If
the one-step maps `F i → F (i + 1)` carry `b i` to `b (i + 1)`, then the maps `F i → F j` for
`i ≤ j` carry `b i` to `b j`. -/
theorem map_homOfLE_apply_eq_of_succ {b : ∀ i, F.obj i}
    (hb : ∀ i, F.map (homOfLE (i.le_add_right 1)) (b i) = b (i + 1)) {i j : ℕ} (hij : i ≤ j) :
    F.map (homOfLE hij) (b i) = b j := by
  induction j, hij using Nat.le_induction with
  | base =>
    rw [Subsingleton.elim (homOfLE _ : i ⟶ i) (𝟙 i), F.map_id, TopCat.id_app]
  | succ j hij ih =>
    rw [Subsingleton.elim (homOfLE _ : i ⟶ j + 1) (homOfLE hij ≫ homOfLE (j.le_add_right 1)),
      F.map_comp, TopCat.comp_app, ih, hb]

/-- **The stages of a sequential colimit are as connected as the maps after them.** Let `c` be a
colimit of a sequence `F` of `T1` spaces whose maps from the stages to the colimit are embeddings.
If the one-step maps `F m → F (m + 1)` are `n`-connected for every `m ≥ N`, then the map
`F N → colim F` from the stage `N` is `n`-connected. -/
theorem isNConnected_ι_app_of_isColimit {c : Cocone F} [∀ n, T1Space (F.obj n)]
    (hc : IsColimit c) (hι : ∀ n, Topology.IsEmbedding (c.ι.app n))
    (hF : ∀ m, N ≤ m → (F.map (homOfLE m.le_succ)).hom.IsNConnected n) :
    (c.ι.app N).hom.IsNConnected n := by
  have hcoh := isCoherentCompactApprox_of_isColimit hc hι
  -- Every morphism `N ⟶ m` of `ℕ` is `homOfLE`, so its map is `n`-connected.
  have hmap {m : ℕ} (f : N ⟶ m) : (F.map f).hom.IsNConnected n :=
    isNConnected_map_homOfLE hF (leOfHom f)
  have hw {m : ℕ} (f : N ⟶ m) : (c.ι.app m).hom.comp (F.map f).hom = (c.ι.app N).hom := by
    rw [← TopCat.hom_comp, c.w]
  refine ⟨fun y ↦ ?_, fun k hk x a b hab ↦ ?_, fun k hk x α ↦ ?_⟩
  · -- `y` lies in some stage `j`, which we push on to a stage `m` after `N`, where it is joined
    -- to the image of `F N`.
    obtain ⟨j, hj⟩ := exists_subset_range_ι_of_isCompact
      (fun _ _ hij ↦ injective_map_of_injective_ι_app (fun n ↦ (hι n).injective) (homOfLE hij))
      hc (isCompact_singleton (x := y))
    obtain ⟨z, hz⟩ := hj rfl
    let f : N ⟶ max N j := homOfLE (le_max_left N j)
    obtain ⟨x, hx⟩ := (hmap f).exists_joined (F.map (homOfLE (le_max_right N j)) z)
    refine ⟨x, ?_⟩
    have h₁ : c.ι.app N x = c.ι.app (max N j) (F.map f x) :=
      (ConcreteCategory.congr_hom (c.w f) x).symm
    have h₂ : c.ι.app (max N j) (F.map (homOfLE (le_max_right N j)) z) = y :=
      (ConcreteCategory.congr_hom (c.w _) z).trans hz
    rw [h₁, ← h₂]
    exact hx.map (c.ι.app (max N j)).hom.continuous
  · -- Two classes with the same image in the colimit have the same image in a later stage.
    obtain ⟨m, f, hm⟩ := exists_homotopyGroupMap_map_eq_of_homotopyGroupMap_ι_app_eq
      hcoh.exists_comp_ι_app_homotopic_map hab
    exact (hmap f).injective k hk x hm
  · -- A class of the colimit comes from a later stage, and there from the stage `N`.
    obtain ⟨m, f, β, rfl⟩ := hcoh.exists_homotopyGroupMap_ι_app_eq x α
    obtain ⟨γ, rfl⟩ := (hmap f).surjective k hk x β
    exact ⟨γ, (congrFun (HomotopyGroup.map_comp_map_of_comp_eq (hw f) _ rfl rfl) γ).symm⟩

end TauCeti.TopCat
