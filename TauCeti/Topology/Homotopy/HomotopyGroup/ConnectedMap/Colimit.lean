/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.CompactApproximation
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic

/-!
# Connectivity of the stages of a coherent approximation

Let `F` be a diagram of spaces with a cocone `c` which approximates its apex coherently on compact
sets (`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox`). If the maps of the diagram
out of a stage `F j` are `n`-connected, then so is the leg `F j → c.pt`
(`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.isNConnected_ι_app`), and if they are weak
homotopy equivalences, then so is the leg
(`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.isWeakHomotopyEquivalence_ι_app`).
Indeed every class in a homotopy group of the apex comes from a later stage, and two classes with
the same image in the apex already have the same image in a later stage
(`TauCeti.exists_homotopyGroupMap_map_eq_of_homotopyGroupMap_ι_app_eq` and
`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.exists_homotopyGroupMap_ι_app_eq`).

This applies to a sequence of `T1` spaces `F 0 → F 1 → ⋯` with colimit `c` in `TopCat`, whose maps
from the stages to the colimit are embeddings, as for the union `⋃ₙ RPⁿ` of the real projective
spaces with its final topology (`TauCeti.TopCat.isCoherentCompactApprox_of_isColimit`). If the maps
`F m → F (m + 1)` of the sequence are `n`-connected from the stage `N` on, then so are their
composites `F N → F m` (`TauCeti.TopCat.isNConnected_map_homOfLE`), and hence so is the map
`F N → colim F` (`TauCeti.TopCat.isNConnected_ι_app_of_isColimit`).

## Main results

* `CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.isNConnected_ι_app`,
  `CategoryTheory.Limits.Cocone.IsCoherentCompactApprox.isWeakHomotopyEquivalence_ι_app`: a leg of
  a coherent approximation is `n`-connected, or a weak homotopy equivalence, when the maps of the
  diagram out of that stage are.
* `TauCeti.TopCat.isNConnected_map_homOfLE`: the maps `F N → F m` of the sequence are
  `n`-connected when its one-step maps from `F N` on are.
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

namespace CategoryTheory.Limits.Cocone.IsCoherentCompactApprox

variable {J : Type*} [Category J] {F : J ⥤ TopCat.{w}} {c : Cocone F}

/-- **The stages of a coherent approximation are as connected as the maps after them.** Let `c` be a
cocone over a diagram of spaces which approximates its apex coherently on compact sets. If the maps
`F.map f` of the diagram out of `F j` are `n`-connected, then so is the leg `c.ι.app j`. -/
theorem isNConnected_ι_app (hc : c.IsCoherentCompactApprox) {j : J} {n : ℕ}
    (hF : ∀ ⦃k : J⦄ (f : j ⟶ k), (F.map f).hom.IsNConnected n) :
    (c.ι.app j).hom.IsNConnected n := by
  have hw {k k' : J} (f : k ⟶ k') : (c.ι.app k').hom.comp (F.map f).hom = (c.ι.app k).hom := by
    rw [← TopCat.hom_comp, c.w]
  refine ⟨fun y ↦ ?_, fun m hm x a b hab ↦ ?_, fun m hm x α ↦ ?_⟩
  · -- `y` is joined to the image of a point of a stage `k` after `j`, which is joined to a point of
    -- the image of `F j`.
    obtain ⟨k, f, e, G, -, -⟩ := hc.exists_homotopies j ∅ {y} isCompact_empty isCompact_singleton
      (mapsTo_empty _ _)
    obtain ⟨x, hx⟩ := (hF f).exists_joined (e ⟨y, rfl⟩)
    have h := hx.map (c.ι.app k).hom.continuous
    rw [← ContinuousMap.comp_apply, hw] at h
    exact ⟨x, h.trans ⟨G.evalAt ⟨y, rfl⟩⟩⟩
  · -- Two classes with the same image in the apex have the same image in a later stage.
    obtain ⟨k, f, hk⟩ := TauCeti.exists_homotopyGroupMap_map_eq_of_homotopyGroupMap_ι_app_eq
      hc.exists_comp_ι_app_homotopic_map hab
    exact (hF f).injective m hm x hk
  · -- A class of the apex comes from a later stage, and there from `F j`.
    obtain ⟨k, f, β, rfl⟩ := hc.exists_homotopyGroupMap_ι_app_eq x α
    obtain ⟨γ, rfl⟩ := (hF f).surjective m hm x β
    exact ⟨γ, (congrFun (HomotopyGroup.map_comp_map_of_comp_eq (hw f) _ rfl rfl) γ).symm⟩

/-- **The legs of a coherent approximation along weak homotopy equivalences are weak homotopy
equivalences.** Let `c` be a cocone over a diagram of spaces which approximates its apex
coherently on compact sets. If the maps `F.map f` of the diagram out of `F j` are weak homotopy
equivalences, then so is the leg `c.ι.app j`. -/
theorem isWeakHomotopyEquivalence_ι_app (hc : c.IsCoherentCompactApprox) {j : J}
    (hF : ∀ ⦃k : J⦄ (f : j ⟶ k), (F.map f).hom.IsWeakHomotopyEquivalence) :
    (c.ι.app j).hom.IsWeakHomotopyEquivalence :=
  ContinuousMap.isWeakHomotopyEquivalence_iff_forall_isNConnected.2 fun n ↦
    hc.isNConnected_ι_app fun _ f ↦ (hF f).isNConnected n

end CategoryTheory.Limits.Cocone.IsCoherentCompactApprox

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

/-- **The stages of a sequential colimit are as connected as the maps after them.** Let `c` be a
colimit of a sequence `F` of `T1` spaces whose maps from the stages to the colimit are embeddings.
If the one-step maps `F m → F (m + 1)` are `n`-connected for every `m ≥ N`, then the map
`F N → colim F` from the stage `N` is `n`-connected. -/
theorem isNConnected_ι_app_of_isColimit {c : Cocone F} [∀ n, T1Space (F.obj n)]
    (hc : IsColimit c) (hι : ∀ n, Topology.IsEmbedding (c.ι.app n))
    (hF : ∀ m, N ≤ m → (F.map (homOfLE m.le_succ)).hom.IsNConnected n) :
    (c.ι.app N).hom.IsNConnected n :=
  -- Every morphism `N ⟶ m` of `ℕ` is `homOfLE`, so its map is `n`-connected.
  (isCoherentCompactApprox_of_isColimit hc hι).isNConnected_ι_app fun _ f ↦
    isNConnected_map_homOfLE hF (leOfHom f)

end TauCeti.TopCat
