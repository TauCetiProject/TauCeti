/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Coherent

/-!
# Retractions from locally finite closed covers

Let `L ⊆ X` be closed and let `Z i` be a locally finite family of closed subsets of `X` which,
together with `L`, covers `X`. If each `Z i` carries a continuous map into `L` fixing `Z i ∩ L`
pointwise and these maps agree on overlaps, then `X` retracts continuously onto `L` fixing `L`
pointwise, and the retraction agrees with the given map on each `Z i`.

The pieces are glued with `ContinuousMap.liftCoherent` on the cover indexed by `Option ι`, whose
`none` member is `L` with the identity map. The ambient space carries the topology coherent with
this cover by `Topology.IsCoherentWith.of_locallyFinite_closed_cover`.

## Main results

* `IsClosed.exists_retraction_of_locallyFinite_closed_cover`: assembly from a locally finite closed
  cover by compatible continuous maps into `L`, each fixing `Z i ∩ L` pointwise; the resulting
  retraction restricts to the given map on each `Z i`.
* `IsClosed.exists_retraction_of_locallyFinite_closed_cover_of_inter_subset`: the variant in which
  distinct pieces meet inside `L`, so compatibility of the maps follows from their fixing
  `Z i ∩ L` pointwise; the resulting retraction again restricts to the given maps.
-/

public section

open Set Topology

/-- **Assembly of a retraction from a locally finite closed cover.** Let `L ⊆ X` be closed, and
let `Z i` be a locally finite family of closed sets covering `X` together with `L`. If each `Z i`
carries a continuous map into `L` fixing `Z i ∩ L` pointwise, and these maps agree on overlaps,
then `X` admits a continuous retraction `ρ` onto `L` fixing `L` pointwise and satisfying
`ρ x = r i x` for every `x ∈ Z i`. -/
theorem IsClosed.exists_retraction_of_locallyFinite_closed_cover {X : Type*}
    [TopologicalSpace X] {ι : Type*} {L : Set X} (hL : IsClosed L) (Z : ι → Set X)
    (hZclosed : ∀ i, IsClosed (Z i)) (hfin : LocallyFinite Z)
    (hcover : ∀ x : X, x ∈ L ∨ ∃ i, x ∈ Z i)
    (r : ∀ i, C(Z i, L))
    (hrcompat : ∀ i j (x : X) (hxi : x ∈ Z i) (hxj : x ∈ Z j),
      r i ⟨x, hxi⟩ = r j ⟨x, hxj⟩)
    (hr : ∀ i (x : Z i), (x : X) ∈ L → (r i x : X) = x) :
    ∃ ρ : C(X, L), (∀ x : L, ρ x = x) ∧ ∀ i (x : Z i), ρ x = r i x := by
  let S : Option ι → Set X := Option.elim' L Z
  let φ : ∀ o : Option ι, C(S o, L) := fun o =>
    match o with
    | none => ContinuousMap.id L
    | some i => r i
  have hcoverS : ⋃ o, S o = univ := by
    apply Set.eq_univ_of_univ_subset
    intro x _
    rcases hcover x with hxL | ⟨i, hxi⟩
    · exact Set.mem_iUnion.mpr ⟨none, hxL⟩
    · exact Set.mem_iUnion.mpr ⟨some i, hxi⟩
  have hclosedS : ∀ o, IsClosed (S o) := fun o => by
    cases o with
    | none => exact hL
    | some i => exact hZclosed i
  have hcoh : Topology.IsCoherentWith (range S) :=
    Topology.IsCoherentWith.of_locallyFinite_closed_cover (hfin.option_elim' L) hcoverS hclosedS
  have hφ : ∀ (o p : Option ι) (x : X) (hxo : x ∈ S o) (hxp : x ∈ S p),
      φ o ⟨x, hxo⟩ = φ p ⟨x, hxp⟩ := by
    intro o p x hxo hxp
    cases o with
    | none =>
      cases p with
      | none => rfl
      | some j => exact Subtype.ext (hr j ⟨x, hxp⟩ hxo).symm
    | some i =>
      cases p with
      | none => exact Subtype.ext (hr i ⟨x, hxo⟩ hxp)
      | some j => exact hrcompat i j x hxo hxp
  refine ⟨ContinuousMap.liftCoherent S φ hφ hcoh hcoverS, fun x => ?_, fun i x => ?_⟩
  · refine (ContinuousMap.liftCoherent_coe (S := S) (φ := φ) (hφ := hφ) (hS := hcoh)
      (hSX := hcoverS) (i := none) (x := x)).trans ?_
    exact ContinuousMap.id_apply x
  · exact ContinuousMap.liftCoherent_coe (S := S) (φ := φ) (hφ := hφ) (hS := hcoh)
      (hSX := hcoverS) (i := some i) (x := x)

/-- A variant of `IsClosed.exists_retraction_of_locallyFinite_closed_cover` in which agreement of
the piece maps on overlaps is derived from the distinct closed pieces meeting inside `L`, each
piece carrying a continuous map into `L` fixing `Z i ∩ L` pointwise. The assembled retraction
agrees with each piece map on its piece. -/
theorem IsClosed.exists_retraction_of_locallyFinite_closed_cover_of_inter_subset
    {X : Type*} [TopologicalSpace X] {ι : Type*} {L : Set X}
    (hL : IsClosed L) (Z : ι → Set X) (hZclosed : ∀ i, IsClosed (Z i))
    (hfin : LocallyFinite Z) (hcover : ∀ x : X, x ∈ L ∨ ∃ i, x ∈ Z i)
    (hinter : ∀ i j, i ≠ j → Z i ∩ Z j ⊆ L)
    (r : ∀ i, C(Z i, L))
    (hr : ∀ i (x : Z i), (x : X) ∈ L → (r i x : X) = x) :
    ∃ ρ : C(X, L), (∀ x : L, ρ x = x) ∧ ∀ i (x : Z i), ρ x = r i x := by
  have hcompat : ∀ i j (x : X) (hxi : x ∈ Z i) (hxj : x ∈ Z j),
      r i ⟨x, hxi⟩ = r j ⟨x, hxj⟩ := by
    intro i j x hxi hxj
    by_cases hij : i = j
    · subst hij
      rfl
    · have hxL : x ∈ L := hinter i j hij ⟨hxi, hxj⟩
      apply Subtype.ext
      rw [hr i ⟨x, hxi⟩ hxL, hr j ⟨x, hxj⟩ hxL]
  exact hL.exists_retraction_of_locallyFinite_closed_cover Z hZclosed hfin hcover r hcompat hr
