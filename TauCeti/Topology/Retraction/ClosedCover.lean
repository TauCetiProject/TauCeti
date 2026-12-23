/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyFinite
public import TauCeti.Topology.Coherent

/-!
# Retractions from locally finite closed covers

Let `L ⊆ X` be closed and let `Z i` be a locally finite family of closed subsets of `X` which,
together with `L`, covers `X`. If each `Z i` carries a continuous map into `L` fixing `Z i ∩ L`
pointwise and these maps agree on overlaps, then `X` retracts continuously onto `L` fixing `L`
pointwise.

The pieces are glued with `ContinuousMap.liftCoherent` on the cover indexed by `Option ι`, whose
`none` member is `L` with the identity map. The closed-cover continuity argument is isolated in
`continuous_of_continuousOn_locallyFinite_closed`.

## Main results

* `IsClosed.exists_retraction_of_locallyFinite_closed_cover`: assembly from a locally finite closed
  cover with compatible retractions.
* `IsClosed.exists_retraction_of_locallyFinite_closed_cover_of_inter_subset`: the variant in which
  distinct pieces meet inside `L`, so compatibility follows from the retraction equations.
-/

public section

open Set Topology

/-- **Closed-cover continuity.** A map on `X` which is continuous on a closed set `L` and on each
member of a locally finite family of closed sets `Z i`, and whose domain is covered by `L` and the
`Z i`, is continuous. -/
private theorem continuous_of_continuousOn_locallyFinite_closed {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {ι : Type*} {L : Set X} (hL : IsClosed L)
    {Z : ι → Set X} (hZclosed : ∀ i, IsClosed (Z i)) (hfin : LocallyFinite Z) {g : X → Y}
    (hgL : ContinuousOn g L) (hgZ : ∀ i, ContinuousOn g (Z i))
    (hcover : ∀ x : X, x ∈ L ∨ ∃ i, x ∈ Z i) : Continuous g := by
  let S : Option ι → Set X := Option.elim' L Z
  have hfinS : LocallyFinite S := hfin.option_elim' L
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
  have hcontS : ∀ o, ContinuousOn g (S o) := fun o => by
    cases o with
    | none => exact hgL
    | some i => exact hgZ i
  exact hfinS.continuous hcoverS hclosedS hcontS

/-- **Assembly of a retraction from a locally finite closed cover.** Let `L ⊆ X` be closed, and
let `Z i` be a locally finite family of closed sets covering `X` together with `L`. If each `Z i`
carries a continuous map into `L` fixing `Z i ∩ L` pointwise, and these maps agree on overlaps,
then `X` admits a continuous retraction onto `L` fixing `L` pointwise. -/
theorem IsClosed.exists_retraction_of_locallyFinite_closed_cover {X : Type*}
    [TopologicalSpace X] {ι : Type*} {L : Set X} (hL : IsClosed L) (Z : ι → Set X)
    (hZclosed : ∀ i, IsClosed (Z i)) (hfin : LocallyFinite Z)
    (hcover : ∀ x : X, x ∈ L ∨ ∃ i, x ∈ Z i)
    (r : ∀ i, C(Z i, L))
    (hrcompat : ∀ i j (x : X) (hxi : x ∈ Z i) (hxj : x ∈ Z j),
      r i ⟨x, hxi⟩ = r j ⟨x, hxj⟩)
    (hr : ∀ i (x : Z i), (x : X) ∈ L → (r i x : X) = x) :
    ∃ ρ : C(X, L), ∀ x : L, ρ x = x := by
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
  have hcoh : Topology.IsCoherentWith (range S) := by
    refine Topology.IsCoherentWith.of_continuous_prop fun f hf => ?_
    exact continuous_of_continuousOn_locallyFinite_closed hL hZclosed hfin
      (hf L (mem_range_self none)) (fun i => hf (Z i) (mem_range_self (some i))) hcover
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
  refine ⟨ContinuousMap.liftCoherent S φ hφ hcoh hcoverS, fun x => ?_⟩
  refine (ContinuousMap.liftCoherent_coe (S := S) (φ := φ) (hφ := hφ) (hS := hcoh)
    (hSX := hcoverS) (i := none) (x := x)).trans ?_
  exact ContinuousMap.id_apply x

/-- A variant of `IsClosed.exists_retraction_of_locallyFinite_closed_cover` in which agreement of
the piece maps on overlaps is derived from the distinct closed pieces meeting inside `L`, each
piece carrying a continuous map into `L` fixing `Z i ∩ L` pointwise. -/
theorem IsClosed.exists_retraction_of_locallyFinite_closed_cover_of_inter_subset
    {X : Type*} [TopologicalSpace X] {ι : Type*} {L : Set X}
    (hL : IsClosed L) (Z : ι → Set X) (hZclosed : ∀ i, IsClosed (Z i))
    (hfin : LocallyFinite Z) (hcover : ∀ x : X, x ∈ L ∨ ∃ i, x ∈ Z i)
    (hinter : ∀ i j, i ≠ j → Z i ∩ Z j ⊆ L)
    (r : ∀ i, C(Z i, L))
    (hr : ∀ i (x : Z i), (x : X) ∈ L → (r i x : X) = x) :
    ∃ ρ : C(X, L), ∀ x : L, ρ x = x := by
  refine hL.exists_retraction_of_locallyFinite_closed_cover Z hZclosed hfin hcover r ?_ hr
  intro i j x hxi hxj
  by_cases hij : i = j
  · subst hij
    rfl
  · have hxL : x ∈ L := hinter i j hij ⟨hxi, hxj⟩
    apply Subtype.ext
    rw [hr i ⟨x, hxi⟩ hxL, hr j ⟨x, hxj⟩ hxL]
