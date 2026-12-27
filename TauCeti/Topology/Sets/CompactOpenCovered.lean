/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sets.CompactOpenCovered
import Mathlib.Data.Fintype.Order

/-!
# Operations on compact-open covered sets

A set `U` is compact-open covered by a family of maps `f i : X i → S` if it is a finite union of
images of compact opens of the `X i` (Mathlib's `IsCompactOpenCovered`). This file shows that this
notion passes along refinements by open maps and compositions of families. It passes along base
change if points lift to the base change and the inverse images of compact opens have compact
intersections there. The file also gives criteria for all compact opens of `S` to be compact-open
covered. These are the topological inputs for the v-topology.

The composition and base change results generalize the arguments of Mathlib's bind and pullback
instances for `AlgebraicGeometry.QuasiCompactCover`
(`Mathlib/AlgebraicGeometry/Cover/QuasiCompact.lean`, Stacks 022D)
from covers of schemes to families of maps of topological spaces.

## Main results

* `IsCompactOpenCovered.exists_subset_of_directed`: containment in a single directed stage.
* `IsCompactOpenCovered.of_isOpenMap_comp`: refinement by open maps.
* `IsCompactOpenCovered.comp`: composition of families.
* `IsCompactOpenCovered.baseChange`: base change along a map of the target, under the two conditions
  above.
* `TopologicalSpace.Opens.IsBasis.forall_isCompactOpenCovered_iff`: it is enough to test the
  members of a basis of compact opens.
* `TauCeti.isCompactOpenCovered_univ_iff_forall`: on a compact target, it is enough to test the
  whole space, if the maps are spectral.

## References

* P. Scholze, *Étale cohomology of diamonds*, §8, Definition 8.1.
* [Stacks, Tag 022D](https://stacks.math.columbia.edu/tag/022D).
-/

public section

open Set TopologicalSpace

namespace IsCompactOpenCovered

variable {S ι : Type*} {X : ι → Type*} {f : ∀ i, X i → S} [∀ i, TopologicalSpace (X i)] {U : Set S}

/-- Each point of a compact-open covered set is in the image of a member of the family. -/
theorem exists_mem_range (hU : IsCompactOpenCovered f U) {x : S} (hx : x ∈ U) :
    ∃ i, x ∈ range (f i) := by
  obtain ⟨s, -, V, -, rfl⟩ := hU
  obtain ⟨i, _, y, _, rfl⟩ := mem_iUnion₂.1 hx
  exact ⟨i, y, rfl⟩

/-- If each image is contained in a member of a directed family, a compact-open covered
set is contained in a single member. The members need not be open. -/
theorem exists_subset_of_directed {κ : Type*} [Nonempty κ] (hU : IsCompactOpenCovered f U)
    {T : κ → Set S} (hT : Directed (· ⊆ ·) T) (h : ∀ i, ∃ j, range (f i) ⊆ T j) :
    ∃ j, U ⊆ T j := by
  obtain ⟨s, hs, V, -, rfl⟩ := hU
  choose a ha using h
  obtain ⟨j, hj⟩ := hT.finite_set_le (hs.image a)
  refine ⟨j, fun x hx ↦ ?_⟩
  obtain ⟨i, hi, y, -, rfl⟩ := mem_iUnion₂.mp hx
  exact hj (a i) ⟨i, hi, rfl⟩ (ha i ⟨y, rfl⟩)

/-- If each member of a family `g` factors through a member of `f` by a continuous open map, then a
set that is compact-open covered by `g` is compact-open covered by `f`. In contrast to
`IsCompactOpenCovered.of_comp`, the sources of `f` do not need a basis of compact opens. -/
theorem of_isOpenMap_comp {σ : Type*} {Y : σ → Type*} [∀ i, TopologicalSpace (Y i)]
    {g : ∀ i, Y i → S} (hU : IsCompactOpenCovered g U)
    (H : ∀ i, ∃ (j : ι) (t : Y i → X j), Continuous t ∧ IsOpenMap t ∧ g i = f j ∘ t) :
    IsCompactOpenCovered f U := by
  choose a t ht hto hg using H
  obtain ⟨s, hs, V, hc, rfl⟩ := hU
  have := hs.to_subtype
  refine .of_finite (fun k : s ↦ a k)
    (fun k ↦ ⟨t k '' V k k.property, hto k _ (V k k.property).isOpen⟩)
    (fun k ↦ (hc k k.property).image (ht k)) ?_
  simp only [Opens.coe_mk, ← image_comp, ← hg, iUnion_subtype]

/-- Let `U` be compact-open covered by the family `f`. If each compact open of each source `X i` is
compact-open covered by a family `g i`, then `U` is compact-open covered by the composites. -/
theorem comp (hU : IsCompactOpenCovered f U) {σ : ι → Type*} {Y : ∀ i, σ i → Type*}
    [∀ i j, TopologicalSpace (Y i j)] {g : ∀ i j, Y i j → X i}
    (hg : ∀ i (V : Opens (X i)), IsCompact (V : Set (X i)) →
      IsCompactOpenCovered (g i) (V : Set (X i))) :
    IsCompactOpenCovered (fun p : Σ i, σ i ↦ f p.1 ∘ g p.1 p.2) U := by
  obtain ⟨s, hs, V, hc, rfl⟩ := hU
  have := hs.to_subtype
  refine of_iUnion_eq_of_finite (fun i : s ↦ f i '' V i i.property) (iUnion_subtype _ _) fun i ↦ ?_
  obtain ⟨t, ht, W, hWc, hW⟩ := hg i (V i i.property) (hc i i.property)
  have := ht.to_subtype
  refine .of_finite (fun j : t ↦ ⟨i, j⟩) (fun j ↦ W j j.property) (fun j ↦ hWc j j.property) ?_
  simp only [← hW, image_iUnion, image_comp, iUnion_subtype]

/-- Compact-open covered sets are stable under base change. Let `W` be compact-open covered by the
family `f`, let `g : T → S` be a map and let `U` be an open subset of `T` which `g` maps into `W`.
Let `p₁ i : P i → T` and `p₂ i : P i → X i` be continuous maps such that each pair of points of `T`
and `X i` with the same image in `S` lifts to `P i`. If the inverse images in `P i` of `U` and of
each compact open of `X i` over `W` have compact intersection, then `U` is compact-open covered by
the family `p₁`. -/
theorem baseChange {T : Type*} [TopologicalSpace T] {P : ι → Type*} [∀ i, TopologicalSpace (P i)]
    {p₁ : ∀ i, P i → T} {p₂ : ∀ i, P i → X i} {g : T → S} {W : Set S}
    (hW : IsCompactOpenCovered f W) (hp₁ : ∀ i, Continuous (p₁ i)) (hp₂ : ∀ i, Continuous (p₂ i))
    (hlift : ∀ i t x, g t = f i x → ∃ z, p₁ i z = t ∧ p₂ i z = x)
    {U : Set T} (hU : IsOpen U) (hUW : MapsTo g U W)
    (hc : ∀ i (V : Set (X i)), IsOpen V → IsCompact V → MapsTo (f i) V W →
      IsCompact (p₁ i ⁻¹' U ∩ p₂ i ⁻¹' V)) :
    IsCompactOpenCovered p₁ U := by
  obtain ⟨s, hs, V, hVc, rfl⟩ := hW
  refine ⟨s, hs, fun i hi ↦ ⟨p₁ i ⁻¹' U ∩ p₂ i ⁻¹' V i hi,
    (hU.preimage (hp₁ i)).inter ((V i hi).isOpen.preimage (hp₂ i))⟩,
    fun i hi ↦ hc i _ (V i hi).isOpen (hVc i hi) fun x hx ↦ mem_iUnion₂.2 ⟨i, hi, x, hx, rfl⟩, ?_⟩
  refine subset_antisymm (iUnion₂_subset fun i hi ↦ ?_) fun t ht ↦ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact hz.1
  · obtain ⟨i, hi, x, hx, hxt⟩ := mem_iUnion₂.1 (hUW ht)
    obtain ⟨z, rfl, rfl⟩ := hlift i t x hxt.symm
    exact mem_iUnion₂.2 ⟨i, hi, z, ⟨ht, hx⟩, rfl⟩

/-- For spectral maps, compact-open covered sets restrict to compact open subsets. -/
theorem of_subset [TopologicalSpace S] (hU : IsCompactOpenCovered f U)
    (hf : ∀ i, IsSpectralMap (f i)) {V : Set S} (hVU : V ⊆ U) (hVo : IsOpen V)
    (hVc : IsCompact V) : IsCompactOpenCovered f V := by
  obtain ⟨s, hs, _, -, rfl⟩ := hU
  have := hs.to_subtype
  have h : IsCompactOpenCovered (fun i : s ↦ f i) V := by
    refine of_finite_of_isSpectralMap (f := fun i : s ↦ f i) (fun i ↦ hf i) (fun x hx ↦ ?_) hVo hVc
    obtain ⟨i, hi, y, -, rfl⟩ := mem_iUnion₂.1 (hVU hx)
    exact ⟨⟨i, hi⟩, y, rfl⟩
  exact h.of_isOpenMap_comp fun i ↦ ⟨i, id, continuous_id, IsOpenMap.id, rfl⟩

end IsCompactOpenCovered

variable {S ι : Type*} [TopologicalSpace S] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  {f : ∀ i, X i → S}

/-- If all members of a basis of compact opens are compact-open covered by a family, then all
compact opens are. -/
theorem TopologicalSpace.Opens.IsBasis.forall_isCompactOpenCovered_iff {B : Set (Opens S)}
    (hB : Opens.IsBasis B) (hBc : ∀ U ∈ B, IsCompact (U : Set S)) :
    (∀ U : Opens S, IsCompact (U : Set S) → IsCompactOpenCovered f (U : Set S)) ↔
      ∀ U ∈ B, IsCompactOpenCovered f (U : Set S) := by
  refine ⟨fun h U hU ↦ h U (hBc U hU), fun h U hU ↦ ?_⟩
  obtain ⟨Us, hUs, -, rfl⟩ := hB.exists_finite_of_isCompact hU
  exact .of_biUnion_eq_of_isCompact hU Us (Opens.coe_sSup).symm fun V hV ↦ h V (hUs hV)

/-- A compact space is compact-open covered by a family of spectral maps if and only if all its
compact opens are. -/
theorem TauCeti.isCompactOpenCovered_univ_iff_forall [CompactSpace S]
    (hf : ∀ i, IsSpectralMap (f i)) :
    IsCompactOpenCovered f univ ↔
      ∀ U : Opens S, IsCompact (U : Set S) → IsCompactOpenCovered f (U : Set S) :=
  ⟨fun h U hU ↦ h.of_subset hf (subset_univ _) U.isOpen hU, fun h ↦ h ⊤ isCompact_univ⟩
